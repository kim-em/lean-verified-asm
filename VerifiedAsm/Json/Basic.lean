/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Lean.Data.Json.Basic
public import Lean.Data.Json.Printer
public import Std.Data.TreeMap.Raw.Lemmas
public import Std.Data.TreeMap.Raw.WF

/-!
# JSON helpers

Building and reading `Lean.Json` values for the program format (`VerifiedAsm.Json.Program`).
Lean core's own accessors (`Json.getObjVal?`, `Json.mkObj`, …) do not expose their bodies, so
nothing could be proved about a decoder written with them; these helpers match on `Json`'s
constructors directly, and the lemmas below are what the round-trip proofs
(`VerifiedAsm.Json.RoundTrip`, `X86Asm.Json.RoundTripX86`) use:

* `obj_lookup`: a field of `obj l` (with distinct keys) is `l.lookup`;
* `checkKeys_obj`: an object built from keys in the allowed list passes the unknown-key check;
* `mapM_map_ok`: decoding an array of encoded values.

Decoding errors are strings, prefixed with the path of the value they are about
(`withCtx`).
-/

@[expose] public section

open Lean

namespace VerifiedAsm.JsonFmt

/-- A JSON object with the given fields (keys should be distinct). -/
def obj (l : List (String × Json)) : Json := .obj (Std.TreeMap.Raw.ofList l)

/-- A JSON array. -/
def arr (l : List Json) : Json := .arr l.toArray

/-- A JSON integer. -/
def int (i : Int) : Json := .num ⟨i, 0⟩

/-- A JSON integer from a natural number. -/
def nat (n : Nat) : Json := int n

/-- `none` as `null`. -/
def opt {α} (f : α → Json) : Option α → Json
  | none => .null
  | some a => f a

/-- Separates the path segments of a decoding error from each other and from the message
(`renderError` turns them into `a.b[3].c: message`). -/
def pathSep : String := "\u0001"

/-- Input text (a key, a name, an unknown operator) as it appears in a diagnostic: a JSON string
literal, so quotes, backslashes and control characters, `pathSep` (U+0001) included, are
escaped and cannot be read as path separators by `renderError`. -/
def quoteUser (s : String) : String := Lean.Json.renderString s

/-- Prefix an error message with where it happened (a field name or an index `[i]`). -/
def withCtx {α} (ctx : String) : Except String α → Except String α
  | .ok a => .ok a
  | .error e => .error (ctx ++ pathSep ++ e)

/-- An error from `withCtx`s as `path: message`, the path written like `sections[0].items[3]`. -/
def renderError (e : String) : String :=
  match (e.splitOn pathSep).reverse with
  | [] => e
  | [msg] => msg
  | msg :: path =>
    let p := path.reverse.foldl (init := "") fun acc seg =>
      if acc.isEmpty || seg.startsWith "[" || seg.startsWith "(" then acc ++ seg else acc ++ "." ++ seg
    p ++ ": " ++ msg

/-- The value of field `k`, if `j` is an object that has it. -/
def lookup? (j : Json) (k : String) : Option Json :=
  match j with
  | .obj kvs => kvs[k]?
  | _ => none

/-- The value of a required field. -/
def field (j : Json) (k : String) : Except String Json :=
  match j with
  | .obj kvs => match kvs[k]? with
    | some v => .ok v
    | none => .error s!"missing field \"{k}\""
  | _ => .error s!"expected an object with field \"{k}\""

/-- Decode a required field. -/
def fieldAs {α} (j : Json) (k : String) (dec : Json → Except String α) : Except String α := do
  withCtx k (dec (← field j k))

/-- Decode an optional field: `default` when absent. -/
def fieldD {α} (j : Json) (k : String) (default : α) (dec : Json → Except String α) :
    Except String α :=
  match lookup? j k with
  | none => .ok default
  | some v => withCtx k (dec v)

/-- `null`. -/
def isNull : Json → Bool
  | .null => true
  | _ => false

@[simp] theorem isNull_obj (l : List (String × Json)) : isNull (obj l) = false := rfl
@[simp] theorem isNull_null : isNull .null = true := rfl
@[simp] theorem isNull_str (s : String) : isNull (.str s) = false := rfl
@[simp] theorem isNull_num (n : JsonNumber) : isNull (.num n) = false := rfl
@[simp] theorem isNull_bool (b : Bool) : isNull (.bool b) = false := rfl
@[simp] theorem isNull_arr (a : Array Json) : isNull (.arr a) = false := rfl

/-- A string. -/
def isStr : Json → Bool
  | .str _ => true
  | _ => false

@[simp] theorem isStr_obj (l : List (String × Json)) : isStr (obj l) = false := rfl
@[simp] theorem isStr_str (s : String) : isStr (.str s) = true := rfl

/-- Decode an optional field that may also be `null`: `none` when absent or `null`. -/
def fieldOpt {α} (j : Json) (k : String) (dec : Json → Except String α) :
    Except String (Option α) :=
  match lookup? j k with
  | none => .ok none
  | some v => if isNull v then .ok none else withCtx k (some <$> dec v)

/-- Reject objects with fields outside `allowed` (catches misspelt optional fields). -/
def checkKeys (j : Json) (allowed : List String) : Except String Unit :=
  match j with
  | .obj kvs => match kvs.keys.find? (fun k => !allowed.contains k) with
    | some k => .error s!"unknown field {quoteUser k}"
    | none => .ok ()
  | _ => .error "expected an object"

/-- A string. -/
def getStr : Json → Except String String
  | .str s => .ok s
  | _ => .error "expected a string"

/-- A Boolean. -/
def getBool : Json → Except String Bool
  | .bool b => .ok b
  | _ => .error "expected true or false"

/-- An integer: a JSON number whose value is integral (`3`, `3.0` and `30e-1` are all 3).

The parser keeps a negative exponent as it is (`1e-999999999` is mantissa 1, exponent
999999999), so `10 ^ e` is only computed when it cannot exceed the mantissa: a zero mantissa is 0
whatever the exponent, and a nonzero mantissa with fewer decimal digits than the exponent is not
divisible by `10 ^ e`. -/
def getInt : Json → Except String Int
  | .num ⟨m, e⟩ =>
    if e = 0 then .ok m
    else if m = 0 then .ok 0
    else if (Nat.toDigits 10 m.natAbs).length < e then .error "expected an integer"
    else if m % (10 ^ e : Nat) = 0 then .ok (m / (10 ^ e : Nat)) else .error "expected an integer"
  | _ => .error "expected an integer"

/-- A natural number. -/
def getNat (j : Json) : Except String Nat := do
  let i ← getInt j
  if 0 ≤ i then return i.toNat else throw s!"expected a non-negative integer, got {i}"

/-- An integer in `[lo, hi)`. -/
def getIntIn (lo hi : Int) (j : Json) : Except String Int := do
  let i ← getInt j
  if lo ≤ i ∧ i < hi then return i else throw s!"integer {i} out of range [{lo}, {hi})"

/-- The elements of an array. -/
def getArr : Json → Except String (List Json)
  | .arr xs => .ok xs.toList
  | _ => .error "expected an array"

/-- Decode every element of an array, prefixing errors with the element's index. -/
def getList {α} (dec : Json → Except String α) (j : Json) : Except String (List α) := do
  let xs ← getArr j
  xs.zipIdx.mapM fun (x, i) => withCtx s!"[{i}]" (dec x)

/-- One of a fixed list of string values. -/
def getEnum {α} (table : List (String × α)) (what : String) (j : Json) : Except String α := do
  let s ← getStr j
  match table.lookup s with
  | some a => .ok a
  | none => .error s!"unknown {what} {quoteUser s}"

/-! ## Lemmas -/

theorem compare_string_eq_iff {a b : String} : compare a b = .eq ↔ a = b :=
  Std.LawfulEqCmp.compare_eq_iff_eq

theorem mem_of_lookup {l : List (String × Json)} {k : String} {v : Json}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨k', v'⟩ := p
    by_cases hk : k = k'
    · subst hk; simp at h; subst h; simp
    · have : (k == k') = false := by simpa using hk
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_none {l : List (String × Json)} {k : String} (h : l.lookup k = none) :
    (l.map Prod.fst).contains k = false := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k', v'⟩ := p
    by_cases hk : k = k'
    · subst hk; simp at h
    · have : (k == k') = false := by simpa using hk
      have h' : l.lookup k = none := by simpa [List.lookup, this] using h
      have := ih h'
      simp only [List.map_cons, List.contains_cons, this, Bool.or_false]
      simpa using hk

/-- A field of `obj l` is the first binding of its key in `l`. -/
theorem obj_lookup {l : List (String × Json)} (hd : (l.map (·.1)).Nodup) (k : String) :
    lookup? (obj l) k = l.lookup k := by
  simp only [lookup?, obj]
  cases h : l.lookup k with
  | some v =>
    rw [Std.TreeMap.Raw.getElem?_ofList_of_mem (k := k) Std.ReflCmp.compare_self ?_
      (mem_of_lookup h)]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hd
    exact hd.imp fun h h' => h (compare_string_eq_iff.mp h')
  | none => exact Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false (lookup_none h)

theorem field_eq (j : Json) (k : String) :
    field j k = match lookup? j k with
      | some v => .ok v
      | none => .error (match j with
        | .obj _ => s!"missing field \"{k}\""
        | _ => s!"expected an object with field \"{k}\"") := by
  cases j <;> simp [field, lookup?] <;> split <;> simp_all

theorem field_of_lookup {j : Json} {k : String} {v : Json} (h : lookup? j k = some v) :
    field j k = .ok v := by
  rw [field_eq, h]

theorem fieldAs_of_lookup {α} {j : Json} {k : String} {v : Json} (h : lookup? j k = some v)
    (dec : Json → Except String α) {a : α} (ha : dec v = .ok a) : fieldAs j k dec = .ok a := by
  simp [fieldAs, field_of_lookup h, ha, withCtx, bind, Except.bind]

theorem fieldD_of_lookup {α} {j : Json} {k : String} {v : Json} (h : lookup? j k = some v)
    (d : α) (dec : Json → Except String α) {a : α} (ha : dec v = .ok a) :
    fieldD j k d dec = .ok a := by
  simp [fieldD, h, ha, withCtx]

theorem fieldOpt_of_lookup_null {α} {j : Json} {k : String} (h : lookup? j k = some .null)
    (dec : Json → Except String α) : fieldOpt j k dec = .ok none := by
  simp [fieldOpt, h, isNull]

theorem fieldOpt_of_lookup {α} {j : Json} {k : String} {v : Json} (h : lookup? j k = some v)
    (hv : v ≠ .null) (dec : Json → Except String α) {a : α} (ha : dec v = .ok a) :
    fieldOpt j k dec = .ok (some a) := by
  unfold fieldOpt; rw [h]
  cases v <;> first | exact absurd rfl hv | simp [ha, isNull, withCtx, Functor.map, Except.map]

/-- An object whose keys are all allowed passes `checkKeys`. -/
theorem checkKeys_obj {l : List (String × Json)} {allowed : List String}
    (h : ∀ k ∈ l.map (·.1), k ∈ allowed) : checkKeys (obj l) allowed = .ok () := by
  simp only [checkKeys, obj]
  split
  · rename_i k hk
    have hmem : k ∈ (Std.TreeMap.Raw.ofList l compare).keys := List.mem_of_find?_eq_some hk
    have hn := List.find?_some hk
    rw [Std.TreeMap.Raw.mem_keys Std.TreeMap.Raw.WF.ofList, Std.TreeMap.Raw.mem_ofList] at hmem
    have := h k (by simpa using hmem)
    simp [this] at hn
  · rfl

/-- Decoding the encodings of a list's elements. -/
theorem mapM_map_ok {α β} {f : α → β} {g : β → Except String α} :
    ∀ {l : List α}, (∀ a ∈ l, g (f a) = .ok a) → (l.map f).mapM g = .ok l
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a (by simp)
    have hl := mapM_map_ok (l := l) fun x hx => h x (by simp [hx])
    simp [List.mapM_cons, ha, hl, bind, Except.bind, pure, Except.pure]

theorem zipIdx_mapM_ok {α β} {f : α → β} {g : β → Except String α} (ctx : Nat → String) :
    ∀ {l : List α} {n : Nat}, (∀ a ∈ l, g (f a) = .ok a) →
      ((l.map f).zipIdx n).mapM (fun (x, i) => withCtx (ctx i) (g x)) = .ok l
  | [], _, _ => rfl
  | a :: l, n, h => by
    have ha := h a (by simp)
    have hl := zipIdx_mapM_ok ctx (l := l) (n := n + 1) fun x hx => h x (by simp [hx])
    rw [List.map_cons, List.zipIdx_cons, List.mapM_cons, hl]
    simp [ha, withCtx, bind, Except.bind, pure, Except.pure]

/-- Decoding a list encoded as an array. -/
theorem getList_arr {α} {f : α → Json} {dec : Json → Except String α} {l : List α}
    (h : ∀ a ∈ l, dec (f a) = .ok a) : getList dec (arr (l.map f)) = .ok l := by
  simp only [getList, getArr, arr, bind, Except.bind]
  exact zipIdx_mapM_ok (fun i => s!"[{i}]") (n := 0) h

theorem getInt_int (i : Int) : getInt (int i) = .ok i := by
  simp [getInt, int]

theorem getNat_nat (n : Nat) : getNat (nat n) = .ok n := by
  simp [getNat, nat, getInt_int, bind, Except.bind, pure, Except.pure]

theorem getIntIn_int {lo hi i : Int} (h1 : lo ≤ i) (h2 : i < hi) : getIntIn lo hi (int i) = .ok i := by
  simp [getIntIn, getInt_int, h1, h2, bind, Except.bind, pure, Except.pure]

theorem getEnum_ok {α} {table : List (String × α)} {what s : String} {a : α}
    (h : table.lookup s = some a) : getEnum table what (.str s) = .ok a := by
  simp [getEnum, getStr, h, bind, Except.bind]

end VerifiedAsm.JsonFmt
