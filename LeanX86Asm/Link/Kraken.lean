/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Kraken
public import Kraken.X64.OmniSemantics
public import Kraken.X64.Sep
public import Kraken.Tactics
public import Kraken.SeparationTactics

/-!
# Kraken, for the link model

The link model's files are not modules (they import the encoder's), so they import Kraken's
semantics, separation logic and proof tactics through this module.
-/
