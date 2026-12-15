/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import VersoManual
import Tour

open Verso.Genre Manual

/-- The page as a single HTML file, no TeX: `_out/html-single/index.html`. -/
def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .immediately
  emitHtmlMulti := .no

/-- Renders the page; `--output <dir>` chooses the destination (default `_out`). -/
def main := manualMain (%doc Tour) (config := config)
