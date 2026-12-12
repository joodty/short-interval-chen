/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Integral additive phases and twists by an inverse residue. -/
namespace ChenPrism

noncomputable def ph (q : ℕ) [NeZero q] (a : ℤ) : ℂ :=
  ZMod.stdAddChar (a:ZMod q)

noncomputable def invPh (q : ℕ) [NeZero q] (a : ℤ) (k : ℕ) : ℂ :=
  ZMod.stdAddChar ((a:ZMod q)*(k:ZMod q)⁻¹)

#print axioms ph
#print axioms invPh
end ChenPrism
