/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Reciprocity phase for the exact physical endpoints. -/
namespace ChenAqRecip

noncomputable def inv (p q : ℕ) : ℕ :=
  if hp : 0 < p then
    letI : NeZero p := ⟨hp.ne'⟩
    ((q : ZMod p)⁻¹).val
  else 0

noncomputable def phase (N Z p q : ℕ) : ℝ :=
  (N:ℝ)*(inv p q:ℝ)/p + ((Z:ℝ)-N)/p/q

lemma inv_eq {p : ℕ} [NeZero p] (q : ℕ) :
    inv p q = ((q : ZMod p)⁻¹).val := by
  simp [inv,NeZero.pos p]

lemma inv_cast {p q : ℕ} [NeZero p] :
    (inv p q : ZMod p) = (q : ZMod p)⁻¹ := by
  rw [inv_eq,ZMod.natCast_zmod_val]

#print axioms inv_cast
end ChenAqRecip
