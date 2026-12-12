/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitBase

/-! Remove the conditional projection onto the units of a divisor e. -/
namespace ChenAqUnit
open Finset
open scoped Classical
set_option maxHeartbeats 580000

noncomputable def high (N m e y : ℕ) : ℝ :=
  row N m y - (if y.Coprime m then (e.totient:ℝ)/m.totient * row N e y else 0)

theorem high_expand {m e : ℕ} (hm : 0 < m) (he : e∣m) (N y : ℕ) :
    high N m e y = (if m∣N-y then (1:ℝ) else 0) -
      (if y.Coprime m ∧ e∣N-y then (e.totient:ℝ)/m.totient else 0) := by
  have he' := Nat.pos_of_dvd_of_pos he hm
  have hφ : (0:ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he'
  have hψ : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  by_cases hy : y.Coprime m
  · have hu := hy.coprime_dvd_right he
    unfold high row
    rw [ite_eq_left hy,ite_eq_left hy,ite_eq_left hu]
    by_cases hd : e∣N-y
    · rw [ite_eq_left hd,ite_eq_left (And.intro hy hd)]
      field_simp
      <;> ring
    · rw [ite_eq_right hd,ite_eq_right (show ¬(y.Coprime m ∧ e∣N-y) from fun h => hd h.2)]
      field_simp
      <;> ring
  · simp [high,row,hy]

#print axioms high_expand
end ChenAqUnit
