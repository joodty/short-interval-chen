/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Weak duality with arbitrary nonnegative incidence counts. A column can
stand for a whole subtuple, not just for a single prime. The remaining lemmas
are the two-coordinate tests used in the continuous argument. -/
namespace ChenAster.Dual
open Finset
set_option maxHeartbeats 900000

theorem weak {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (cost price : ι → ℝ) (upper k : κ → ℝ) (inc : κ → ι → ℝ) (L : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ price i)
    (hk : ∀ j ∈ J, 0 ≤ k j ∧ k j ≤ upper j)
    (hc : ∀ i ∈ I, (∑ j ∈ J, k j * inc j i) ≤ cost i) :
    L - (∑ i ∈ I, cost i * price i) -
      (∑ j ∈ J, upper j * max 0 (1 - ∑ i ∈ I, inc j i * price i)) ≤
    L - ∑ j ∈ J, k j := by
  have hm : (∑ j ∈ J, k j * (∑ i ∈ I, inc j i * price i)) ≤
      ∑ i ∈ I, cost i * price i := by
    simp_rw [mul_sum, ←mul_assoc]
    rw [sum_comm]
    exact sum_le_sum fun i hi => by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (hc i hi) (hp i hi)
  have ht : (∑ j ∈ J, k j * (1 - ∑ i ∈ I, inc j i * price i)) ≤
      ∑ j ∈ J, upper j * max 0 (1 - ∑ i ∈ I, inc j i * price i) := by
    apply sum_le_sum
    intro j hj
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (hk j hj).1)
      (mul_le_mul_of_nonneg_right (hk j hj).2 (le_max_left ..))
  simp_rw [mul_sub,mul_one,sum_sub_distrib] at ht
  linarith only [hm, ht]

theorem pair {s D : ℝ} (hs : 0 ≤ s) (hd : s < D) (hu : D ≤ 421/1000) :
    (19/2:ℝ)/(1-s) ≤ 4/(D-s) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem small_pair {s r : ℝ} (hs : s ≤ 421/1000) (hr : 93/100 ≤ r) :
    (19/2:ℝ)/(r-s) * (18/1000) ≤ 1122/1000 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith

noncomputable def tilt (s : ℝ) : ℝ := if s ≤ 7/100 then 1-s else 0

theorem tilt_gap {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    a * tilt (s+a) ≤ tilt s - tilt (s+a) := by
  unfold tilt
  split_ifs <;> nlinarith

#print axioms weak
#print axioms pair
#print axioms small_pair
#print axioms tilt_gap
end ChenAster.Dual
