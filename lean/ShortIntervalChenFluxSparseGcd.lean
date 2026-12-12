/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Gaps with a large common divisor of Q are covered by the sets
of positive multiples of the corresponding divisors. -/
namespace ChenFlux
open Finset
open scoped Classical

noncomputable def rough (Q : ℕ) (W V : ℝ) :=
  (Ioc 0 ⌊W⌋₊).filter fun m : ℕ => V < (m.gcd Q:ℝ)

theorem rough_card_sharp {Q : ℕ} {W V : ℝ} (hq : 0 < Q) (hw : 0 ≤ W) (hv : 0 < V) :
    ((rough Q W V).card:ℝ) ≤
      ((Q.divisors.filter (fun t : ℕ => V < (t:ℝ))).card:ℝ) * (W/V) := by
  let D := Q.divisors.filter (fun t : ℕ => V < (t:ℝ))
  let F (t : ℕ) := (Ioc 0 ⌊W⌋₊).filter (fun m => t ∣ m)
  have hs : rough Q W V ⊆ D.biUnion F := by
    intro m hm
    obtain ⟨hi,hg⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨m.gcd Q,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m Q,hq.ne'⟩,hg⟩,
      mem_filter.mpr ⟨hi,Nat.gcd_dvd_left m Q⟩⟩
  have hc : (rough Q W V).card ≤ ∑ t∈D,(F t).card :=
    (card_le_card hs).trans card_biUnion_le
  calc
    _ ≤ ∑ t∈D,((F t).card:ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _∈D,W/V := by
      apply sum_le_sum
      intro t ht
      have hl : V < (t:ℝ) := (mem_filter.mp ht).2
      unfold F
      rw [Nat.Ioc_filter_dvd_card_eq_div]
      exact (Nat.cast_div_le ..).trans ((div_le_div_of_nonneg_right (Nat.floor_le hw)
        (Nat.cast_nonneg t)).trans (div_le_div_of_nonneg_left hw hv hl.le))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem rough_card {Q : ℕ} {W V : ℝ} (hq : 0 < Q) (hw : 0 ≤ W) (hv : 0 < V) :
    ((rough Q W V).card:ℝ) ≤ Q.divisors.card * (W/V) :=
  (rough_card_sharp hq hw hv).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (by positivity))

#print axioms rough_card_sharp
#print axioms rough_card
end ChenFlux
