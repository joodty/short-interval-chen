/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two successive counts of entries above a threshold give a lower bound for
the sum of positive parts. The row and column counts are hypotheses.
The entries may have either sign, and the threshold may be zero.
-/

namespace ChenPulse.MeanBridge
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

lemma lower {s : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (f : ℕ → ℝ) {m l : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hf : ∀ i, 0 ≤ f i) (hn : l < ((s.filter P).card : ℝ))
    (hi : ∀ i, P i → m < f i) :
    l * m < ∑ i ∈ s, f i := by
  have hs : (s.filter P).Nonempty := card_pos.mp (by exact_mod_cast hl.trans_lt hn)
  calc
    _ ≤ ((s.filter P).card : ℝ) * m := mul_le_mul_of_nonneg_right hn.le hm
    _ = ∑ _i ∈ s.filter P, m := by rw [sum_const, nsmul_eq_mul]
    _ < ∑ i ∈ s.filter P, f i :=
      sum_lt_sum_of_nonempty hs fun i h => hi i (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hf i

/-- Rows in which more than `q` entries exceed `m` in the square `[1,U]²`. -/
def rows (C : ℕ → ℕ → ℝ) (U : ℕ) (q m : ℝ) : Finset ℕ :=
  (Icc 1 U).filter fun i =>
    q < (((Icc 1 U).filter fun j => m < C i j).card : ℝ)

/-- A two-level density estimate with arbitrary nonnegative count thresholds. -/
theorem mean_of_rows (C : ℕ → ℕ → ℝ) (U : ℕ) {p q m : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hn : p < ((rows C U q m).card : ℝ)) :
    p * (q * m) < ∑ i ∈ Icc 1 U, ∑ j ∈ Icc 1 U, max (C i j) 0 := by
  unfold rows at hn
  refine lower (fun i => ∑ j ∈ Icc 1 U, max (C i j) 0)
    (mul_nonneg hq hm) hp (fun _ => sum_nonneg fun _ _ => le_max_right _ _) hn ?_
  intro i hi
  exact lower (fun j => max (C i j) 0) hm hq (fun _ => le_max_right _ _) hi
    (fun _ h => lt_of_lt_of_le h (le_max_left _ _))

/-- The two count losses add to 183. -/
theorem mean_183 (C : ℕ → ℕ → ℝ) (U : ℕ) {L m : ℝ} (hL : 0 < L) (hm : 0 ≤ m)
    (hn : (U : ℝ) / (3 * L^29) < ((rows C U (U / (3 * L^154)) m).card : ℝ)) :
    (U : ℝ)^2 * m / (9 * L^183) <
      ∑ i ∈ Icc 1 U, ∑ j ∈ Icc 1 U, max (C i j) 0 := by
  have e : (U : ℝ)^2 * m / (9 * L^183) =
      U / (3 * L^29) * (U / (3 * L^154) * m) := by
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    ring
  rw [e]
  exact mean_of_rows C U (p := U / (3 * L^29)) (q := U / (3 * L^154))
    (by positivity) (by positivity) hm hn

/-- A further loss of 17 from the entry threshold gives 200 in total. -/
theorem mean_200 (C : ℕ → ℕ → ℝ) (U : ℕ) {L κ H : ℝ} (hL : 0 < L) (hH : 0 ≤ H)
    (hn : (U : ℝ) / (3 * L^29) <
      ((rows C U (U / (3 * L^154)) (8 * κ^2 * H / L^17)).card : ℝ)) :
    8 * κ^2 * H * (U : ℝ)^2 / (9 * L^200) <
      ∑ i ∈ Icc 1 U, ∑ j ∈ Icc 1 U, max (C i j) 0 := by
  have e : 8 * κ^2 * H * (U : ℝ)^2 / (9 * L^200) =
      (U : ℝ)^2 * (8 * κ^2 * H / L^17) / (9 * L^183) := by
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    ring
  rw [e]
  exact mean_183 C U (m := 8 * κ^2 * H / L^17) hL (by positivity) hn

#print axioms lower
#print axioms mean_of_rows
#print axioms mean_183
#print axioms mean_200

end
end ChenPulse.MeanBridge
