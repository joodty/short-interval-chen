/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenLPLogBase

/-! A uniform bound for batches with a common lower endpoint controls
the first Type I sum. The coefficients remain independent of q. -/

namespace ChenLPLog
open Finset ArithmeticFunction ChenAtlasV ChenNovaVaughan ChenAqUnit ChenAqRecip
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1400000
noncomputable section
variable {N L R W V₀ q p b : ℕ} {Q X : Finset ℕ} {U : ℕ → ℕ} {B : ℝ}

theorem averaged (hl : L≤R) (he : R≤N) (hg : 1≤Real.log N) (hb : 0≤B)
    (hd : ∀ Z : ℕ,L≤Z → Z≤R → ∀ c : ℕ→ℝ,(∀ p∈Ioc V₀ W,|c p|≤Real.log N) →
      (∑ q∈Q, |batch N q Z R ((Ioc V₀ W).filter (fun p => p≤U q)) c|) ≤ B) :
    (∑ q∈Q, |large N q L R ((Ioc V₀ W).filter (fun p => p≤U q))|) ≤ B := by
  let Y (q : ℕ) := (Ioc V₀ W).filter (fun p => p≤U q)
  have hy (q : ℕ) : ∀ p∈Y q,0<p := fun p hp =>
    (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hn : 0<Real.log N := by linarith
  have hRN : Real.log R ≤ Real.log N := by
    by_cases hr : R=0
    · simpa [hr] using hn.le
    · exact Real.log_le_log (by positivity) (Nat.cast_le.mpr he)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ q∈Q, ∑ z∈range R,increment z * |batch N q (max L z) R (Y q) (coeff N z)| := by
      apply sum_le_sum
      intro q _
      rw [←abs_of_pos hn,←abs_mul,expand N q L R (hy q)]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro z _
      rw [abs_mul,abs_of_nonneg (increment_nonneg z)]
    _ ≤ ∑ z∈range R,increment z * B := by
      rw [sum_comm]
      apply sum_le_sum
      intro z hz
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hd _ (le_max_left _ _) (max_le hl (mem_range.mp hz).le) _
          (fun p _ => coeff_le N z p)) (increment_nonneg _)
    _ ≤ _ := by
      rw [←sum_mul,increment_total]
      exact mul_le_mul_of_nonneg_right hRN hb

theorem first_opt (hl : L≤R) (he : R≤N) (hw : W≤L)
    (hq : ∀ q∈Q,0<q ∧ q.Coprime N) (hu : ∀ q∈Q,U q≤W)
    (hg : 1≤Real.log N) (hb : 0≤B)
    (hd : ∀ Z : ℕ,L≤Z → Z≤R → ∀ c : ℕ→ℝ,(∀ p∈Ioc V₀ W,|c p|≤Real.log N) →
      (∑ q∈Q, |batch N q Z R ((Ioc V₀ W).filter (fun p => p≤U q)) c|) ≤ B) :
    (∑ q∈Q,|box L R 0 (min (U q) R) 0 (fun i => (μ i:ℝ)) (fun j => Real.log j) (row N q)|) ≤
      2*Real.log N*V₀*Q.card + B := by
  have hd' := averaged hl he hg hb hd
  apply le_trans _ (add_le_add le_rfl hd')
  rw [show 2*Real.log N*V₀*Q.card = ∑ _q∈Q,2*(V₀:ℝ)*Real.log N by
    rw [sum_const,nsmul_eq_mul];ring,←sum_add_distrib]
  apply sum_le_sum
  intro q h
  rw [split_box N q L R _ (hu q h) (hw.trans hl)]
  apply (abs_add_le _ _).trans
  exact add_le_add (log_error hl he (hq q h).1 (hq q h).2 (min_le_right _ _)) le_rfl

theorem first (hl : L≤R) (he : R≤N) (hw : W≤L)
    (hq : ∀ q∈Q,0<q ∧ q.Coprime N) (hu : ∀ q∈Q,U q≤W)
    (hg : 1≤Real.log N) (hb : 0≤B)
    (hd : ∀ Z : ℕ,L≤Z → Z≤R → ∀ c : ℕ→ℝ,(∀ p∈Ioc V₀ W,|c p|≤Real.log N) →
      (∑ q∈Q, |batch N q Z R ((Ioc V₀ W).filter (fun p => p≤U q)) c|) ≤ B) :
    (∑ q∈Q,|box L R 0 (min (U q) R) 0 (fun i => (μ i:ℝ)) (fun j => Real.log j) (row N q)|) ≤
      2*Real.log N*V₀*Q.card + (1+Real.log N)*B := by
  apply (first_opt hl he hw hq hu hg hb hd).trans
  exact add_le_add le_rfl (le_mul_of_one_le_left hb (by linarith))

#print axioms averaged
#print axioms first_opt
#print axioms first
end
end ChenLPLog
