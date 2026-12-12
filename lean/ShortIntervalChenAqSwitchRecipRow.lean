/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchRecipEndpoints
import ShortIntervalChenAqSwitchRecipMoebius
import ShortIntervalChenAqAnalyticUnitBase
import ShortIntervalChenNovaVaughan

/-! The unit mean has error at most tau(q)/phi(q), so the only
order-one terms in a progression row are the two fractional parts. -/
namespace ChenAqRecip
open Finset ChenAqUnit
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1300000

theorem unit_error {L R p q : ℕ} (hl : L ≤ R) (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) :
    |(∑ b∈Ioc (L/p) (R/p), if (p*b).Coprime q then (1:ℝ)/q.totient else 0) -
      ((R:ℝ)-L)/p/q| ≤ (q.divisors.card:ℝ)/q.totient := by
  have hφ : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have h₁ : (∑ b∈Ioc (L/p) (R/p), if (p*b).Coprime q then (1:ℝ)/q.totient else 0) =
      (∑ b∈Ioc (L/p) (R/p), if b.Coprime q then (1:ℝ) else 0)/q.totient := by
    rw [sum_div]
    apply sum_congr rfl
    intro b _
    simp only [Nat.coprime_mul_iff_left]
    split_ifs <;> first | tauto | simp
  have h₂ : ((R:ℝ)-L)/p/q = (((R:ℝ)-L)/p/q*q.totient)/q.totient := by field_simp
  rw [h₁,h₂,←sub_div,abs_div,abs_of_pos hφ]
  apply div_le_div_of_nonneg_right _ hφ.le
  rw [expand hq,phi_expansion hq,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _d∈q.divisors,(1:ℝ)) _ (by simp)
  apply sum_le_sum
  intro d hd
  have hd' := Nat.pos_of_mem_divisors hd
  have h₃ : ((R:ℝ)-L)/p/q*((μ d:ℝ)*((q:ℝ)/d)) =
      (μ d:ℝ)*(((R:ℝ)-L)/p/d) := by field_simp
  rw [h₃,←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ChenNovaVaughan.mu_le d)).trans
    (interval hp hd' hl)

theorem row_error {N L R p q : ℕ} (hl : L ≤ R) (he : R ≤ N)
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    |(∑ b∈Ioc (L/p) (R/p), row N q (p*b)) -
      (Int.fract (phase N L p q) - Int.fract (phase N R p q))| ≤
      (q.divisors.card:ℝ)/q.totient := by
  rw [←endpoints hl he hp hq hc]
  unfold row
  rw [sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one,sub_sub_sub_cancel_left,abs_sub_comm]
  exact unit_error hl hp hq hc

lemma row_zero {N p q b : ℕ} (hn : q.Coprime N) (hc : ¬p.Coprime q) (hb : p*b ≤ N) :
    row N q (p*b) = 0 := by
  have hd : ¬q ∣ N-p*b := by
    intro h
    have hg : Nat.gcd q p ∣ N := by
      have ht := dvd_add ((Nat.gcd_dvd_left q p).trans h)
        ((Nat.gcd_dvd_right q p).trans (dvd_mul_right p b))
      rwa [Nat.sub_add_cancel hb] at ht
    exact hc (Nat.Coprime.symm (Nat.eq_one_of_dvd_one
      (hn.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left q p) hg) : q.Coprime p))
  have hu : ¬(p*b).Coprime q := fun h => hc (Nat.coprime_mul_iff_left.mp h).1
  simp [row,hd,hu]

theorem row_zero_sum {N L R p q : ℕ} (he : R ≤ N)
    (hn : q.Coprime N) (hc : ¬p.Coprime q) :
    (∑ b∈Ioc (L/p) (R/p), row N q (p*b)) = 0 := by
  exact sum_eq_zero fun b hb => row_zero hn hc
    ((Nat.mul_le_mul_left p (mem_Ioc.mp hb).2).trans ((Nat.mul_div_le R p).trans he))

#print axioms unit_error
#print axioms row_error
#print axioms row_zero_sum
end ChenAqRecip
