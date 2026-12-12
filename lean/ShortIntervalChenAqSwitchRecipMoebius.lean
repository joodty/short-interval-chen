/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaProgression

/-! Inclusion-exclusion on a true interval (L/p,R/p] compared directly
with (R-L)/(p*d). Each divisor costs at most one endpoint error. -/
namespace ChenAqRecip
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1350000

lemma indicator {q : ℕ} (hq : 0 < q) (b : ℕ) :
    (if b.Coprime q then (1:ℝ) else 0) =
      ∑ d∈q.divisors, if d ∣ b then (μ d:ℝ) else 0 := by
  have hg := (Nat.gcd_pos_of_pos_right b hq).ne'
  have hs : q.divisors.filter (fun d => d ∣ b) = (b.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors,hq.ne',hg,Nat.dvd_gcd_iff,and_comm]
  have hi := congrArg (fun f : ArithmeticFunction ℝ => f (b.gcd q))
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R:=ℝ))
  rw [←sum_filter,hs]
  simpa only [ArithmeticFunction.coe_zeta_mul_apply,ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply,Nat.coprime_iff_gcd_eq_one] using hi.symm

lemma expand {q : ℕ} (hq : 0 < q) (L R : ℕ) :
    (∑ b∈Ioc L R, if b.Coprime q then (1:ℝ) else 0) =
      ∑ d∈q.divisors, (μ d:ℝ)*(((Ioc L R).filter (d ∣ ·)).card:ℝ) := by
  simp_rw [indicator hq]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]

lemma one_period (q : ℕ) :
    (∑ b∈Ioc 0 q, if b.Coprime q then (1:ℝ) else 0) = (q.totient:ℝ) := by
  let f (b : ℕ) : ℝ := if b.Coprime q then 1 else 0
  have hs : Ioc 0 q = (range (q+1)).erase 0 := by
    ext i
    simp only [mem_Ioc,mem_erase,mem_range]
    omega
  have he : f q = f 0 := by simp [f,Nat.coprime_iff_gcd_eq_one]
  have ht := add_sum_erase (range (q+1)) f (mem_range.mpr (Nat.succ_pos q))
  rw [sum_range_succ,he,add_comm] at ht
  have h : ∑ b∈Ioc 0 q, f b = ∑ b∈range q, f b := by
    rw [hs]
    exact add_right_cancel ht
  change ∑ b∈Ioc 0 q,f b = _
  rw [h,Nat.totient_eq_card_coprime]
  unfold f
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext b
  simp only [mem_filter,Nat.coprime_comm]

lemma phi_expansion {q : ℕ} (hq : 0 < q) :
    (q.totient:ℝ) = ∑ d∈q.divisors, (μ d:ℝ)*((q:ℝ)/d) := by
  rw [←one_period,expand hq]
  apply sum_congr rfl
  intro d hd
  have hd0 : (d:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)).ne'
  rw [Nat.Ioc_filter_dvd_card_eq_div,Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]

lemma interval {p d L R : ℕ} (hp : 0 < p) (hd : 0 < d) (hl : L≤R) :
    |(((Ioc (L/p) (R/p)).filter (d ∣ ·)).card:ℝ) - ((R:ℝ)-L)/p/d| ≤ 1 := by
  have h := ChenNovaTypeI.count_err L R 0 (p*d) (Nat.mul_pos hp hd) hl
  have hc := ChenNovaTypeI.counts (L/p) (R/p) d (Nat.div_le_div_right hl)
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at hc
  have he := ChenNovaTypeI.counts L R (p*d) hl
  have hs := Nat.add_right_cancel (hc.trans he.symm)
  rw [hs,div_div]
  simpa only [add_zero,Nat.cast_sub hl,Nat.cast_mul] using h

#print axioms phi_expansion
#print axioms interval
end ChenAqRecip
