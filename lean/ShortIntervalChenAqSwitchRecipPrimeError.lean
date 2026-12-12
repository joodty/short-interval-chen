/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchRecipPrimes

/-! Eliminate nonprime powers and the primes of N after taking the
difference of the reciprocal phases. The difference is bounded by one. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenAtlasV
open scoped Classical
set_option maxHeartbeats 1400000
noncomputable section

lemma fract_diff (x y : ℝ) : |Int.fract x - Int.fract y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [Int.fract_nonneg x,Int.fract_nonneg y,
    Int.fract_lt_one x,Int.fract_lt_one y]

lemma powers {V W N : ℕ} (_hN : 2 ≤ N) (hw : W ≤ N) :
    (∑ p∈(Ioc V W).filter (fun p => ¬p.Prime), vonMangoldt p) ≤
      2*Real.sqrt W*Real.log N := by
  have hl := Real.log_natCast_nonneg N
  by_cases h : 2 ≤ W
  · have hw' : (2:ℝ) ≤ W := by exact_mod_cast h
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.log_le_log (show (0:ℝ) < W by linarith) (Nat.cast_le.mpr hw)) (by positivity))
    apply le_trans _ (Chebyshev.psi_sub_theta_le (x:=(W:ℝ)) (by linarith))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hi,hp⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,h₂⟩,hp⟩
    · exact fun _ _ _ => vonMangoldt_nonneg
  apply le_trans (b:=0) _ (by positivity)
  apply le_of_eq
  apply sum_eq_zero
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  simp [show p=1 by omega]

lemma primes_of_N {N : ℕ} (hN : 2 ≤ N) (V W : ℕ) :
    (∑ p∈(Ioc V W).filter (fun p => p∣N), vonMangoldt p) ≤ Real.log N := by
  rw [←vonMangoldt_sum]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hp => Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2,by omega⟩)
    (fun _ _ _ => vonMangoldt_nonneg)

lemma mangoldt_le {N V W : ℕ} (hw : W ≤ N) :
    (∑ p∈Ioc V W, vonMangoldt p) ≤ W*Real.log N := by
  have hl := Real.log_natCast_nonneg N
  calc
    _ ≤ ∑ _p∈Ioc V W, Real.log N := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hp
      exact vonMangoldt_le_log.trans (Real.log_le_log
        (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (h₂.trans hw)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hl

lemma clean {N q L R V W : ℕ} (hN : 2 ≤ N) (hw : W ≤ N) :
    |primeBand N q L R V W - fractBand N q L R V W| ≤
      2*Real.sqrt W*Real.log N + Real.log N := by
  apply le_trans _ (add_le_add (powers (V:=V) hN hw) (primes_of_N hN V W))
  unfold primeBand fractBand
  simp only [sum_filter,←sum_sub_distrib,←sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  have hh : |vonMangoldt p*(Int.fract (phase N L p q) - Int.fract (phase N R p q))| ≤
      vonMangoldt p := by
    rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (fract_diff _ _)
  have hn : 0 ≤ vonMangoldt p := vonMangoldt_nonneg
  by_cases hp : p.Prime
  · rw [←vonMangoldt_apply_prime hp]
    split_ifs <;> first | (exfalso; tauto) | (simp only [sub_self,zero_sub,abs_zero,abs_neg,add_zero,zero_add]; linarith only [hn,hh])
  split_ifs <;> first | (exfalso; tauto) | (simp only [sub_self,zero_sub,abs_zero,abs_neg,add_zero,zero_add]; linarith only [hn,hh])

theorem prime_error_sharp {N A H q V W : ℕ} (hN : 2≤N) (he : A+H≤N)
    (hq : 0 < q) (hn : q.Coprime N) (hv : V≤W) (hw : W≤A+H/4) :
    |typeIIq N A H 1 V q - typeIIq N A H 1 W q +
      primeBand N q (A+H/4) (A+H/2) V W| ≤
      (2*Real.sqrt W + 1 + W*((q.divisors.card:ℝ)/q.totient))*Real.log N := by
  have hc : W ≤ N := by omega
  let F := fractBand N q (A+H/4) (A+H/2) V W
  let G := primeBand N q (A+H/4) (A+H/2) V W
  let T := typeIIq N A H 1 V q - typeIIq N A H 1 W q
  have h₁ := (typeII_error he hq hn hv hw).trans
    (mul_le_mul_of_nonneg_right (mangoldt_le hc) (by positivity))
  change |T+G| ≤ _
  rw [show T+G=(T+F)+(G-F) by ring]
  apply (abs_add_le _ _).trans
  exact (add_le_add h₁ (clean hN hc)).trans_eq (by ring)

theorem prime_error {N A H q V W : ℕ} (hN : 2≤N) (he : A+H≤N)
    (hq : 0 < q) (hn : q.Coprime N) (hv : V≤W) (hw : W≤A+H/4) :
    |typeIIq N A H 1 V q - typeIIq N A H 1 W q +
      primeBand N q (A+H/4) (A+H/2) V W| ≤
      4*(2+Real.log N)^3*(Real.sqrt W+1+W*((q.divisors.card:ℝ)/q.totient)) := by
  apply (prime_error_sharp hN he hq hn hv hw).trans
  have hL := Real.log_natCast_nonneg N
  have hl : Real.log N ≤ (2+Real.log N)^3 := by
    exact (show Real.log N ≤ 2+Real.log N by linarith).trans
      (le_self_pow₀ (by linarith) (by decide))
  rw [mul_comm (4*(2+Real.log N)^3),←mul_assoc]
  apply mul_le_mul _ hl hL (by positivity)
  have hs := Real.sqrt_nonneg (W:ℝ)
  have ht : 0 ≤ (W:ℝ)*((q.divisors.card:ℝ)/q.totient) := by positivity
  linarith only [hs,ht]

#print axioms prime_error_sharp
#print axioms prime_error
end
end ChenAqRecip
