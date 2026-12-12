/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenLiftSplit

/-! The complementary factor is either prime or a proper prime power.
Keep the same strict cutoff in both contributions. -/
namespace ChenLift
open Finset ArithmeticFunction ChenAqRecip
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

def onlyPrime (W d p : ℕ) : ℝ :=
  ∑ b∈Ioc 0 (W/d), if b∣p ∧ W<d*(p/b) ∧ (p/b).Prime then Real.log (p/b:ℕ) else 0

def powerError (W d p : ℕ) : ℝ :=
  ∑ b∈Ioc 0 (W/d), if b∣p ∧ W<d*(p/b) ∧ ¬(p/b).Prime then vonMangoldt (p/b) else 0

lemma onlyPrime_nonneg (W d p : ℕ) : 0 ≤ onlyPrime W d p :=
  sum_nonneg fun _ _ => by split <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl

lemma powerError_nonneg (W d p : ℕ) : 0 ≤ powerError W d p :=
  sum_nonneg fun _ _ => by split <;> first | exact vonMangoldt_nonneg | exact le_rfl

theorem prime_exact (W d p : ℕ) : primePart W d p = onlyPrime W d p + powerError W d p := by
  rw [primePart,onlyPrime,powerError,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases h : (p/b).Prime
  · simp [h,vonMangoldt_apply_prime h]
  · simp [h]

theorem split_primes {W d p : ℕ} (hp : 0<p) (hd : 0<d) :
    splitLog W d p =
      Real.log p - smallPart W d p - onlyPrime W d p - powerError W d p := by
  rw [split_exact hp hd,prime_exact,sub_add_eq_sub_sub]

theorem powerError_le {W d p : ℕ} (hp : 0<p) (hd : 0<d) :
    powerError W d p ≤ Real.log p := by
  have h := (part_bounds (W:=W) hp hd).2.2
  rw [prime_exact] at h
  exact (le_add_of_nonneg_left (onlyPrime_nonneg W d p)).trans
    ((le_add_of_nonneg_left (small_nonneg W d p)).trans h)

theorem power_factor {W d p : ℕ} (hd : 0<d) (he : powerError W d p ≠ 0) :
    ∃ b q j : ℕ, b∈Ioc 0 (W/d) ∧ q.Prime ∧ 2≤j ∧ p=b*q^j ∧
      W/d<q^j ∧ d*b≤W ∧ p*d=d*b*q^j := by
  obtain ⟨b,hb,hv⟩ := exists_ne_zero_of_sum_ne_zero he
  have hx : b∣p ∧ W<d*(p/b) ∧ ¬(p/b).Prime := by
    by_contra hh
    exact hv (ite_eq_right hh)
  rw [ite_eq_left hx] at hv
  obtain ⟨q,j,hq,hj,heq⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hv)
  have hj' : 2≤j := by
    by_contra! h
    have ha : j=1 := by omega
    rw [ha,pow_one] at heq
    exact hx.2.2 (heq ▸ hq)
  have hp : p=b*q^j := by rw [heq,Nat.mul_div_cancel' hx.1]
  refine ⟨b,q,j,hb,hq,hj',hp,?_,?_,?_⟩
  · rw [heq,Nat.div_lt_iff_lt_mul hd,Nat.mul_comm (p/b) d]
    exact hx.2.1
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp (mem_Ioc.mp hb).2
  · rw [hp]
    ring

def exceptional (W n : ℕ) : Prop :=
  ∃ i q j : ℕ, i∈Ioc 0 W ∧ q.Prime ∧ 2≤j ∧ n=i*q^j

theorem power_exceptional {W d p : ℕ} (hd : 0<d) (he : powerError W d p ≠ 0) :
    exceptional W (p*d) := by
  obtain ⟨b,q,j,hb,hq,hj,_,_,hu,hn⟩ := power_factor hd he
  exact ⟨d*b,q,j,mem_Ioc.mpr ⟨Nat.mul_pos hd (mem_Ioc.mp hb).1,hu⟩,hq,hj,hn⟩

#print axioms prime_exact
#print axioms split_primes
#print axioms power_factor
#print axioms power_exceptional
end
end ChenLift
