/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenElementaryOmega
open Filter Finset Real
open scoped Classical Topology

/-- Each distinct prime above a fixed threshold pays its own factor 3. -/
theorem weight_any_power (s : ℝ) (hs : 0<s) : ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1≤n →
    (3:ℝ)^n.primeFactors.card ≤ C*(n:ℝ)^s := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (((tendsto_rpow_atTop hs).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (3:ℝ))
  refine ⟨3^K,by positivity,?_⟩
  intro n hn
  let F := n.primeFactors
  let A := F.filter (fun p => p<K)
  let B := F.filter (fun p => ¬p<K)
  have hcard : A.card+B.card=F.card := card_filter_add_card_filter_not (s:=F) (fun p => p<K)
  have hAc : A.card≤K := by
    have hsub : A⊆range K := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card hsub
  have hprod (S : Finset ℕ) : (∏ p∈S,(p:ℝ)^s)=((∏ p∈S,p:ℕ):ℝ)^s := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [prod_insert hp,prod_insert hp,ih,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hBd : (∏ p∈B,p) ∣ n := by
    apply Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).prime)
    intro p hp
    exact Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
  have hB : (3:ℝ)^B.card≤(n:ℝ)^s := by
    calc
      _ = ∏ _p∈B,(3:ℝ) := by simp
      _ ≤ ∏ p∈B,(p:ℝ)^s := prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp =>
        hK p (le_of_not_gt (mem_filter.mp hp).2))
      _ = _ := hprod B
      _ ≤ (n:ℝ)^s := Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hBd)) hs.le
  change (3:ℝ)^F.card≤_
  rw [←hcard,pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hAc) hB (by positivity) (by positivity)

end ChenElementaryOmega
#print axioms ChenElementaryOmega.weight_any_power
