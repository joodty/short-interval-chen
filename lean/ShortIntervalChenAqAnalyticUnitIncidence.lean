/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitBase

/-! Sparse incidence count. For fixed n in the window, there are at
most τ(n)τ(N-n) choices of the two outer indices. -/
namespace ChenAqUnit
open Finset
open scoped Classical
set_option maxHeartbeats 600000

lemma incidences {N A H : ℕ} {R : ℝ} (B : Finset (ℕ×ℕ)) (Z : (ℕ×ℕ)→Finset ℕ)
    (hτ : ∀ n : ℕ, n ≤ N → (n.divisors.card:ℝ) ≤ R)
    (hy : ∀ j∈B, ∀ p∈Z j, p*j.1∈Ioc A (A+H) ∧ p*j.1<N ∧ j.2∣N-p*j.1) :
    (∑ j∈B, ((Z j).card:ℝ)) ≤ H*R^2 := by
  let W := Ioc A (A+H)
  let U := fun n : ℕ => n.divisors ×ˢ (N-n).divisors
  have h₁ (j : ℕ×ℕ) (hj : j∈B) :
      ((Z j).card:ℝ) ≤ ∑ n∈W, if j∈U n then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun p => p*j.1)
    · intro p hp
      obtain ⟨hm,hn,hd⟩ := hy j hj p hp
      have hp0 := (mem_Ioc.mp hm).1
      exact mem_filter.mpr ⟨hm,mem_product.mpr ⟨Nat.mem_divisors.mpr
        ⟨dvd_mul_left j.1 p,(lt_of_le_of_lt (Nat.zero_le _) hp0).ne'⟩,
        Nat.mem_divisors.mpr ⟨hd,(Nat.sub_pos_of_lt hn).ne'⟩⟩⟩
    · intro p hp t _ he
      have hp0 := (mem_Ioc.mp (hy j hj p hp).1).1
      have hi : 0 < j.1 := Nat.pos_of_ne_zero (by intro hz;rw [hz,mul_zero] at hp0;omega)
      exact Nat.eq_of_mul_eq_mul_right hi he
  have h₂ (n : ℕ) (_ : n∈W) : (∑ j∈B, if j∈U n then (1:ℝ) else 0) ≤ R^2 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hs : B.filter (fun j => j∈U n) ⊆ U n := fun _ hj => (mem_filter.mp hj).2
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    unfold U
    rw [card_product,Nat.cast_mul]
    by_cases hn : n ≤ N
    · rw [sq]
      exact mul_le_mul (hτ n hn) (hτ (N-n) (Nat.sub_le _ _)) (Nat.cast_nonneg _)
        ((Nat.cast_nonneg _).trans (hτ _ hn))
    · rw [Nat.sub_eq_zero_of_le (by omega : N≤n),Nat.divisors_zero,card_empty,Nat.cast_zero,mul_zero]
      exact sq_nonneg _
  apply (sum_le_sum h₁).trans
  rw [sum_comm]
  apply (sum_le_sum h₂).trans_eq
  rw [sum_const,nsmul_eq_mul]
  have hw : W.card = H := by unfold W;rw [Nat.card_Ioc];omega
  rw [hw]

#print axioms incidences
end ChenAqUnit
