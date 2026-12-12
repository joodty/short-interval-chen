/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! A positive estimate for a rectangular family subject to simultaneous
divisibility in two coordinates. -/
namespace ChenNovaWave
open Finset
open scoped Classical
set_option maxHeartbeats 650000

def grid (S : Finset ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => S)

noncomputable def sliceMass (S : Finset ℕ) (g : ℕ→ℝ) (d : ℕ) :=
  ∑ q∈S.filter (fun q => d∣q),|g q|

noncomputable def pairCost (S : Finset ℕ) (g : Fin 4→ℕ→ℝ) (i j : Fin 4) (d : ℕ) : ℝ :=
  ∑ q∈grid S, if d∣q i ∧ d∣q j then ∏ k,|g k (q k)| else 0

lemma slice_le {S : Finset ℕ} {g : ℕ→ℝ} {X : ℝ} (h : (∑ q∈S, |g q|)≤X) (d : ℕ) :
    sliceMass S g d ≤ X :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans h

theorem pair_le (S : Finset ℕ) (g : Fin 4→ℕ→ℝ) (i j : Fin 4) (d : ℕ)
    (hij : i≠j) (X : ℝ) (hx : 0≤X) (hm : ∀ k, (∑ q∈S,|g k q|)≤X) :
    pairCost S g i j d ≤ sliceMass S (g i) d * sliceMass S (g j) d * X^2 := by
  let f := fun k : Fin 4 => fun q : ℕ =>
    if k=i ∨ k=j then (if d∣q then |g k q| else 0) else |g k q|
  have hf (k q) : 0≤f k q := by unfold f;split_ifs <;> positivity
  let u := fun k => ∑ q∈S,f k q
  have hu (k) : 0≤u k := sum_nonneg fun q _ => hf k q
  have hm' (k) : u k ≤ X := by
    apply le_trans _ (hm k)
    apply sum_le_sum
    intro q _
    unfold f
    split_ifs <;> simp
  have he (k) (hk : k=i ∨ k=j) : u k = sliceMass S (g k) d := by
    simp [u,sliceMass,f,hk,sum_filter]
  calc
    _ ≤ ∑ q∈grid S,∏ k,f k (q k) := by
      apply sum_le_sum
      intro q _
      split
      · rename_i h
        apply le_of_eq
        apply prod_congr rfl
        intro k _
        dsimp only [f]
        split
        · rename_i h'
          rcases h' with rfl|rfl
          · exact (if_pos h.1).symm
          · exact (if_pos h.2).symm
        · rfl
      · exact prod_nonneg fun k _ => hf k _
    _ = ∏ k,u k := Finset.sum_prod_piFinset S f
    _ = u i * u j * ∏ k∈(univ.erase i).erase j,u k := by
      rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase (univ.erase i) u
        (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩),mul_assoc]
    _ ≤ _ := by
      have h : (∏ k∈(univ.erase i).erase j,u k) ≤ ∏ _k∈(univ.erase i).erase j,X :=
        prod_le_prod₀ (fun k _ => hu k) (fun k _ => hm' k)
      have hcard : ((univ.erase i).erase j).card=2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩),card_erase_of_mem (mem_univ i)]
        simp
      rw [prod_const,hcard] at h
      rw [←he i (Or.inl rfl),←he j (Or.inr rfl)]
      exact mul_le_mul_of_nonneg_left h (mul_nonneg (hu i) (hu j))

lemma all_slices {D : ℕ} {S : Finset ℕ} {X : ℝ}
    (ht : ∀ q∈S, 0<q ∧ (q.divisors.card:ℝ)≤X) (g : ℕ→ℝ) :
    ∑ d∈Icc 1 D,sliceMass S g d ≤ X*∑ q∈S,|g q| := by
  simp only [sliceMass,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro q hq
  have h : (Icc 1 D).filter (fun d => d∣q)⊆q.divisors :=
    fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,(ht q hq).1.ne'⟩
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card h)).trans (ht q hq).2) (abs_nonneg _)

#print axioms pair_le
end ChenNovaWave
