/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! A function-free packing lemma for a set of prescribed differences. -/
namespace ChenPulse.Packing
open Finset
open scoped Classical
set_option maxHeartbeats 1100000

def free (E P : Finset ℕ) : Prop :=
  ∀ x∈P,∀ y∈P,x≠y → Nat.dist x y ∉ E

def zone (E : Finset ℕ) (x : ℕ) := insert x ((E.image (x+·)) ∪ E.image (x-·))

lemma bound (E : Finset ℕ) (x : ℕ) : (zone E x).card ≤ 2*E.card+1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add card_image_le card_image_le

lemma reach {E : Finset ℕ} {x y : ℕ} (h : Nat.dist x y ∈ E) : y ∈ zone E x := by
  apply mem_insert_of_mem
  rcases le_total x y with h'|h'
  · exact mem_union_left _ (mem_image.mpr ⟨_,h,by unfold Nat.dist;omega⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,h,by unfold Nat.dist;omega⟩)

lemma pack (I E : Finset ℕ) :
    ∃ P⊆I,free E P ∧ I.card ≤ P.card*(2*E.card+1) := by
  let S := I.powerset.filter (free E)
  have h0 : ∅∈S := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [free]⟩
  obtain ⟨P,hP,hm⟩ := exists_max_image S card ⟨_,h0⟩
  obtain ⟨hp,hf⟩ := mem_filter.mp hP
  have hi := mem_powerset.mp hp
  have hc : I ⊆ P.biUnion (zone E) := by
    intro z hz
    by_contra he
    have hn (x : ℕ) (hx : x∈P) : z∉zone E x :=
      fun ht => he (mem_biUnion.mpr ⟨x,hx,ht⟩)
    have hz' : z∉P := fun hh => hn z hh (mem_insert_self _ _)
    have ht : insert z P ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz hi),?_⟩
      intro x hx y hy hxy
      rcases mem_insert.mp hx with ex|hmX <;> rcases mem_insert.mp hy with ey|hmY
      · exact (hxy (ex.trans ey.symm)).elim
      · rw [ex,Nat.dist_comm]
        exact fun h => hn y hmY (reach h)
      · rw [ey]
        exact fun h => hn x hmX (reach h)
      · exact hf x hmX y hmY hxy
    have hm' := hm _ ht
    rw [card_insert_of_notMem hz'] at hm'
    omega
  refine ⟨P,hi,hf,((card_le_card hc).trans card_biUnion_le).trans ?_⟩
  apply (sum_le_sum (fun x (_ : x∈P) => bound E x)).trans
  rw [sum_const,smul_eq_mul]

#print axioms pack
end ChenPulse.Packing
