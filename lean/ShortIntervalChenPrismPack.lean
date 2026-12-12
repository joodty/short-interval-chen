/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! A greedy packing of forward windows. Each chosen left endpoint
removes at most 2000 W + 1 candidates, including itself. -/
namespace ChenPrism
open Finset
open scoped Classical
set_option maxHeartbeats 850000

theorem pack (V : Finset ℕ) (W : ℕ) :
    ∃ U : Finset ℕ,U⊆V ∧ V.card≤(2000*W+1)*U.card ∧
      (∀ h∈U,∀ k∈U,h<k → h+2000*W<k) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases hv : V.Nonempty
    · let h := V.min' hv
      let I := Icc h (h+2000*W)
      let R := V \ I
      have hh : h∈V := min'_mem V hv
      have hi : h∈I := mem_Icc.mpr ⟨le_rfl,Nat.le_add_right _ _⟩
      have hr : R ⊂ V := by
        refine ⟨sdiff_subset,?_⟩
        exact fun hsub=>(mem_sdiff.mp (hsub hh)).2 hi
      obtain ⟨U,hu,hcard,hsep⟩ := ih R hr
      have hfar (k : ℕ) (hk : k∈U) : h+2000*W<k := by
        obtain ⟨hk',hn⟩ := mem_sdiff.mp (hu hk)
        exact lt_of_not_ge fun he=>hn (mem_Icc.mpr ⟨min'_le V k hk',he⟩)
      have hnu : h∉U := fun hm=>(mem_sdiff.mp (hu hm)).2 hi
      refine ⟨insert h U,insert_subset hh (hu.trans hr.1),?_,?_⟩
      · have hc : V.card≤I.card+R.card := by
          refine (card_le_card ?_).trans (card_union_le I R)
          intro k hk
          by_cases him : k∈I
          · exact mem_union_left _ him
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hk,him⟩)
        have hl : I.card=2000*W+1 := by unfold I;rw [Nat.card_Icc];omega
        rw [card_insert_of_notMem hnu,Nat.mul_succ]
        omega
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl|ha
        · rcases mem_insert.mp hb with h₀|hb
          · exact False.elim (hab.ne h₀.symm)
          · exact hfar b hb
        · rcases mem_insert.mp hb with h₀|hb
          · have := hfar a ha
            omega
          · exact hsep a ha b hb hab
    · rw [not_nonempty_iff_eq_empty.mp hv]
      exact ⟨∅,by simp⟩

theorem pack_disjoint {U : Finset ℕ} {W : ℕ}
    (hsep : ∀ h∈U,∀ k∈U,h<k → h+2000*W<k)
    (z : ℕ→ℕ) (hz : ∀ h∈U,h≤z h ∧ z h≤h+1999*W) :
    (U : Set ℕ).PairwiseDisjoint (fun h=>Icc (z h) (z h+W)) := by
  intro h hh k hk hne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Icc.mp hy
  obtain ⟨hh₁,hh₂⟩ := hz h hh
  obtain ⟨hk₁,hk₂⟩ := hz k hk
  rcases lt_or_gt_of_ne hne with he|he
  · have := hsep h hh k hk he
    omega
  · have := hsep k hk h hh he
    omega

theorem pack_card {U : Finset ℕ} {W : ℕ}
    (hsep : ∀ h∈U,∀ k∈U,h<k → h+2000*W<k)
    (z : ℕ→ℕ) (hz : ∀ h∈U,h≤z h ∧ z h≤h+1999*W) :
    (U.biUnion (fun h=>Icc (z h) (z h+W))).card = (W+1)*U.card := by
  rw [card_biUnion (pack_disjoint hsep z hz)]
  have hf (h : ℕ) : (Icc (z h) (z h+W)).card=W+1 := by rw [Nat.card_Icc];omega
  simp only [hf,sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_comm _ _

#print axioms pack
#print axioms pack_disjoint
#print axioms pack_card
end ChenPrism
