/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterPeel

/-! A supply of genuine factors in a logarithmic interval, and a
large half of a two-part decomposition. The gap hypothesis is exactly
the condition used after removing a fixed prefix of a Rosser modulus. -/
namespace ChenPulse.Supply
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Finset ℕ} {w : ℕ → ℝ} {z g m : ℝ}

def dense (w : ℕ → ℝ) (I : Finset ℕ) (g : ℝ) : Prop :=
  ∀ i ∈ I, w i ≤ g + ∑ j ∈ I.filter (fun j => w j < w i), w j

theorem fill (hg : 0 ≤ g) (hd : dense w I g)
    (hz : 0 ≤ z) (ht : z ≤ ∑ i ∈ I, w i) :
    ∃ A ⊆ I, z ≤ ∑ i ∈ A,w i ∧ (∑ i ∈ A,w i) ≤ z+g := by
  induction I using Finset.strongInductionOn generalizing z with
  | _ I ih =>
    by_cases he : I.Nonempty
    · obtain ⟨p,hp,hmax⟩ := exists_max_image I w he
      let S := I.erase p
      have hsi : S ⊆ I := erase_subset _ _
      have hs : S ⊂ I := erase_ssubset hp
      have hsum : (∑ i ∈ S, w i) + w p = ∑ i ∈ I, w i :=
        sum_erase_add _ w hp
      have shrink (i) (hi : i ∈ I) :
          S.filter (fun j => w j < w i) = I.filter (fun j => w j < w i) := by
        ext j
        simp only [S,mem_filter,mem_erase]
        constructor
        · exact fun h => ⟨h.1.2,h.2⟩
        · rintro ⟨hj,lt⟩
          exact ⟨⟨fun e => (not_lt.mpr (hmax i hi)) (e ▸ lt),hj⟩,lt⟩
      have hd' : dense w S g := by
        intro i hi
        rw [shrink _ (hsi hi)]
        exact hd i (hsi hi)
      by_cases hl : z ≤ ∑ i ∈ S,w i
      · obtain ⟨A,ha,hl,hu⟩ := ih S hs hd' hz hl
        exact ⟨A,ha.trans hsi,hl,hu⟩
      by_cases hb : w p ≤ z
      · obtain ⟨A,ha,hl',hu⟩ := ih S hs hd' (sub_nonneg.mpr hb)
          (show z-w p ≤ ∑ i ∈ S,w i by linarith only [hsum,ht])
        have hn : p ∉ A := fun h => (mem_erase.mp (ha h)).1 rfl
        refine ⟨insert p A,insert_subset hp (ha.trans hsi),?_⟩
        rw [sum_insert hn]
        constructor <;> linarith
      have hm := hd p hp
      rw [←shrink p hp] at hm
      have hu : (∑ i ∈ S.filter (fun j => w j < w p),w i) ≤ ∑ i ∈ S,w i := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
        intro i hi h
        have ht' : w p ≤ w i := le_of_not_gt fun hl' => h (mem_filter.mpr ⟨hi,hl'⟩)
        linarith
      refine ⟨{p},singleton_subset_iff.mpr hp,?_⟩
      rw [sum_singleton]
      constructor <;> linarith
    · have hem := not_nonempty_iff_eq_empty.mp he
      rw [hem,sum_empty] at ht
      exact ⟨∅,empty_subset _,by rw [sum_empty];constructor <;> linarith⟩

theorem larger (hp : 0 < ∑ i ∈ I,w i) (hm : ∀ i ∈ I,w i ≤ m) :
    ∃ A ⊆ I, (∑ i ∈ I,w i)/2 ≤ ∑ i ∈ A,w i ∧
        (∑ i ∈ A,w i) ≤ max m (2*(∑ i ∈ I,w i)/3) := by
  let y := ∑ i ∈ I,w i
  let M := max m (2*y/3)
  have h₀ : 0 < y := hp
  have h₁ : 2*y/3 ≤ M := le_max_right _ _
  obtain ⟨A,ha,hl,hu⟩ := ChenAster.Peel.subset_window I w
    (show 0 < y/3 by linarith) (show 2*(y/3) ≤ M by linarith)
    (show y/3 ≤ ∑ i ∈ I,w i from show y/3 ≤ y by linarith)
    (fun i hi => (hm i hi).trans (le_max_left _ _))
  by_cases h : y/2 ≤ ∑ i ∈ A,w i
  · exact ⟨A,ha,h,hu⟩
  have hs : (∑ i ∈ I \ A,w i) + (∑ i ∈ A,w i) = y := sum_sdiff ha
  refine ⟨I \ A,sdiff_subset,?_⟩
  change y/2 ≤ _ ∧ _ ≤ M
  constructor <;> linarith

#print axioms fill
#print axioms larger
end
end ChenPulse.Supply
