/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenPulseSupply

/-! The overlap in the two released sets is intentional. Both sets
must be contained in the same enlarged set Y'. -/
namespace ChenPulse.Supply
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def wt (w : ℕ → ℝ) (A : Finset ℕ) := ∑ i ∈ A, w i
variable {Y T V I : Finset ℕ} {w : ℕ → ℝ} {b D d L E : ℝ}

def other (Y T V : Finset ℕ) := (T ∩ V) ∪ (V \ Y)

lemma release (w : ℕ → ℝ) (V : Finset ℕ) (h : T ⊆ Y) :
    T ∪ V ⊆ Y ∪ V ∧ other Y T V ⊆ V ∧
    wt w (Y ∪ V) = wt w Y + wt w (V \ Y) ∧
    wt w (T ∪ V) + wt w (other Y T V) =
      wt w T + wt w V + wt w (V \ Y) := by
  have hd : Disjoint (T ∩ V) (V \ Y) := by
    apply disjoint_left.mpr
    exact fun _ hi hj => (mem_sdiff.mp hj).2 (h (mem_inter.mp hi).1)
  refine ⟨union_subset_union h (Subset.refl _),
    union_subset inter_subset_right sdiff_subset,?_,?_⟩
  · have he : Y ∪ V = Y ∪ (V \ Y) := by
      ext i
      simp only [mem_union,mem_sdiff]
      tauto
    have hd' : Disjoint Y (V \ Y) := by
      exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
    unfold wt
    rw [he,sum_union hd']
  · unfold wt other
    rw [sum_union hd]
    rw [←add_assoc, sum_union_inter]

theorem move (hT : T ⊆ Y) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hd : d ≤ D) (hdense : dense w I (D-d))
    (hneed : wt w T < d+wt w Y-b+10)
    (hsupply : d+wt w Y-b+10-wt w T ≤ wt w I)
    (hhalf : wt w Y/2 ≤ wt w T)
    (hy : wt w Y ≤ L) (he : D+L-b ≤ E) :
    let B := max 0 (E+10-L/2)
    ∃ V ⊆ I, ∃ Z₁ ⊆ Y ∪ V, ∃ Z₂ ⊆ Y ∪ V,
      wt w (Y ∪ V) ≤ L+B ∧
      wt w Z₂ ≤ B ∧
      d+wt w (Y ∪ V)-b+10 ≤ wt w Z₁+wt w Z₂ ∧
      wt w Z₁+wt w Z₂ ≤ E+10+B ∧
      d+wt w (Y ∪ V)-b ≤ E+B := by
  intro B
  obtain ⟨V,hv,hl,hu⟩ := fill (sub_nonneg.mpr hd) hdense
    (sub_nonneg.mpr hneed.le) hsupply
  change _ ≤ wt w V at hl
  change wt w V ≤ _ at hu
  obtain ⟨ha,hb,hY,hZ⟩ := release w V hT
  have hV : wt w V ≤ B := by
    apply le_trans _ (le_max_right _ _)
    linarith
  have smaller (A : Finset ℕ) (h : A ⊆ V) : wt w A ≤ wt w V :=
    sum_le_sum_of_subset_of_nonneg h fun i hi _ => hw i (hv hi)
  have hx := (smaller (V \ Y) sdiff_subset).trans hV
  refine ⟨V,hv,T ∪ V,ha,other Y T V,hb.trans subset_union_right,
    ?_,(smaller _ hb).trans hV,?_,?_,?_⟩ <;> linarith

#print axioms release
#print axioms move
end
end ChenPulse.Supply
