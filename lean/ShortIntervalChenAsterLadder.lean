/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterPeel

/-! The prefix bound from Rosser weights is exactly a condition
on gaps between adjacent products of prime subsets. -/
namespace ChenAster.Ladder
open Finset ChenAster.Peel
open scoped Classical
set_option maxHeartbeats 1200000
variable {I : Finset ℕ} {w : ℕ → ℝ} {b d z : ℝ}

def close (I : Finset ℕ) (w : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ r ∈ I, w r ≤ b + ∑ q ∈ I with q < r, w q

theorem reach (hb : 0 ≤ b) (hw : ∀ i ∈ I, 0 ≤ w i) (hc : close I w b)
    (hz : 0 ≤ z) (ht : z ≤ ∑ i ∈ I,w i) :
    ∃ Y ⊆ I, z ≤ ∑ i ∈ Y,w i ∧ (∑ i ∈ Y,w i) ≤ z+b := by
  induction I using Finset.strongInductionOn generalizing z with
  | _ I ih =>
    by_cases hi : I.Nonempty
    · let r := I.max' hi
      have hr : r ∈ I := max'_mem _ _
      have hs : I.erase r ⊂ I := erase_ssubset hr
      have hn : ∀ i ∈ I.erase r, 0 ≤ w i := fun i hx => hw _ (hs.1 hx)
      have hc' : close (I.erase r) w b := by
        intro i hx
        have he : (I.erase r).filter (fun j => j < i) = I.filter (fun j => j < i) := by
          ext j
          have hm : i ≤ r := le_max' I i (hs.1 hx)
          simp only [mem_filter,mem_erase]
          constructor
          · exact fun h => ⟨h.1.2,h.2⟩
          exact fun h => ⟨⟨(h.2.trans_le hm).ne,h.1⟩,h.2⟩
        rw [he]
        exact hc i (hs.1 hx)
      by_cases hsmall : z ≤ ∑ i ∈ I.erase r, w i
      · obtain ⟨Y,hY,h₁,h₂⟩ := ih _ hs hn hc' hz hsmall
        exact ⟨Y,hY.trans hs.1,h₁,h₂⟩
      by_cases hlarge : z ≤ w r
      · have hsub : I.filter (fun i => i < r) ⊆ I.erase r := by
          intro i h
          obtain ⟨hi,hl⟩ := mem_filter.mp h
          exact mem_erase.mpr ⟨hl.ne,hi⟩
        have hu := sum_le_sum_of_subset_of_nonneg hsub (f:=w) (fun i hx _ => hn _ hx)
        refine ⟨{r},singleton_subset_iff.mpr hr,by simpa using hlarge,?_⟩
        rw [sum_singleton]
        linarith only [hc r hr,hu,hsmall]
      have hv : z-w r ≤ ∑ i ∈ I.erase r,w i := by
        linarith only [sum_erase_add _ w hr,ht]
      obtain ⟨Y,hY,h₁,h₂⟩ := ih _ hs hn hc' (sub_nonneg.mpr (le_of_not_ge hlarge)) hv
      have hrY : r ∉ Y := fun hm => (mem_erase.mp (hY hm)).1 rfl
      refine ⟨insert r Y,insert_subset hr (hY.trans hs.1),?_,?_⟩ <;>
        rw [sum_insert hrY] <;> linarith only [h₁,h₂]
    rw [not_nonempty_iff_eq_empty.mp hi,sum_empty] at ht
    exact ⟨∅,empty_subset _,by simpa using ht,by rw [sum_empty]; linarith⟩

structure Support (I : Finset ℕ) (w : ℕ → ℝ) (d : ℝ) : Prop where
  lower : 4649/10000 ≤ d
  upper : d ≤ 477/1000
  nn : ∀ i ∈ I, 0 ≤ w i
  cap : ∀ i ∈ I, w i ≤ 9501/100000
  mass : d-30167/100000 ≤ ∑ i ∈ I,w i
  tail : close I w (477/1000-d)

theorem actual_factor {N q : ℕ} (hs : Support q.primeFactors (wt N) d)
    (hz : 0 ≤ z) (hmax : z ≤ d-30167/100000) :
    ∃ Y : ℕ, Y ∣ q ∧ z ≤ wt N Y ∧ wt N Y ≤ z+(477/1000-d) := by
  obtain ⟨S,hS,hl,hu⟩ := reach (sub_nonneg.mpr hs.upper) hs.nn hs.tail hz (hmax.trans hs.mass)
  refine ⟨∏ p ∈ S,p,?_,?_,?_⟩
  · exact (prod_dvd_prod_of_subset S q.primeFactors id hS).trans (Nat.prod_primeFactors_dvd q)
  all_goals rw [weigh hS N]; assumption

#print axioms reach
#print axioms actual_factor
end ChenAster.Ladder
