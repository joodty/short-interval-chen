/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterPeel

/-! Strip one prescribed collection of large factors. All further
choices are made among the remaining actual primes. -/
namespace ChenAster.Greedy
open Finset ChenAster.Peel
open scoped Classical
set_option maxHeartbeats 1200000
variable {I : Finset ℕ} {w : ℕ → ℝ} {k z x t : ℝ} {N q : ℕ}

theorem hit (hk : 0 ≤ k) (hz : 0 ≤ z) (ht : z ≤ ∑ i ∈ I, w i)
    (hl : ∀ i ∈ I, w i ≤ k) :
    ∃ S ⊆ I, z ≤ ∑ i ∈ S, w i ∧ (∑ i ∈ S, w i) ≤ z+k := by
  by_cases hzero : z=0
  · exact ⟨∅,empty_subset _,by simp [hzero],by simpa [hzero] using hk⟩
  let F := I.powerset.filter (fun S => z ≤ ∑ i ∈ S, w i)
  have hI : I∈F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image F card ⟨_,hI⟩
  obtain ⟨hsub,hsum⟩ := mem_filter.mp hs
  have his := mem_powerset.mp hsub
  refine ⟨S,his,hsum,?_⟩
  have hn : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hsum
    exact hzero (le_antisymm hsum hz)
  obtain ⟨j,hj⟩ := hn
  have hv : (∑ i ∈ S.erase j,w i)<z := by
    by_contra! he
    have hm := hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset j S).trans his),he⟩)
    exact (not_lt.mpr hm) (card_erase_lt_of_mem hj)
  linarith only [sum_erase_add _ w hj, hv, hl j (his hj)]

noncomputable def heavy (I : Finset ℕ) (w : ℕ → ℝ) (k : ℝ) :=
  ∑ i ∈ I.filter (fun i => k < w i), w i

theorem pick_two (hk : 0 ≤ k) (hx : heavy I w k ≤ x) (ht : 0 ≤ t)
    (htot : x+k+t ≤ ∑ i ∈ I, w i) :
    ∃ X ⊆ I, ∃ T ⊆ I \ X,
       x ≤ ∑ i ∈ X, w i ∧ (∑ i ∈ X,w i) ≤ x+k ∧
       t ≤ ∑ i ∈ T, w i ∧ (∑ i ∈ T,w i) ≤ t+k := by
  let A := I.filter (fun i => k < w i)
  have ha : A ⊆ I := filter_subset _ _
  change (∑ i ∈ A,w i) ≤ x at hx
  have hl : ∀ i ∈ I \ A, w i ≤ k := by
    intro i hi
    obtain ⟨hiI, hiA⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun h => hiA (mem_filter.mpr ⟨hiI,h⟩)
  have hsv : x-(∑ i ∈ A,w i) ≤ ∑ i ∈ I \ A,w i := by
    linarith only [htot,hk,ht,sum_sdiff ha (f:=w)]
  obtain ⟨B,hb,hb₁,hb₂⟩ := hit hk (sub_nonneg.mpr hx) hsv hl
  have hd : Disjoint A B := disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (hb hj)).2 hi
  have hX : A ∪ B ⊆ I := union_subset ha (hb.trans sdiff_subset)
  have hw : (∑ i ∈ A ∪ B,w i) = (∑ i ∈ A,w i)+(∑ i ∈ B,w i) := sum_union hd
  have hr : t ≤ ∑ i ∈ I \ (A ∪ B),w i := by
    linarith only [htot,hw,hb₂,sum_sdiff hX (f:=w)]
  obtain ⟨T,hT,h₁,h₂⟩ := hit hk ht hr (fun i hi => hl i (mem_sdiff.mpr
    ⟨(mem_sdiff.mp hi).1,fun h => (mem_sdiff.mp hi).2 (mem_union_left B h)⟩))
  exact ⟨_,hX,T,hT,by linarith only [hw,hb₁],by linarith only [hw,hb₂],h₁,h₂⟩

theorem divisors (hq : Squarefree q) (hk : 0 ≤ k)
    (hx : heavy q.primeFactors (wt N) k ≤ x) (ht : 0 ≤ t)
    (htot : x+k+t ≤ wt N q) :
    ∃ X T : ℕ, X*T ∣ q ∧ x ≤ wt N X ∧ wt N X ≤ x+k ∧ t ≤ wt N T ∧ wt N T ≤ t+k := by
  have he := weigh (d:=q) (s:=q.primeFactors) (Subset.refl _) N
  rw [Nat.prod_primeFactors_of_squarefree hq] at he
  obtain ⟨X,hX,T,hT,h₁,h₂,h₃,h₄⟩ := pick_two hk hx ht (htot.trans he.le)
  have hd : Disjoint X T := disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (hT hj)).2 hi
  have hs := hT.trans (sdiff_subset : q.primeFactors \ X ⊆ q.primeFactors)
  refine ⟨∏ i ∈ X,i,∏ i ∈ T,i,?_,?_,?_,?_,?_⟩
  · rw [← prod_union hd]
    exact (prod_dvd_prod_of_subset (X ∪ T) q.primeFactors id (union_subset hX hs)).trans
      (dvd_of_eq (Nat.prod_primeFactors_of_squarefree hq))
  all_goals simp only [weigh hX N,weigh hs N]; assumption

#print axioms divisors
end ChenAster.Greedy
