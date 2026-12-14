/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterGreedy

/-! Actual prime support covered by two groups of large primes.
The property passes to every divisor. -/
namespace ChenAster.Blocks
open Finset ChenAster.Greedy ChenAster.Peel
open scoped Classical
set_option maxHeartbeats 1600000
variable {I : Finset ℕ} {w : ℕ → ℝ} {k p r m z t u : ℝ}

def split (I : Finset ℕ) (w : ℕ → ℝ) (k p r : ℝ) : Prop :=
  ∃ A ⊆ I, ∃ B ⊆ I \ A, (∑ i ∈ A, w i)  ≤  p ∧ (∑ i ∈ B, w i)  ≤  r ∧
    ∀ i ∈ I \ (A ∪ B), w i  ≤  k

theorem restrict {J : Finset ℕ} (h : split I w k p r) (hj : J ⊆ I)
    (hn : ∀ i ∈ I, 0  ≤  w i) : split J w k p r := by
  obtain ⟨A,ha,B,hb,hp,hr,hs⟩ := h
  refine ⟨J ∩ A,inter_subset_left,J ∩ B,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hiJ,hiB⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨hiJ,fun hx => (mem_sdiff.mp (hb hiB)).2 (mem_inter.mp hx).2⟩
  · exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun i hi _ => hn i (ha hi))).trans hp
  · exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun i hi _ => hn i (mem_sdiff.mp (hb hi)).1)).trans hr
  intro i hi
  obtain ⟨hiJ,hnot⟩ := mem_sdiff.mp hi
  refine hs i (mem_sdiff.mpr ⟨hj hiJ, fun hv => hnot ?_⟩)
  rcases mem_union.mp hv with h|h
  · exact mem_union_left _ (mem_inter.mpr ⟨hiJ,h⟩)
  exact mem_union_right _ (mem_inter.mpr ⟨hiJ,h⟩)

theorem monotone {q d N : ℕ} (h : split q.primeFactors (wt N) k p r) (hd : d∣q)
    (hq : q ≠ 0) : split d.primeFactors (wt N) k p r := by
  refine restrict h (Nat.primeFactors_mono hd hq) ?_
  intro i hi
  have h1 : (1:ℝ)  ≤  i := by exact_mod_cast (Nat.prime_of_mem_primeFactors hi).one_le
  have h2 : (1:ℝ)  ≤  N ∨ N=0 := by
    rcases Nat.eq_zero_or_pos N with he|he
    · exact Or.inr he
    exact Or.inl (by exact_mod_cast he)
  unfold wt
  rcases h2 with he|he
  · exact div_nonneg (Real.log_nonneg h1) (Real.log_nonneg he)
  simp [he]

/-- Reserve Y as the complement of the common factor. Every member
has weight at most r and its small elements have mass at least Y-r. -/
def pool (I : Finset ℕ) (w : ℕ → ℝ) (k r : ℝ) (Y : Finset ℕ) : Prop :=
  Y ⊆ I ∧ (∀ i ∈ Y, w i  ≤  r) ∧
  ∃ S ⊆ Y, (∀ i ∈ S, w i  ≤  k) ∧ (∑ i ∈ Y,w i)-r  ≤  ∑ i ∈ S,w i

theorem selectPool (hs : split I w k p r) (hn : ∀ i ∈ I, 0  ≤  w i)
    (hk : 0 ≤ k) (hkr : k ≤ r) (hm : p ≤ m) (ht : m  ≤  ∑ i ∈ I,w i) :
    ∃ Y, pool I w k r Y ∧
      ((m-k  ≤  ∑ i ∈ I \ Y,w i ∧ (∑ i ∈ I \ Y,w i)  ≤  m) ∨
       ((∑ i ∈ I \ Y,w i)  ≤  m ∧ (∑ i ∈ Y,w i)  ≤  r)) := by
  obtain ⟨A,ha,B,hb,hp,hr,hsmall⟩ := hs
  have hBI : B ⊆ I := hb.trans sdiff_subset
  have hmax : ∀ i ∈ B, w i  ≤  r := fun i hi =>
    (single_le_sum (f:=w) (fun j hj => hn j (hBI hj)) hi).trans hr
  have he := sum_sdiff hBI (f:=w)
  by_cases hearly : (∑ i ∈ I \ B,w i)  ≤  m
  · refine ⟨B,⟨hBI,hmax,∅,empty_subset _,by simp,?_⟩,Or.inr ⟨hearly,hr⟩⟩
    rw [sum_empty]
    linarith
  have hd : Disjoint A B := disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (hb hj)).2 hi
  have hsum := sum_sdiff (union_subset ha hBI) (f:=w)
  rw [sum_union hd] at hsum
  obtain ⟨S,hS,hmin,hupper⟩ := hit (z:=(∑ i ∈ I,w i)-m-(∑ i ∈ B,w i)) hk
    (by linarith) (by linarith only [hm,ht,hp,hsum]) hsmall
  have hSI := hS.trans sdiff_subset
  have hY := union_subset hBI hSI
  have hd' : Disjoint B S := disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp (hS hj)).2 (mem_union_right _ hi)
  have htot := sum_sdiff hY (f:=w)
  rw [sum_union hd'] at htot
  refine ⟨B ∪ S,⟨hY,?_,S,subset_union_right,fun i hi => hsmall i (hS hi),?_⟩,
    Or.inl ⟨by linarith,by linarith⟩⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact hmax i hi
    exact (hsmall i (hS hi)).trans hkr
  rw [sum_union hd']
  linarith

theorem chooseHigh (hs : split I w k p r) (hk : 0 ≤ k) (hm : p+r  ≤  m)
    (ht : m  ≤  ∑ i ∈ I,w i) :
    ∃ Y ⊆ I, m-k  ≤  ∑ i ∈ I \ Y,w i ∧ (∑ i ∈ I \ Y,w i)  ≤  m := by
  obtain ⟨A,ha,B,hb,hp,hr,hsmall⟩ := hs
  have hBI : B ⊆ I := hb.trans sdiff_subset
  have hd : Disjoint A B := disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (hb hj)).2 hi
  have hsum := sum_sdiff (union_subset ha hBI) (f:=w)
  rw [sum_union hd] at hsum
  obtain ⟨S,hS,hmin,hupper⟩ := hit (z:=(∑ i ∈ I,w i)-m) hk
    (by linarith) (by linarith only [hm,hp,hr,hsum]) hsmall
  have hSI := hS.trans sdiff_subset
  have htot := sum_sdiff hSI (f:=w)
  exact ⟨S,hSI,by linarith,by linarith⟩

theorem parts {Y : Finset ℕ} (h : pool I w k r Y) (hk : 0 ≤ k)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (htr : t+r  ≤  ∑ i ∈ Y,w i) (hur : u+r  ≤  ∑ i ∈ Y,w i) :
    ∃ T ⊆ Y, ∃ U ⊆ Y,
      t  ≤  ∑ i ∈ T,w i ∧ (∑ i ∈ T,w i)  ≤  t+k ∧
      u  ≤  ∑ i ∈ U,w i ∧ (∑ i ∈ U,w i)  ≤  u+k := by
  obtain ⟨_,_,S,hS,hw,hm⟩ := h
  obtain ⟨T,hT,ht₁,ht₂⟩ := hit hk ht (by linarith : t  ≤  ∑ i ∈ S,w i) hw
  obtain ⟨U,hU,hu₁,hu₂⟩ := hit hk hu (by linarith : u  ≤  ∑ i ∈ S,w i) hw
  exact ⟨T,hT.trans hS,U,hU.trans hS,ht₁,ht₂,hu₁,hu₂⟩

#print axioms monotone
#print axioms selectPool
#print axioms chooseHigh
#print axioms parts
end ChenAster.Blocks
