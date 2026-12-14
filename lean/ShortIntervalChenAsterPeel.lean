/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterWindow

/-! Find an actual factor in the admissible interval, using the upper
Rosser bound on the largest prime below the distinguished marker. -/
namespace ChenAster.Peel
open Finset Real ChenAster.Window
open scoped Classical
set_option maxHeartbeats 1000000
variable {N d p : ℕ} {lo hi : ℝ}

theorem subset_window (I : Finset ℕ) (w : ℕ → ℝ)
    (hl : 0<lo) (hh : 2*lo≤hi) (ht : lo≤∑ i∈I,w i) (hu : ∀ i∈I, w i≤hi) :
    ∃ s⊆I, lo≤∑ i∈s,w i ∧ (∑ i∈s,w i)≤hi := by
  by_cases h : ∃ i∈I,lo≤w i
  · obtain ⟨i,hi,hv⟩ := h
    exact ⟨{i},singleton_subset_iff.mpr hi,by simpa using hv,by simpa using hu i hi⟩
  let F := I.powerset.filter (fun s => lo≤∑ i∈s,w i)
  have hI : I∈F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image F card ⟨_,hI⟩
  obtain ⟨hsub,hsum⟩ := mem_filter.mp hs
  have his := mem_powerset.mp hsub
  have hn : s.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hsum
    linarith
  obtain ⟨j,hj⟩ := hn
  have hj' : w j<lo := lt_of_not_ge fun le => h ⟨j,his hj,le⟩
  refine ⟨s,his,hsum,?_⟩
  have hv : (∑ i∈s.erase j,w i)<lo := by
    by_contra! he
    have hm := hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset j s).trans his),he⟩)
    exact (not_lt.mpr hm) (card_erase_lt_of_mem hj)
  linarith [sum_erase_add _ w hj]

noncomputable def wt (N m : ℕ) := Real.log m / Real.log N

lemma weigh {s : Finset ℕ} (hs : s⊆d.primeFactors) (N : ℕ) :
    wt N (∏ p∈s,p) = ∑ p∈s, wt N p := by
  unfold wt
  rw [Nat.cast_prod,Real.log_prod,Finset.sum_div]
  exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hp)).ne_zero

theorem peel (hd : Squarefree d) (hp : p∈d.primeFactors)
    (hl : 0<lo) (hh : 2*lo≤hi)
    (hn : lo≤wt N d - wt N p)
    (ha : (wt N d - wt N p≤2*hi) ∨
      ∀ r∈d.primeFactors, r≠p → wt N r≤hi)
    (hr : ∀ r∈d.primeFactors, r≠p → hi<wt N r → lo≤wt N d-wt N p-wt N r) :
    ∃ y : ℕ, y∣d ∧ lo≤wt N y ∧ wt N y≤hi := by
  let I := d.primeFactors.erase p
  have hI : I⊆d.primeFactors := erase_subset _ _
  have hw : (∑ r∈I, wt N r) = wt N d-wt N p := by
    have hs := weigh (d:=d) (s:=d.primeFactors) (Subset.refl _) N
    rw [Nat.prod_primeFactors_of_squarefree hd] at hs
    exact eq_sub_of_add_eq ((sum_erase_add _ (wt N) hp).trans hs.symm)
  obtain ⟨s,hsub,hs,hu⟩ : ∃ s⊆I, lo≤∑ r∈s,wt N r ∧ (∑ r∈s,wt N r)≤hi := by
    by_cases h : ∀ r∈I,wt N r≤hi
    · exact subset_window I (wt N) hl hh (hw.symm ▸ hn) h
    push Not at h
    obtain ⟨r,hmem,hr'⟩ := h
    have he := (mem_erase.mp hmem).1
    have ha' := ha.resolve_right fun hc => (not_le.mpr hr') (hc r (hI hmem) he)
    have hs := hr r (hI hmem) he hr'
    have hm := sum_erase_add I (wt N) hmem
    exact ⟨I.erase r,erase_subset _ _,by linarith,by linarith⟩
  have hsd := hsub.trans hI
  refine ⟨∏ r∈s,r,?_,by rw [weigh hsd];exact hs,by rw [weigh hsd];exact hu⟩
  exact (prod_dvd_prod_of_subset s d.primeFactors id hsd).trans
    (dvd_of_eq (Nat.prod_primeFactors_of_squarefree hd))

#print axioms subset_window
#print axioms peel
end ChenAster.Peel
