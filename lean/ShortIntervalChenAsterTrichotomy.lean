/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! A subset-sum alternative for the factors in a Heath–Brown block.
Only the real exponents and their sum enter the argument. -/
namespace ChenAster.Heath
open Finset
noncomputable section
set_option maxHeartbeats 600000

def τ : ℝ := 302/1000

def large (I : Finset ℕ) (w : ℕ → ℝ) (h : ℝ) :=
  I.filter (fun i => h - 2*τ < w i)

def small (I : Finset ℕ) (w : ℕ → ℝ) (h : ℝ) :=
  I.filter (fun i => ¬ h - 2*τ < w i)

def σ (I : Finset ℕ) (w : ℕ → ℝ) (h : ℝ) :=
  ∑ i ∈ small I w h, w i

variable {I : Finset ℕ} {w : ℕ → ℝ} {h : ℝ}

def avoids (I : Finset ℕ) (w : ℕ → ℝ) (h : ℝ) : Prop :=
  ∀ J ⊆ I, ¬ (τ ≤ ∑ i ∈ J, w i) ∨ h - τ < ∑ i ∈ J, w i

/-- A step no larger than the width of the forbidden interval cannot
take a partial sum from below it to above it. -/
lemma add_small (hgap : avoids I w h) (J : Finset ℕ) (hj : J ⊆ I)
    (hs : (∑ i ∈ J, w i) < τ) (T : Finset ℕ) (ht : T ⊆ small I w h)
    (hd : Disjoint J T) :
    (∑ i ∈ J, w i) + (∑ i ∈ T, w i) < τ := by
  induction T using Finset.induction_on with
  | empty => simpa using hs
  | @insert a T ha ih =>
    have hsub : T ⊆ small I w h := fun _ hx => ht (mem_insert_of_mem hx)
    have hdis : Disjoint J T :=
      disjoint_of_subset_right (subset_insert a T) hd
    have hi := ih hsub hdis
    obtain ⟨haI, hav⟩ := mem_filter.mp (ht (mem_insert_self a T))
    have hJT : J ∪ insert a T ⊆ I :=
      union_subset hj (Subset.trans ht (filter_subset _ _))
    have hg := hgap _ hJT
    rw [sum_union hd, sum_insert ha] at hg
    rw [sum_insert ha]
    rcases hg with hg | hg
    · exact lt_of_not_ge hg
    · linarith only [hi,hg,le_of_not_gt hav]

theorem three_large (hh : 81699/100000 ≤ h) (htot : (∑ i ∈ I, w i) = h)
    (hnn : ∀ i ∈ I, 0 ≤ w i) (hcap : ∀ i ∈ I, w i ≤ h - τ)
    (hgap : avoids I w h) :
    (large I w h).card = 3 ∧ 2 * σ I w h < 3*τ - h ∧
      ∀ i ∈ large I w h, w i + σ I w h < τ := by
  have hσ : 0 ≤ σ I w h :=
    sum_nonneg fun i hi => hnn i (mem_filter.mp hi).1
  have hσt : σ I w h < τ := by
    have hs := add_small hgap ∅ (empty_subset _)
      (by simp [τ]) _ (Subset.refl (small I w h)) (by simp)
    simpa [σ] using hs
  have each : ∀ i ∈ large I w h, w i + σ I w h < τ := by
    intro i hi
    obtain ⟨hiI, hil⟩ := mem_filter.mp hi
    have hs : ({i} : Finset ℕ) ⊆ I := singleton_subset_iff.mpr hiI
    have hlt : (∑ a ∈ ({i} : Finset ℕ), w a) < τ := by
      have hx := hgap _ hs
      rw [sum_singleton] at hx ⊢
      exact lt_of_not_ge (hx.resolve_right (not_lt.mpr (hcap i hiI)))
    have hd : Disjoint ({i} : Finset ℕ) (small I w h) := by
      rw [disjoint_singleton_left]
      exact fun hmem => (mem_filter.mp hmem).2 hil
    simpa [σ] using add_small hgap _ hs hlt _ (Subset.refl _) hd
  have he : (∑ i ∈ large I w h, w i) + σ I w h = h := by
    unfold large σ small
    rw [sum_filter_add_sum_filter_not, htot]
  have hlow : 3 ≤ (large I w h).card := by
    by_contra! hbad
    have htwo : ((large I w h).card : ℝ) ≤ 2 := by
      exact_mod_cast (show (large I w h).card ≤ 2 by omega)
    have hsum : (∑ i ∈ large I w h, w i) ≤ ∑ _i ∈ large I w h, (τ - σ I w h) :=
      sum_le_sum fun i hi => (lt_sub_iff_add_lt.mpr (each i hi)).le
    rw [sum_const,nsmul_eq_mul] at hsum
    have hb := hsum.trans (mul_le_mul_of_nonneg_right htwo (sub_nonneg.mpr hσt.le))
    unfold τ at hb
    linarith only [hb,he,hh,hσ]
  have hupp : (large I w h).card ≤ 3 := by
    by_contra! hbad
    have hfour : (4:ℝ) ≤ ((large I w h).card : ℝ) := by
      exact_mod_cast (show 4 ≤ (large I w h).card by omega)
    have hsum : (∑ _i ∈ large I w h, (h - 2*τ)) ≤ ∑ i ∈ large I w h, w i :=
      sum_le_sum fun i hi => le_of_lt (mem_filter.mp hi).2
    rw [sum_const,nsmul_eq_mul] at hsum
    have hpos : 0 ≤ h - 2*τ := by unfold τ; linarith only [hh]
    have hb := (mul_le_mul_of_nonneg_right hfour hpos).trans hsum
    unfold τ at hb
    linarith only [hb,he,hh,hσ]
  have hc := le_antisymm hupp hlow
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (large I w h).card by omega)
  have hsum : (∑ j ∈ large I w h, w j) < ∑ _j ∈ large I w h, (τ - σ I w h) :=
    sum_lt_sum (fun j hj => (lt_sub_iff_add_lt.mpr (each j hj)).le)
      ⟨i,hi,lt_sub_iff_add_lt.mpr (each i hi)⟩
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] at hsum
  exact ⟨hc,by linarith only [hsum,he],each⟩

/-- The three alternatives allow a long factor, a balanced grouping, or
three large factors with all remaining mass controlled. -/
theorem trichotomy (hh : 81699/100000 ≤ h) (htot : (∑ i ∈ I, w i) = h)
    (hnn : ∀ i ∈ I, 0 ≤ w i) :
    (∃ i ∈ I, h - τ < w i) ∨
    (∃ J ⊆ I, (∑ i ∈ J, w i) ∈ Set.Icc τ (h-τ)) ∨
    ((large I w h).card = 3 ∧ 2 * σ I w h < 3*τ - h ∧
      ∀ i ∈ large I w h, w i + σ I w h < τ) := by
  by_cases hlong : ∃ i ∈ I, h - τ < w i
  · exact Or.inl hlong
  right
  by_cases hsplit : ∃ J ⊆ I, (∑ i ∈ J, w i) ∈ Set.Icc τ (h-τ)
  · exact Or.inl hsplit
  right
  refine three_large hh htot hnn (fun i hi => le_of_not_gt fun hx =>
    hlong ⟨i,hi,hx⟩) ?_
  intro J hj
  exact or_iff_not_imp_left.mpr fun hx =>
    lt_of_not_ge fun hy => hsplit ⟨J,hj,not_not.mp hx,hy⟩

#print axioms add_small
#print axioms three_large
#print axioms trichotomy
end
end ChenAster.Heath
