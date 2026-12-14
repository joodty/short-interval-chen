/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! A free grouped length up to two fifths of the total mass.
If there are at least four large terms, any two give a split. -/
namespace ChenAster.FreeSplit
open Finset
noncomputable section
set_option maxHeartbeats 600000

def large (I : Finset ℕ) (w : ℕ → ℝ) (h t : ℝ) :=
  I.filter (fun i => h - 2*t < w i)

def small (I : Finset ℕ) (w : ℕ → ℝ) (h t : ℝ) :=
  I.filter (fun i => ¬ h - 2*t < w i)

def σ (I : Finset ℕ) (w : ℕ → ℝ) (h t : ℝ) :=
  ∑ i ∈ small I w h t, w i

variable {I : Finset ℕ} {w : ℕ → ℝ} {h t : ℝ}

def avoids (I : Finset ℕ) (w : ℕ → ℝ) (h t : ℝ) : Prop :=
  ∀ J ⊆ I, ¬ (t ≤ ∑ i ∈ J, w i) ∨ h - t < ∑ i ∈ J, w i

/-- A step no larger than the width of the forbidden interval cannot
take a partial sum from below it to above it. -/
lemma add_small (hgap : avoids I w h t) (J : Finset ℕ) (hj : J ⊆ I)
    (hs : (∑ i ∈ J, w i) < t) (T : Finset ℕ) (ht : T ⊆ small I w h t)
    (hd : Disjoint J T) :
    (∑ i ∈ J, w i) + (∑ i ∈ T, w i) < t := by
  induction T using Finset.induction_on with
  | empty => simpa using hs
  | @insert a T ha ih =>
    have hsub : T ⊆ small I w h t := fun _ hx => ht (mem_insert_of_mem hx)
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

theorem three_large (ht : 0 < t) (hc₀ : 5*t ≤ 2*h) (htot : (∑ i ∈ I, w i) = h)
    (hnn : ∀ i ∈ I, 0 ≤ w i) (hcap : ∀ i ∈ I, w i ≤ h - t)
    (hgap : avoids I w h t) :
    (large I w h t).card = 3 ∧ 2 * σ I w h t < 3*t - h ∧
      ∀ i ∈ large I w h t, w i + σ I w h t < t := by
  have hσ : 0 ≤ σ I w h t :=
    sum_nonneg fun i hi => hnn i (mem_filter.mp hi).1
  have hσt : σ I w h t < t := by
    have hs := add_small hgap ∅ (empty_subset _)
      (by simp only [sum_empty]; exact ht) _ (Subset.refl (small I w h t)) (by simp)
    simpa [σ] using hs
  have each : ∀ i ∈ large I w h t, w i + σ I w h t < t := by
    intro i hi
    obtain ⟨hiI, hil⟩ := mem_filter.mp hi
    have hs : ({i} : Finset ℕ) ⊆ I := singleton_subset_iff.mpr hiI
    have hlt : (∑ a ∈ ({i} : Finset ℕ), w a) < t := by
      have hx := hgap _ hs
      rw [sum_singleton] at hx ⊢
      exact lt_of_not_ge (hx.resolve_right (not_lt.mpr (hcap i hiI)))
    have hd : Disjoint ({i} : Finset ℕ) (small I w h t) := by
      rw [disjoint_singleton_left]
      exact fun hmem => (mem_filter.mp hmem).2 hil
    simpa [σ] using add_small hgap _ hs hlt _ (Subset.refl _) hd
  have he : (∑ i ∈ large I w h t, w i) + σ I w h t = h := by
    unfold large σ small
    rw [sum_filter_add_sum_filter_not, htot]
  have hlow : 3 ≤ (large I w h t).card := by
    by_contra! hbad
    have htwo : ((large I w h t).card : ℝ) ≤ 2 := by
      exact_mod_cast (show (large I w h t).card ≤ 2 by omega)
    have hsum : (∑ i ∈ large I w h t, w i) ≤ ∑ _i ∈ large I w h t, (t - σ I w h t) :=
      sum_le_sum fun i hi => (lt_sub_iff_add_lt.mpr (each i hi)).le
    rw [sum_const,nsmul_eq_mul] at hsum
    have hb := hsum.trans (mul_le_mul_of_nonneg_right htwo (sub_nonneg.mpr hσt.le))
    linarith only [hb,he,ht,hc₀,hσ]
  have hupp : (large I w h t).card ≤ 3 := by
    by_contra! hbad
    obtain ⟨J,hj,hj2⟩ := exists_subset_card_eq
      (show 2 ≤ (large I w h t).card by omega)
    have hjI : J ⊆ I := hj.trans (filter_subset _ _)
    have lower : ∀ S ⊆ large I w h t, 2 ≤ S.card → t ≤ ∑ i ∈ S, w i := by
      intro S hs hs2
      have hsum : (∑ _i ∈ S, (h-2*t)) ≤ ∑ i ∈ S, w i :=
        sum_le_sum fun i hi => le_of_lt (mem_filter.mp (hs hi)).2
      rw [sum_const,nsmul_eq_mul] at hsum
      have hc : (2:ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hs2
      have hp : 0 ≤ h-2*t := by linarith
      have hv := (mul_le_mul_of_nonneg_right hc hp).trans hsum
      linarith only [hv,hc₀]
    have hrem : 2 ≤ ((large I w h t) \ J).card := by
      rw [card_sdiff_of_subset hj]
      omega
    have hb := lower _ sdiff_subset hrem
    have hv := (hgap _ hjI).resolve_left (not_not.mpr (lower _ hj hj2.ge))
    have hsum := sum_sdiff hj (f:=w)
    linarith only [hsum,hv,hb,he,hσ]
  have hc := le_antisymm hupp hlow
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (large I w h t).card by omega)
  have hsum : (∑ j ∈ large I w h t, w j) < ∑ _j ∈ large I w h t, (t - σ I w h t) :=
    sum_lt_sum (fun j hj => (lt_sub_iff_add_lt.mpr (each j hj)).le)
      ⟨i,hi,lt_sub_iff_add_lt.mpr (each i hi)⟩
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] at hsum
  exact ⟨hc,by linarith only [hsum,he],each⟩

/-- The three alternatives allow a long factor, a balanced grouping, or
three large factors with all remaining mass controlled. -/
theorem trichotomy (ht : 0 < t) (hc₀ : 5*t ≤ 2*h) (htot : (∑ i ∈ I, w i) = h)
    (hnn : ∀ i ∈ I, 0 ≤ w i) :
    (∃ i ∈ I, h - t < w i) ∨
    (∃ J ⊆ I, (∑ i ∈ J, w i) ∈ Set.Icc (t) (h-t)) ∨
    ((large I w h t).card = 3 ∧ 2 * σ I w h t < 3*t - h ∧
      ∀ i ∈ large I w h t, w i + σ I w h t < t) := by
  by_cases hlong : ∃ i ∈ I, h - t < w i
  · exact Or.inl hlong
  right
  by_cases hsplit : ∃ J ⊆ I, (∑ i ∈ J, w i) ∈ Set.Icc (t) (h-t)
  · exact Or.inl hsplit
  right
  refine three_large ht hc₀ htot hnn (fun i hi => le_of_not_gt fun hx =>
    hlong ⟨i,hi,hx⟩) ?_
  intro J hj
  exact or_iff_not_imp_left.mpr fun hx =>
    lt_of_not_ge fun hy => hsplit ⟨J,hj,not_not.mp hx,hy⟩


#print axioms trichotomy
end
end ChenAster.FreeSplit
