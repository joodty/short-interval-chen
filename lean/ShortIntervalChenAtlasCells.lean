/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Logarithmic cells for straightening the prime intervals of the sieve.
An incomplete cell is charged its harmonic mass, with an explicit cost
for a singleton. No prime distribution estimate enters this lemma. -/
namespace ChenAtlas
open Finset Real
open scoped Classical
set_option maxHeartbeats 800000

noncomputable def tag (J : ℝ) (p : ℕ) := ⌊J * Real.log p⌋₊

theorem tag_mono {J : ℝ} (hj : 0≤J) {p q : ℕ} (hp : 0<p) (hle : p≤q) :
    tag J p ≤ tag J q :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hle)) hj)

lemma tag_span {J : ℝ} (hj : 2≤J) {p q : ℕ} (hp : 0<p) (hq : 0<q)
    (he : tag J p = tag J q) : J*((q:ℝ)-p) ≤ q ∧ (q:ℝ) ≤ 2*p := by
  have hj0 : 0≤J := by linarith
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hp1 : (tag J p:ℝ) ≤ J*Real.log p := Nat.floor_le
    (mul_nonneg hj0 (Real.log_natCast_nonneg p))
  have hq1 : J*Real.log q < (tag J q:ℝ)+1 := Nat.lt_floor_add_one _
  rw [he] at hp1
  have hl := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
  rw [Real.log_div hp0.ne' hq0.ne'] at hl
  have h₀ : (q:ℝ)-p ≤ q*(Real.log q - Real.log p) := by
    have hi : Real.log p - Real.log q + 1 ≤ (p:ℝ)/q := by linarith only [hl]
    linarith only [(le_div_iff₀ hq0).mp hi]
  have h₁ : J*((q:ℝ)-p) ≤ q := by
    have ht : J*(Real.log q - Real.log p) ≤ 1 := by linarith only [hp1,hq1]
    linarith only [mul_le_mul_of_nonneg_left h₀ hj0,mul_le_mul_of_nonneg_left ht hq0.le]
  refine ⟨h₁,?_⟩
  by_cases h : (p:ℝ)≤q
  · linarith only [h₁,mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr h)]
  · linarith

theorem cell_cost {J : ℝ} (hj : 2≤J) {i : ℕ} (S : Finset ℕ)
    (hs : ∀ p∈S, p.Prime ∧ J≤p ∧ tag J p=i) :
    (∑ p∈S,(1:ℝ)/p.totient) ≤ 6/J := by
  have hj0 : 0<J := by linarith
  by_cases h : S.Nonempty
  · let a := S.min' h
    let b := S.max' h
    obtain ⟨ha,haJ,hai⟩ := hs a (min'_mem S h)
    obtain ⟨hb,_,hbi⟩ := hs b (max'_mem S h)
    have hab : a≤b := min'_le S _ (max'_mem S h)
    have ha0 : 0<(a:ℝ) := Nat.cast_pos.mpr ha.pos
    obtain ⟨hs₁,hs₂⟩ := tag_span hj ha.pos hb.pos (hai.trans hbi.symm)
    have hcard : (S.card:ℝ) ≤ (b:ℝ)-a+1 := by
      have hsub : S⊆Icc a b := fun p hp => mem_Icc.mpr ⟨min'_le S p hp,le_max' S p hp⟩
      have hnat := card_le_card hsub
      rw [Nat.card_Icc] at hnat
      have hn : S.card+a ≤ b+1 := by omega
      linarith only [show (S.card:ℝ)+a ≤ b+1 by exact_mod_cast hn]
    have hi : (S.card:ℝ)*J ≤ 3*a := by
      linarith only [mul_le_mul_of_nonneg_right hcard hj0.le,hs₁,hs₂,haJ]
    apply le_trans (b:=∑ _p∈S,(2:ℝ)/a)
    · apply sum_le_sum
      intro p hp
      have pp := (hs p hp).1
      have hpa : a≤p := min'_le S _ hp
      have hφ : 0<(p.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr pp.pos)
      apply (div_le_div_iff₀ hφ ha0).mpr
      have hu : a ≤ 2*p.totient := by
        rw [Nat.totient_prime pp]; have := pp.two_le; omega
      rw [one_mul]
      exact_mod_cast hu
    · rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
      apply (div_le_div_iff₀ ha0 hj0).mpr
      linarith only [hi]
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    positivity

#print axioms cell_cost
end ChenAtlas
