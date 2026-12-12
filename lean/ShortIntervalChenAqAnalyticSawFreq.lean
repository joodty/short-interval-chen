/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticSawBase

/-! Both signs of a frequency carry the same norm for real weights. -/
namespace ChenAqSaw
open Finset Real
open scoped Classical
set_option maxHeartbeats 1100000

noncomputable def freq (X : Finset ℕ) (a t : ℕ → ℝ) (j : ℤ) : ℂ :=
  ∑ p∈X, (a p:ℂ) * e ((j:ℝ)*t p)

def nz (h : ℕ) : Finset ℤ :=
  (Icc (-(h:ℤ)) h).filter (fun j => j≠0)

lemma neg_e (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  unfold e
  rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  congr 1
  ring

lemma freq_neg (X : Finset ℕ) (a t : ℕ → ℝ) (j : ℤ) :
    ‖freq X a t (-j)‖ = ‖freq X a t j‖ := by
  have he : freq X a t (-j) = (starRingEnd ℂ) (freq X a t j) := by
    unfold freq
    simp only [Int.cast_neg,neg_mul,neg_e,map_sum,map_mul,Complex.conj_ofReal]
  rw [he,Complex.norm_conj]

lemma freq_zero (X : Finset ℕ) (a t : ℕ → ℝ) (ha : ∀ p∈X, 0≤a p ∧ a p≤1) :
    ‖freq X a t 0‖ ≤ (X.card:ℝ) := by
  unfold freq
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p∈X,(1:ℝ) := by
      apply sum_le_sum
      intro p hp
      simp only [e,Int.cast_zero,zero_mul,mul_zero,Complex.ofReal_zero,Complex.exp_zero,
        mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha p hp).1]
      exact (ha p hp).2
    _ = _ := by simp

lemma split_freq (h : ℕ) (f : ℤ → ℝ) :
    (∑ j∈nz h, f j) =
    (∑ k∈Icc 1 h, f (k:ℤ)) + ∑ k∈Icc 1 h, f (-(k:ℤ)) := by
  let I := Icc 1 h
  let P := I.image (fun k : ℕ => (k:ℤ))
  let M := I.image (fun k : ℕ => -(k:ℤ))
  have he : nz h = P ∪ M := by
    ext j
    simp only [nz,P,M,I,mem_filter,mem_Icc,mem_union,mem_image]
    constructor
    · rintro ⟨⟨hl,hu⟩,hn⟩
      by_cases hj : 0<j
      · left
        exact ⟨j.toNat,by omega,by omega⟩
      · right
        exact ⟨(-j).toNat,by omega,by omega⟩
    · rintro (⟨k,⟨hl,hu⟩,he⟩ | ⟨k,⟨hl,hu⟩,he⟩) <;> omega
  have hd : Disjoint P M := by
    apply disjoint_left.mpr
    intro j hp hm
    obtain ⟨k,hk,he⟩ := mem_image.mp hp
    obtain ⟨l,hl,he'⟩ := mem_image.mp hm
    have hk1 := (mem_Icc.mp hk).1
    omega
  rw [he,sum_union hd]
  unfold P M I
  rw [sum_image (by intro x _ y _ h; dsimp at h; omega),
    sum_image (by intro x _ y _ h; dsimp at h; omega)]

lemma pair_freq (X : Finset ℕ) (a t : ℕ → ℝ) (C : ℝ) (h : ℕ) :
    (∑ j∈nz h, C/|(j:ℝ)| * ‖freq X a t j‖) =
      2*(∑ k∈Icc 1 h, C/k*‖∑ p∈X, (a p:ℂ)*e ((k:ℝ)*t p)‖) := by
  rw [split_freq,two_mul]
  simp only [freq_neg,Int.cast_neg,abs_neg,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  simp only [freq,Int.cast_natCast]

lemma insert_zero (h : ℕ) (f : ℤ → ℂ) :
    (∑ j∈Icc (-(h:ℤ)) h, f j) = f 0 + ∑ j∈nz h, f j := by
  have hh : (0:ℤ)∈Icc (-(h:ℤ)) h := mem_Icc.mpr ⟨by omega,by omega⟩
  have he : (Icc (-(h:ℤ)) h).erase 0 = nz h := by
    ext j
    simp only [nz,mem_erase,mem_filter,and_comm]
  rw [←add_sum_erase _ f hh,he]

#print axioms pair_freq
end ChenAqSaw
