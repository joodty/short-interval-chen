/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Coefficients of the simple poles after any fixed number of additive
differences. We may discard the bounded primes p ≤ 2^r in applications.
Even coinciding subset sums of nonzero shifts leave a nonzero pole. -/
namespace ChenAster.Pole
open Finset
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def residues : List (ZMod p) → ZMod p → ZMod p
  | [], x => if x=0 then 1 else 0
  | u::us, x => residues us (x+u) - residues us x

lemma small_support (us : List (ZMod p)) :
    ∃ A : Finset (ZMod p), A.card ≤ 2^us.length ∧ ∀ x, residues us x ≠ 0 → x∈A := by
  induction us with
  | nil =>
    refine ⟨{0},by simp,?_⟩
    intro x hx
    by_contra hn
    simp at hn
    simp [residues,hn] at hx
  | cons u us ih =>
    obtain ⟨A,hA,h⟩ := ih
    refine ⟨A ∪ A.image (fun x => x-u),?_,?_⟩
    · refine (card_union_le _ _).trans ?_
      rw [List.length_cons,pow_succ,mul_two]
      exact Nat.add_le_add hA (card_image_le.trans hA)
    intro x hx
    by_cases h0 : residues us x = 0
    · have h1 : residues us (x+u) ≠ 0 := by simpa [residues,h0] using hx
      exact mem_union_right _ (mem_image.mpr ⟨x+u,h _ h1,add_sub_cancel_right x u⟩)
    exact mem_union_left _ (h x h0)

lemma constant_of_period {u : ZMod p} (hu : u ≠ 0) (f : ZMod p → ZMod p)
    (h : ∀ x, f (x+u)=f x) (x y : ZMod p) : f x=f y := by
  have hs (n : ℕ) : f (x + (n:ZMod p)*u) = f x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,h,ih]
  have hm := hs ((y-x)/u).val
  rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hu,add_sub_cancel] at hm
  exact hm.symm

theorem survives (us : List (ZMod p)) (hp : 2^us.length<p)
    (hu : ∀ u∈us, u ≠ 0) : ∃ x, residues us x ≠ 0 := by
  induction us with
  | nil => exact ⟨0,by simp [residues]⟩
  | cons u us ih =>
    have ht : 2^us.length<p := by
      rw [List.length_cons,pow_succ] at hp
      omega
    obtain ⟨x,hx⟩ := ih ht (fun a ha => hu a (List.mem_cons_of_mem _ ha))
    obtain ⟨A,hA,h⟩ := small_support us
    have hmiss : ∃ y : ZMod p, y∉A := by
      by_contra! hf
      have he : A = univ := eq_univ_of_forall hf
      rw [he,card_univ,ZMod.card] at hA
      omega
    obtain ⟨y,hy⟩ := hmiss
    by_contra! he
    have hi : ∀ t, residues us (t+u) = residues us t :=
      fun t => sub_eq_zero.mp (he t)
    have hc := constant_of_period (hu u (by simp)) _ hi x y
    exact hy (h y (hc ▸ hx))

#print axioms small_support
#print axioms constant_of_period
#print axioms survives
end
end ChenAster.Pole
