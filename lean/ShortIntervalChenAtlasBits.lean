/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasTensor

/-! Binary comparison via the most significant differing bit. The
multiplier norm of a single ordered cutoff is at most the number of
bits in the smaller rank table, regardless of the labels' sizes. -/
namespace ChenTensor
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {R S : Finset ℕ} {F : MatrixR} {B : ℝ}

theorem bounded.bits (h : bounded R S F B) (k : ℕ)
    (x y : ℕ→ℕ) (hx : ∀ r∈R, x r < 2^k) (hy : ∀ s∈S, y s < 2^k) :
    bounded R S (mask F (fun r s => x r < y s)) (k*B) := by
  induction k generalizing x y with
  | zero =>
    intro a b ha hb
    have he : test R S (mask F (fun r s => x r < y s)) a b = 0 := by
      apply sum_eq_zero
      intro r _
      apply sum_eq_zero
      intro s hs
      have := hy s hs
      rw [pow_zero] at this
      have hnot : ¬x r < y s := by omega
      simp [mask,hnot]
    simp [he]
  | succ k ih =>
    let X (r : ℕ) := x r / 2
    let Y (s : ℕ) := y s / 2
    have ha : ∀ r∈R, X r < 2^k := by
      intro r hr
      have hh := hx r hr
      rw [pow_succ] at hh
      unfold X;omega
    have hb : ∀ s∈S, Y s < 2^k := by
      intro s hs
      have hh := hy s hs
      rw [pow_succ] at hh
      unfold Y;omega
    have he := (h.equal X Y).rect (fun r => x r%2=0) (fun s => y s%2=1)
    rw [Nat.cast_succ,add_mul,one_mul]
    apply ((ih X Y ha hb).add he).congr
    intro r _ s _
    unfold mask X Y
    split_ifs <;> first | omega | ring

noncomputable def rank (S : Finset ℕ) (y : ℕ→ℕ) (t : ℕ) :=
  (S.filter (fun s => y s ≤ t)).card

lemma rank_lt {s : ℕ} (hs : s∈S) (y : ℕ→ℕ) (t : ℕ) :
    rank S y t < rank S y (y s) ↔ t < y s := by
  constructor
  · intro ht
    by_contra! hh
    apply ht.not_ge
    apply card_le_card
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h₁,h₂.trans hh⟩
  · intro ht
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨h₁,h₂.trans ht.le⟩
    intro h
    exact ht.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨hs,le_rfl⟩))).2

theorem bounded.lt (h : bounded R S F B) {k : ℕ} (hk : S.card < 2^k) (x y : ℕ→ℕ) :
    bounded R S (mask F (fun r s => x r < y s)) (k*B) := by
  have ht (t : ℕ) : rank S y t < 2^k := (card_le_card (filter_subset _ S)).trans_lt hk
  apply (h.bits k (fun r => rank S y (x r)) (fun s => rank S y (y s))
    (fun _ _ => ht _) (fun _ _ => ht _)).congr
  intro r _ s hs
  have hiff := rank_lt hs y (x r)
  unfold mask
  split_ifs <;> tauto

lemma bounded.transpose (h : bounded R S F B) :
    bounded S R (fun s r => F r s) B := by
  intro a b ha hb
  have ht : test S R (fun s r => F r s) a b = test R S F b a := by
    unfold test
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [mul_comm (a s)]
  rw [ht]
  exact h b a hb ha

theorem bounded.gt (h : bounded R S F B) {k : ℕ} (hk : R.card < 2^k) (x y : ℕ→ℕ) :
    bounded R S (mask F (fun r s => y s < x r)) (k*B) :=
  (h.transpose.lt hk y x).transpose

#print axioms bounded.lt
#print axioms bounded.gt
end ChenTensor
