/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenHalfMark

/-!
Half-mark decomposition adapted from Wren Aquila, Chen's theorem with
a prime below N^0.915, §1, https://hexagonmath.org/pdf/2612.01170v1 .
This version retains the exact excess on the many-mark rows. It uses
the existing local score and only the product bound (y+1)^4 > n.
-/
namespace ChenAqSwitch
open Real
open scoped Classical
set_option maxHeartbeats 800000

def marks (y : ℕ) (l : List ℕ) := (l.filter (fun p => p≤y)).length

lemma marks_le (y : ℕ) (l : List ℕ) : marks y l ≤ l.length :=
  List.length_filter_le _ _

lemma unmarked_power (y : ℕ) (l : List ℕ) (hpos : ∀ p∈l, 0<p) :
    (y+1)^(l.length-marks y l) ≤ l.prod := by
  induction l with
  | nil => simp [marks]
  | cons x l ih =>
    have h₁ := hpos x (by simp)
    have h₂ := ih (fun p hp => hpos p (by simp [hp]))
    have hm := marks_le y l
    by_cases hx : x≤y
    · have he : marks y (x::l) = marks y l + 1 := by simp [marks,hx]
      rw [he,List.length_cons,Nat.add_sub_add_right,List.prod_cons]
      exact h₂.trans (Nat.le_mul_of_pos_left _ h₁)
    · have he : marks y (x::l) = marks y l := by simp [marks,hx]
      rw [he,List.length_cons,show l.length+1-marks y l=l.length-marks y l+1 by omega,
        pow_succ',List.prod_cons]
      exact Nat.mul_le_mul (by omega) h₂

/-- The contribution that can be added back when replacing the score
by a count. The second summand counts excess marks in all rows. -/
noncomputable def refund (n m : ℕ) : ℝ :=
  (if n≤2 then (m:ℝ)/2 else 0) + ((m-2:ℕ):ℝ)/2

lemma refund_nonneg (n m : ℕ) : 0≤refund n m := by
  unfold refund
  split <;> positivity

theorem classify {n m : ℕ} (hm : m≤n) (ht : n≤ m+3) :
    1 - (m:ℝ)/2 + refund n m =
      (if n≤2 then (1:ℝ) else 0) +
      (if n=3 ∧ m=0 then 1 else 0) +
      (if n=3 ∧ m=1 then 1/2 else 0) +
      (if n=4 ∧ m=1 then 1/2 else 0) := by
  by_cases h : n≤2
  · simp [refund,h,show n≠3 by omega,show n≠4 by omega,Nat.sub_eq_zero_of_le (hm.trans h)]
  by_cases k : 2≤ m
  · simp [refund,h,show m≠0 by omega,show m≠1 by omega,Nat.cast_sub k]
    ring
  have hm' : m=0 ∨ m=1 := by omega
  rcases hm' with rfl|rfl
  · have hn : n=3 := by omega
    norm_num [refund,hn]
  · have hn : n=3 ∨ n=4 := by omega
    rcases hn with rfl|rfl <;> norm_num [refund]

theorem list_identity (y : ℕ) (l : List ℕ) (hpos : ∀ p∈l, 0<p)
    (hsize : l.prod < (y+1)^4) :
    ChenHalfMark.score y l + refund l.length (marks y l) =
      (if l.length≤2 then (1:ℝ) else 0) +
      (if l.length=3 ∧ marks y l=0 then 1 else 0) +
      (if l.length=3 ∧ marks y l=1 then 1/2 else 0) +
      (if l.length=4 ∧ marks y l=1 then 1/2 else 0) := by
  have ht : l.length≤ marks y l+3 := by
    by_contra! h
    have hi : 4≤l.length-marks y l := by omega
    exact hsize.not_ge ((Nat.pow_le_pow_right (by omega : 0<y+1) hi).trans
      (unmarked_power y l hpos))
  exact classify (marks_le y l) ht

/-- The upper boundary b=0.2835 is excluded, including when integral. -/
noncomputable def cutoff (N : ℕ) := ⌈(N:ℝ)^(567/2000:ℝ)⌉₊-1

lemma cutoff_ceil {N : ℕ} (hn : 1<N) :
    cutoff N+1=⌈(N:ℝ)^(567/2000:ℝ)⌉₊ := by
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  exact Nat.sub_add_cancel (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hp _))

theorem cutoff_lt {N : ℕ} (hn : 1<N) (p : ℕ) :
    p ≤ cutoff N ↔ (p:ℝ)<(N:ℝ)^(567/2000:ℝ) := by
  rw [←Nat.lt_succ_iff,Nat.succ_eq_add_one,cutoff_ceil hn,Nat.lt_ceil]

theorem size {N : ℕ} (hn : 1<N) : N < (cutoff N+1)^4 := by
  have hp : (1:ℝ)<N := by exact_mod_cast hn
  have ht : (N:ℝ)<((N:ℝ)^(567/2000:ℝ))^4 := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    exact (Real.rpow_one _).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hp (by norm_num))
  rw [cutoff_ceil hn]
  exact_mod_cast ht.trans_le (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 4)

#print axioms list_identity
#print axioms cutoff_lt
#print axioms size
end ChenAqSwitch
