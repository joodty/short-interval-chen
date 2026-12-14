/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
Charge simultaneous exceptions to a finite sum of squares over residue
classes. The argument uses only the pairwise collision bound on the
exceptional set and does not assume an interval or any particular sequence.
-/
namespace ChenAster.BothPressure
open Finset

variable {S R : Finset ℕ} {B L V : ℝ} {F : ℕ → ℕ → ℝ}

private noncomputable def load (S : Finset ℕ) (r a : ℕ) : ℝ :=
  ∑ n ∈ S, if n % r = a then (1:ℝ) else 0

private theorem load_sum (S : Finset ℕ) {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ) :
    (∑ a ∈ range r, load S r a * f a) = ∑ n ∈ S, f (n % r) := by
  simp only [load, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  simp [Nat.mod_lt n hr]

theorem collision_energy (hr : ∀ r ∈ R, 0 < r)
    (hL : 0 ≤ L)
    (hc : ∀ n ∈ S, ∀ m ∈ S, n ≠ m →
      ((R.filter (fun r => n % r = m % r)).card : ℝ) ≤ L) :
    (∑ r ∈ R, ∑ a ∈ range r,
      (∑ n ∈ S, if n % r = a then (1:ℝ) else 0)^2) ≤
      (S.card:ℝ)*R.card + (S.card:ℝ)^2*L := by
  calc
    _ = ∑ r ∈ R, ∑ n ∈ S, ∑ m ∈ S, if m % r = n % r then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro r h
      simp only [sq]
      exact load_sum S (hr r h) (load S r)
    _ ≤ ∑ _n ∈ S, ((R.card:ℝ) + S.card*L) := by
      rw [sum_comm]
      apply sum_le_sum
      intro n hn
      rw [sum_comm]
      calc
        _ ≤ ∑ m ∈ S, ((if m = n then (R.card:ℝ) else 0) + L) := by
          apply sum_le_sum
          intro m hm
          by_cases he : m = n
          · subst m
            simpa using le_add_of_nonneg_right (a:=(R.card:ℝ)) hL
          · rw [ite_eq_right he, zero_add, sum_boole]
            exact hc m hm n hn he
        _ = _ := by simp [sum_add_distrib,hn]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- The large-value bound before absorbing the off-diagonal term. -/
theorem pressure
    (hB : 0 < B) (hr : ∀ r ∈ R, 0 < r) (hL : 0 ≤ L)
    (hc : ∀ n ∈ S, ∀ m ∈ S, n ≠ m →
      ((R.filter (fun r => n % r = m % r)).card : ℝ) ≤ L)
    (hlarge : ∀ n ∈ S, B ≤ ∑ r ∈ R, |F r (n % r)|)
    (hV : (∑ r ∈ R, ∑ a ∈ range r, (F r a)^2) ≤ V) :
    ((S.card:ℝ)*B)^2 ≤ ((S.card:ℝ)*R.card + (S.card:ℝ)^2*L)*V := by
  let T := R.sigma (fun r => range r)
  let x := fun z : Sigma (fun _ : ℕ => ℕ) => load S z.1 z.2
  let y := fun z : Sigma (fun _ : ℕ => ℕ) => |F z.1 z.2|
  have hx : (∑ z ∈ T, (x z)^2) ≤ (S.card:ℝ)*R.card + (S.card:ℝ)^2*L := by
    unfold T
    rw [sum_sigma]
    exact collision_energy hr hL hc
  have hy : (∑ z ∈ T, (y z)^2) ≤ V := by
    unfold T
    rw [sum_sigma]
    simpa only [y,sq_abs] using hV
  have hxy : (S.card:ℝ)*B ≤ ∑ z ∈ T, x z*y z := by
    unfold T
    rw [sum_sigma,← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum hlarge).trans_eq
    rw [sum_comm]
    apply sum_congr rfl
    intro r h
    exact (load_sum S (hr r h) (fun a => |F r a|)).symm
  exact (pow_le_pow_left₀ (by positivity) hxy 2).trans
    ((sum_mul_sq_le_sq_mul_sq T x y).trans
      (mul_le_mul hx hy (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))

/-- If pair collisions have sufficiently small cost, only the diagonal remains. -/
theorem count
    (hB : 0 < B) (hr : ∀ r ∈ R, 0 < r) (hL : 0 ≤ L)
    (hc : ∀ n ∈ S, ∀ m ∈ S, n ≠ m →
      ((R.filter (fun r => n % r = m % r)).card : ℝ) ≤ L)
    (hlarge : ∀ n ∈ S, B ≤ ∑ r ∈ R, |F r (n % r)|)
    (hV : (∑ r ∈ R, ∑ a ∈ range r, (F r a)^2) ≤ V)
    (hsmall : 2*L*V ≤ B^2) :
    (S.card:ℝ)*B^2 ≤ 2*R.card*V := by
  have hv : 0 ≤ V :=
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans hV
  rcases (Nat.cast_nonneg (α:=ℝ) S.card).eq_or_lt with hs | hs
  · rw [← hs,zero_mul]
    positivity
  apply le_of_mul_le_mul_left _ hs
  have h := pressure hB hr hL hc hlarge hV
  have ht := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (S.card:ℝ))
  linarith only [h,ht]

#print axioms collision_energy
#print axioms pressure
#print axioms count
end ChenAster.BothPressure
