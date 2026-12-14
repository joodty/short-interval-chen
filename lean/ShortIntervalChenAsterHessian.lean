/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib
/-! Hessian determinant for the shared translation. This is the exact
phase in three variables, including any size of the translation. -/
namespace ChenAster.Hessian
set_option maxHeartbeats 1500000

open Matrix

noncomputable def H (x z y δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-3*z/(x*(x+δ*z)), 3/(x+δ*z), 0;
     3/(x+δ*z), 3*δ/(x+δ*z), -1/y;
     0, -1/y, z/y^2]

theorem determinant {x z y δ : ℝ} (hx : x≠0) (hx' : x+δ*z≠0) (hy : y≠0) :
    (H x z y δ).det = -6*z/(x*(x+δ*z)*y^2) := by
  unfold H
  generalize he : x+δ*z = b at hx' ⊢
  simp [Matrix.det_fin_three]
  field_simp [hx, hx', hy]
  rw [← he]
  ring

theorem regular {x z y δ : ℝ} (hx : x≠0) (hx' : x+δ*z≠0) (hy : y≠0) (hz : z≠0) :
    (H x z y δ).det ≠ 0 := by
  rw [determinant hx hx' hy]
  exact div_ne_zero (mul_ne_zero (by norm_num) hz)
    (mul_ne_zero (mul_ne_zero hx hx') (pow_ne_zero _ hy))

variable {h τ d u v w σ l : ℝ}

noncomputable def shift (d l τ : ℝ) := max 0 ((d+4*l-2*τ)/3)
noncomputable def loss (h d σ l : ℝ) := 2*d-h+σ+5*l/2

structure Band (h τ d u v w σ l : ℝ) : Prop where
  hhi : h ≤ 100001/100000
  hlo : l+8712/10000 ≤ h
  lp : 0≤l
  d₁ : 3712/10000 ≤ d
  d₂ : d ≤ 389/1000
  t₁ : 37/100*h ≤ τ
  t₂ : τ ≤ 398/1000*h
  budget : d+h/4+5*τ/8 ≤ 87112/100000
  pos : 0 ≤ σ
  order₁ : u ≤ v
  order₂ : v ≤ w
  cap : w+σ ≤ τ
  sum : u+v+w+σ = h

theorem stationary (hb : Band h τ d u v w σ l)
    (hcost : -(1/1000) ≤ loss h d σ l) :
    1/1000 ≤ l ∧ 15/1000 ≤ d+l-w ∧ σ ≤ u := by
  rcases hb with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  unfold loss at hcost
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem gain (hb : Band h τ d u v w σ l) :
    let V := shift d l τ
    let E := loss h d σ l
    let U := d+l-u
    let B := 2*(d+l)-v-w
    0 ≤ V ∧ V ≤ l ∧
    E+1/10000 ≤ (V+U+σ)/2 ∧ E+1/10000 ≤ B/2-d/4+l/2-V/4 := by
  dsimp only [shift,loss]
  rcases hb with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  by_cases hx : 0 ≤ (d+4*l-2*τ)/3
  · rw [max_eq_right hx]
    refine ⟨hx,?_,?_,?_⟩ <;> linarith
  rw [max_eq_left (le_of_not_ge hx)]
  refine ⟨le_rfl,?_,?_,?_⟩ <;> linarith

theorem examples (hh : h ≤ 100001/100000) :
    3868/10000+h/4+5*(3749/10000*h)/8 ≤ 87112/100000 ∧
    3715/10000+h/4+5*(398/1000*h)/8 ≤ 87112/100000 ∧
    379/1000+h/4+5*(387/1000*h)/8 ≤ 87112/100000 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

#print axioms regular
#print axioms stationary
#print axioms gain
#print axioms examples
end ChenAster.Hessian
