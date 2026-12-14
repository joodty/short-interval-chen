/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
Bounds used in the paired fourth moment and the low conductor argument.
The scalar inequalities do not assume distribution results on primes.
-/
namespace ChenHour.PairsScale
open MeasureTheory
set_option maxHeartbeats 1300000
variable {h d x y z e b : ℝ}

/-- Keep all eight contributions from the three mixed second moments. -/
def expense (h d x y z : ℝ) :=
  1-h-2*d + max 0 (2*d-h+x) + max 0 (2*d-h+y) + max 0 (2*d-h+z)

def threeSizes (x y z : ℝ) : Prop :=
  19/200 ≤ x ∧ 181/600 ≤ y ∧ 181/600 ≤ z ∧ x+y+z=1

theorem eight (hs : threeSizes x y z)
    (h₀ : 1-h-2*d ≤ b)
    (h₁ : 2*(1-h)-19/200-181/600 ≤ b)
    (h₂ : 3*(1-h)+2*d-1-19/200 ≤ b)
    (h₃ : 4*(1-h)+4*d-2 ≤ b) :
    expense h d x y z ≤ b := by
  obtain ⟨hx,hy,hz,ht⟩ := hs
  unfold expense
  rcases max_choice (0:ℝ) (2*d-h+x) with a|a <;>
    rcases max_choice (0:ℝ) (2*d-h+y) with c|c <;>
      rcases max_choice (0:ℝ) (2*d-h+z) with f|f <;>
        rw [a,c,f] <;> linarith only [hx,hy,hz,ht,h₀,h₁,h₂,h₃]

/-- No spacing condition in the original task ranges. -/
theorem origin (hs : threeSizes x y z) (hl : 817/1000 ≤ h)
    (hd : 8/100 ≤ d) (hu : d ≤ (3829/10000)*h/(817/1000)) :
    expense h d x y z ≤ 2*(1318/10000) ∧
    expense h d x y z ≤ d-5/100 := by
  constructor <;> apply eight hs <;> linarith

theorem moving (hs : threeSizes x y z) (hl : 697/800 ≤ h)
    (hd : 8/100 ≤ d) (hu : d ≤ 4732/10000) :
    expense h d x y z ≤ 2*(2039/10000) ∧
    expense h d x y z ≤ d-5/100 := by
  constructor <;> apply eight hs <;> linarith

/-- The local argument changes the last factor to 1+M/Q.
Hence the second test has the weaker condition E ≤ b+d. -/
theorem short (hs : threeSizes x y z) (hl : 65/100 ≤ h)
    (hd : 3/100 ≤ d) (hu : d ≤ (37624/100000)*h/(817/1000))
    (hb : 0≤b) (hb' : 954/1000-h≤b) :
    expense h d x y z ≤ 2*b ∧ expense h d x y z ≤ b+d := by
  constructor <;> apply eight hs <;> linarith

theorem short650 (hs : threeSizes x y z) (hl : 65/100 ≤ h)
    (hd : 3/100 ≤ d) (hu : d ≤ (37624/100000)*h/(817/1000)) :
    expense h d x y z ≤ 2*(304/1000) ∧ expense h d x y z ≤ (304/1000)+d :=
  short hs hl hd hu (by norm_num) (by linarith)

variable {M L X : ℝ}
private theorem sqrt_bound (hX : 1≤X) (hL : 1≤L)
    (h : M^2 ≤ 2*L*X^(2*b)) : M ≤ 2*L*X^b := by
  have hx : 0<X := by linarith
  have hl : 0<L := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  apply h.trans
  rw [mul_pow,show (2:ℝ)*b=b+b by ring, Real.rpow_add hx, ←sq]
  exact mul_le_mul_of_nonneg_right (by nlinarith : 2*L ≤ (2*L)^2) (by positivity)

/-- The off-diagonal with three free targets. -/
theorem local_count (hX : 1≤X) (hL : 1≤L) (hm : 0≤M)
    (he : e≤2*b) (hf : e≤b+d)
    (h : M^2 ≤ L*X^e*(1+M/X^d)) : M ≤ 2*L*X^b := by
  have hx : 0<X := by linarith
  have hl : 0<L := by linarith
  by_cases ha : M≤X^d
  · have ha' := (div_le_one (by positivity : 0<X^d)).mpr ha
    apply sqrt_bound hX hL
    calc
      _ ≤ L*X^e*(1+M/X^d) := h
      _ ≤ L*X^(2*b)*(1+1) := by gcongr
      _ = _ := by ring
  · have ha' := (one_le_div (by positivity : 0<X^d)).mpr (le_of_not_ge ha)
    have mp : 0<M := lt_trans (by positivity : 0<X^d) (lt_of_not_ge ha)
    apply le_of_mul_le_mul_right _ mp
    calc
      M*M = M^2 := (sq _).symm
      _ ≤ L*X^e*(1+M/X^d) := h
      _ ≤ L*X^(b+d)*(M/X^d+M/X^d) := by gcongr
      _ = 2*L*X^b*M := by rw [Real.rpow_add hx]; field_simp; ring

/-- The off-diagonal with four free targets. -/
theorem global_count (hX : 1≤X) (hL : 1≤L) (hsmall : 2*L≤X^(5/100:ℝ))
    (he : e≤2*b) (hf : e≤d-5/100)
    (h : M^2 ≤ L*X^e*(1+M^2/X^d)) : M ≤ 2*L*X^b := by
  have hx : 0<X := by linarith
  have hl : 0<L := by linarith
  have ha : 2*L*X^e ≤ X^d := by
    calc
      _ ≤ X^(5/100:ℝ) * X^e := by gcongr
      _ = X^((5/100:ℝ)+e) := (Real.rpow_add hx _ _).symm
      _ ≤ X^d := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hb : 2*L*X^e*(M^2/X^d) ≤ M^2 := by
    calc
      _ ≤ X^d*(M^2/X^d) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by field_simp
  have hc : X^e ≤ X^(2*b) := Real.rpow_le_rpow_of_exponent_le hX he
  apply sqrt_bound hX hL
  linarith only [h,hb,mul_le_mul_of_nonneg_left hc hl.le]

/-- Interpolation with two moments on opposite sides of 1.
The choice of R such that Q*R^21=1 saves Q^(1/21) after averaging. -/
theorem low_point {v R : ℝ} (hv : 0≤v) (hr : 0<R) :
    v ≤ R * v^(19/20:ℝ) + (R^20)⁻¹ * v^2 := by
  by_cases hp : v = 0
  · rw [hp]
    positivity
  have hpos := lt_of_le_of_ne hv (Ne.symm hp)
  by_cases ha : v^(1/20:ℝ) ≤ R
  · apply le_trans _ (le_add_of_nonneg_right (by positivity : 0 ≤ (R^20)⁻¹ * v^2))
    calc
      v = v^(1/20:ℝ)*v^(19/20:ℝ) := by
        rw [← Real.rpow_add hpos,show (1/20:ℝ)+19/20=1 by norm_num,Real.rpow_one]
      _ ≤ R*v^(19/20:ℝ) := by gcongr
  · apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤ R * v^(19/20:ℝ)))
    have hpow := pow_le_pow_left₀ hr.le (le_of_not_ge ha) 20
    rw [← Real.rpow_mul_natCast hv,show (1/20:ℝ)*(↑(20:ℕ))=1 by norm_num,Real.rpow_one] at hpow
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity : 0<R^20),sq]
    exact mul_le_mul_of_nonneg_left hpow hv

theorem low_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {Q R B : ℝ} (hr : 0<R) (hqr : Q*R^21=1)
    (hf : ∀ x, 0≤f x)
    (i₁ : Integrable f μ)
    (i₂ : Integrable (fun x => f x ^ (19/20:ℝ)) μ)
    (i₃ : Integrable (fun x => (f x)^2) μ)
    (h₂ : (∫ x, f x ^ (19/20:ℝ) ∂μ) ≤ Q*B)
    (h₃ : (∫ x, (f x)^2 ∂μ) ≤ B) :
    (∫ x, f x ∂μ) ≤ 2*Q*R*B := by
  have i := i₂.const_mul R
  have j := i₃.const_mul (R^20)⁻¹
  have hh := integral_mono i₁ (i.add j) (fun x => low_point (hf x) hr)
  rw [integral_add' i j,integral_const_mul,integral_const_mul] at hh
  have hinv : (R^20)⁻¹ = Q*R := by
    apply inv_eq_of_mul_eq_one_right
    convert hqr using 1
    ring
  rw [hinv] at hh
  have hq : 0<Q := by
    by_contra! hq
    have := mul_nonpos_of_nonpos_of_nonneg hq (show 0≤R^21 by positivity)
    linarith
  linarith only [hh,mul_le_mul_of_nonneg_left h₂ hr.le,
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0≤Q*R)]

#print axioms origin
#print axioms moving
#print axioms short
#print axioms short650
#print axioms local_count
#print axioms global_count
#print axioms low_moment
end ChenHour.PairsScale
