/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaFineTable
import ShortIntervalChenNovaHalfHarmonic

/-!
Sum the second index by partial fractions and two opposite logarithmic
increments. The lower endpoint is one less than the larger of 36200 and i.
The first mark doubles the entire row starting at i = 36200.
-/
namespace ChenNovaFineGrid
open Finset Real
open ChenNovaHalfGrid (log_step)
set_option maxHeartbeats 1100000

noncomputable def ticket (i j : ℕ) : ℝ :=
  if base i < j then 120000*(marks i:ℝ)/(2*(i:ℝ)*j*((120000-i-j-2:ℕ):ℝ)) else 0

lemma ticket_nonneg (i j : ℕ) : 0≤ ticket i j := by
  unfold ticket
  split <;> positivity

noncomputable def scale (i : ℕ) : ℝ :=
  120000*40000*(marks i:ℝ)/(2*(i:ℝ)*((120000-i:ℕ)+1)*(40000-3))

noncomputable def F (i j : ℕ) : ℝ :=
  Real.log (max (base i) j : ℕ) - Real.log (((120000-i:ℕ):ℝ)-(max (base i) j : ℕ))

lemma base_bounds (i : ℕ) (hu : i≤ 40000) : 36199 ≤ base i ∧ base i ≤ 39999 := by
  unfold base
  omega

lemma kernel_step (i j : ℕ) (hi : 11400≤ i) (hu : i≤ 40000)
    (hj : base i < j) (hij : j≤(120000-i)/2) :
    ticket i j ≤ scale i * (1/(j:ℝ)+1/(((120000-i:ℕ):ℝ)+1-j)) := by
  let s : ℝ := (120000-i:ℕ)
  let a : ℝ := (120000-i-j-2:ℕ)
  have hb := base_bounds i hu
  have hi0 : (0:ℝ)< i := by exact_mod_cast (show 0< i by omega)
  have hj0 : (0:ℝ)< j := by exact_mod_cast (show 0< j by omega)
  have hm : (0:ℝ)< marks i := by unfold marks; split <;> norm_num
  have he : s+1-j=a+3 := by
    have h : (120000-i:ℕ)=(120000-i-j-2:ℕ)+2+j := by omega
    dsimp only [s,a]
    conv_lhs => rw [h]
    push_cast
    ring
  have ha : 39998≤ a := by dsimp only [a]; exact_mod_cast (show 39998≤ 120000-i-j-2 by omega)
  have ha' : 0< a := by linarith
  have hs : 0< s+1-j := by linarith
  have hs' : 0< s+1 := by linarith
  have hx : 1/(j:ℝ)+1/(s+1-j)=(s+1)/((j:ℝ)*(s+1-j)) := by field_simp; ring
  rw [ticket,ite_eq_left hj]
  change 120000*(marks i:ℝ)/(2*(i:ℝ)*j*a) ≤
    120000*40000*(marks i:ℝ)/(2*(i:ℝ)*(s+1)*(40000-3))*(1/(j:ℝ)+1/(s+1-j))
  rw [hx]
  field_simp
  linarith

lemma increment (i j : ℕ) (hi : 11400≤ i) (hu : i≤ 40000) (hj0 : 1≤ j)
    (hij : j≤(120000-i)/2) : ticket i j ≤ scale i * (F i j - F i (j-1)) := by
  by_cases hj : base i < j
  · have hb := base_bounds i hu
    have h1 : (1:ℝ)< j := by exact_mod_cast (show 1< j by omega)
    have h2 : (1:ℝ)<((120000-i:ℕ):ℝ)+1-j := by
      have h : (j:ℝ)<((120000-i:ℕ):ℝ) := by exact_mod_cast (show j< 120000-i by omega)
      linarith
    apply (kernel_step i j hi hu hj hij).trans
    apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
    unfold F
    rw [max_eq_right (show base i ≤ j by omega),max_eq_right (show base i ≤ j-1 by omega),
      Nat.cast_sub hj0,Nat.cast_one]
    have hl := log_step h2
    rw [show ((120000-i:ℕ):ℝ)+1-j-1=((120000-i:ℕ):ℝ)-j by ring,
      show ((120000-i:ℕ):ℝ)+1-j=((120000-i:ℕ):ℝ)-(j-1) by ring] at hl
    rw [show ((120000-i:ℕ):ℝ)+1-j=((120000-i:ℕ):ℝ)-(j-1) by ring]
    linarith only [log_step h1,hl]
  · simp only [ticket,ite_eq_right hj,F,max_eq_left (show j≤ base i by omega),
      max_eq_left (show j-1≤ base i by omega),sub_self,mul_zero,le_refl]

theorem row_integral (i : ℕ) (hi : 11400≤ i) (hu : i≤ 40000) :
    (∑ k∈range ((120000-i)/2+1-i),ticket i (i+k)) ≤
      scale i * Real.log ((((120000-i:ℕ):ℝ)-base i)/base i) := by
  let n := (120000-i)/2+1-i
  let f := fun k => F i (i+k-1)
  have hscale : 0≤ scale i := by unfold scale; positivity
  have hs : ∀ k∈range n, ticket i (i+k) ≤ scale i*(f (k+1)-f k) := by
    intro k hk
    have hk' : k < (120000-i)/2+1-i := mem_range.mp hk
    dsimp [f]
    exact increment i _ hi hu (by omega) (by omega)
  apply (sum_le_sum hs).trans
  rw [←mul_sum,sum_range_sub]
  apply mul_le_mul_of_nonneg_left _ hscale
  have hb := base_bounds i hu
  have h0 : f 0 = -Real.log ((((120000-i:ℕ):ℝ)-base i)/base i) := by
    have h : (base i:ℝ)<((120000-i:ℕ):ℝ) := by
      exact_mod_cast (show base i< 120000-i by omega)
    have hpos : (0:ℝ)< base i := by exact_mod_cast (show 0< base i by omega)
    unfold f F
    rw [max_eq_left (show i+0-1≤ base i by unfold base; omega),
      Real.log_div (sub_pos.mpr h).ne' hpos.ne']
    ring
  have hn : f n ≤ 0 := by
    unfold f F
    apply sub_nonpos.mpr
    apply Real.log_le_log
    · exact_mod_cast (show 0< max (base i) (i+n-1) by omega)
    · apply le_sub_iff_add_le.mpr
      exact_mod_cast (show max (base i) (i+n-1)+max (base i) (i+n-1)≤ 120000-i by
        dsimp [n]; omega)
  linarith only [h0,hn]

#print axioms row_integral
end ChenNovaFineGrid
