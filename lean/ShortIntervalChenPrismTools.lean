/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Generic estimates for weighted row sums, rectangular energies and interval cuts. -/
namespace ChenPrism
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768

lemma square_linear (R J : Finset ℕ) (F : ℕ → ℕ → ℝ) (w : ℕ → ℝ) :
    (∑ r ∈ R, (∑ j ∈ J, w j * F r j)^2) =
      ∑ x ∈ J ×ˢ J, (w x.1 * w x.2) * (∑ r ∈ R, F r x.1 * F r x.2) := by
  simp only [mul_sum]
  rw [sum_comm (s:=J ×ˢ J)]
  apply sum_congr rfl
  intro r _
  rw [sq, sum_mul_sum, sum_product]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem square_cs (R J : Finset ℕ) (F : ℕ → ℕ → ℝ) (w : ℕ → ℝ) :
    (∑ r ∈ R, (∑ j ∈ J, w j * F r j)^2)^2 ≤
      (∑ j ∈ J, w j^2)^2 * ∑ j ∈ J, ∑ k ∈ J, (∑ r ∈ R, F r j * F r k)^2 := by
  have hc := sum_mul_sq_le_sq_mul_sq (J ×ˢ J) (fun x => w x.1 * w x.2)
    (fun x => ∑ r ∈ R, F r x.1 * F r x.2)
  have he : (∑ x ∈ J ×ˢ J, (w x.1 * w x.2)^2) = (∑ j ∈ J, w j^2)^2 := by
    rw [sum_product, sq (∑ j ∈ J, w j^2), sum_mul_sum]
    simp only [mul_pow]
  rw [square_linear]
  apply hc.trans_eq
  rw [he, sum_product]

lemma chop_bound (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (z : ℕ)
    {L Q : ℕ} {B : ℝ} (hq : 0 < Q) (hl : Q ≤ L) (hb : 0 ≤ B)
    (hu : ∀ b : ℕ, z ≤ b → b+Q ≤ z+L → (∑ r ∈ range Q, f (b+r)) ≤ (Q:ℝ)*B) :
    (∑ r ∈ range L, f (z+r)) ≤ ((L:ℝ)+Q)*B := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    have hprefix : (∑ r ∈ range (L-Q), f (z+r)) ≤ (L:ℝ)*B := by
      by_cases h : Q ≤ L-Q
      · have hi := ih (L-Q) (by omega) h (fun b h₁ h₂ => hu b h₁ (by omega))
        rw [Nat.cast_sub hl, sub_add_cancel] at hi
        exact hi
      · apply le_trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (show L-Q ≤ Q by omega)) (fun _ _ _ => hf _))
        exact (hu z le_rfl (by omega)).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hb)
    have hlast := hu (z+(L-Q)) (by omega) (by omega)
    conv_lhs => rw [← Nat.sub_add_cancel hl, sum_range_add]
    simp only [← Nat.add_assoc]
    rw [add_mul]
    exact add_le_add hprefix hlast

theorem chop (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (z : ℕ)
    {L Q : ℕ} {B : ℝ} (hq : 0 < Q) (hl : Q ≤ L) (hb : 0 ≤ B)
    (hs : ((L:ℝ)+Q)*B < ∑ r ∈ range L, f (z+r)) :
    ∃ b : ℕ, z ≤ b ∧ b+Q ≤ z+L ∧ (Q:ℝ)*B < ∑ r ∈ range Q, f (b+r) := by
  by_contra! hu
  exact hs.not_ge (chop_bound f hf z hq hl hb hu)

variable {P T Y L C W μ B D : ℝ}

lemma cycle_diagonal (hp : 0<P) (ht : 1≤T) (hl : 1≤L) (hl' : L≤T)
    (hy : P^2≤Y) (hw : P^2≤W) (hc : 0≤C) (hc' : C≤2*Y)
    (hm : 2000*T^10/P≤μ/2) :
    128*L^4*((C^2*W+3*C*W^2)*(4*T^2)^4) ≤ μ^2*W^2*Y^2 := by
  have ht₀ := zero_lt_one.trans_le ht
  have hl₀ := zero_lt_one.trans_le hl
  have hy₀ := (pow_pos hp 2).trans_le hy
  have hw₀ := (pow_pos hp 2).trans_le hw
  have hcount : P^2*(C^2*W+3*C*W^2) ≤ 10*W^2*Y^2 := by
    rw [mul_add]
    calc
      _ ≤ W*((2*Y)^2*W) + Y*(3*(2*Y)*W^2) := by gcongr
      _ = _ := by ring
  have hm₁ : 4000*T^10 ≤ μ*P := by linarith only [(div_le_iff₀ hp).mp hm]
  have hscale : 327680*L^4*T^8 ≤ (μ*P)^2 := by
    calc
      _ ≤ 327680*T^4*T^8 := by gcongr
      _ = 327680*T^12 := by ring
      _ ≤ 16000000*T^20 := mul_le_mul (by norm_num)
        (pow_le_pow_right₀ ht (by norm_num)) (by positivity) (by norm_num)
      _ = (4000*T^10)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hm₁ 2
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  calc
    _ = 128*L^4*(P^2*(C^2*W+3*C*W^2))*(4*T^2)^4 := by ring
    _ ≤ 128*L^4*(10*W^2*Y^2)*(4*T^2)^4 := by gcongr
    _ = 327680*L^4*T^8*W^2*Y^2 := by ring
    _ ≤ (μ*P)^2*W^2*Y^2 := by gcongr
    _ = _ := by ring

theorem cycle_charge (hp : 0<P) (ht : 1≤T) (hl : 1≤L) (hl' : L≤T)
    (hy : P^2≤Y) (hw : P^2≤W) (hc : 0≤C) (hc' : C≤2*Y)
    (hm : 2000*T^10/P≤μ/2) (hb : μ^2*W^2*Y^2 < 64*L^4*B)
    (he : B≤D+(C^2*W+3*C*W^2)*(4*T^2)^4) :
    μ^2*W^2*Y^2 < 128*L^4*D := by
  have hcost := cycle_diagonal hp ht hl hl' hy hw hc hc' hm
  have hu := mul_le_mul_of_nonneg_left he (show 0≤64*L^4 by positivity)
  linarith only [hb, hu, hcost]

#print axioms square_cs
#print axioms chop
#print axioms cycle_charge
end ChenPrism
