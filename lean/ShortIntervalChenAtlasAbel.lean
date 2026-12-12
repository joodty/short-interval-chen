/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticSawBase

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

lemma unit_e (x : ℝ) : ‖e x‖=1 := Complex.norm_exp_ofReal_mul_I _

lemma e_add (x y : ℝ) : e (x+y) = e x*e y := by
  unfold e
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

lemma lip_e (x y : ℝ) : ‖e x-e y‖ ≤ 16*|x-y| := by
  let z : ℂ := ((2*Real.pi*(x-y):ℝ):ℂ)*Complex.I
  have hz : ‖z‖ ≤ 8*|x-y| := by
    rw [show z=((2*Real.pi*(x-y):ℝ):ℂ)*Complex.I from rfl,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)
  have hu : ‖e (x-y)-1‖ ≤ 2*‖z‖ := by
    by_cases h : ‖z‖≤1
    · exact Complex.norm_exp_sub_one_le h
    · apply (norm_sub_le _ _).trans
      rw [unit_e,norm_one]
      linarith
  have he : e x-e y = (e (x-y)-1)*e y := by
    rw [sub_mul,one_mul,←e_add,sub_add_cancel]
  rw [he,norm_mul,unit_e,mul_one]
  linarith

theorem abel (f w : ℕ→ℂ) (n : ℕ) (B D : ℝ) (hb : 0≤B) (hd : 0≤D)
    (hf : ∀ j≤n, ‖∑ i∈range j, f i‖ ≤ B)
    (hw : ∀ j<n, ‖w (j+1)-w j‖ ≤ D) (hu : ‖w n‖≤1) :
    ‖∑ i∈range n, f i*w i‖ ≤ (1+n*D)*B := by
  let S (j : ℕ) := ∑ i∈range j, f i
  have he (j : ℕ) : (∑ i∈range j,f i*w i) = S j*w j -
      ∑ i∈range j, S (i+1)*(w (i+1)-w i) := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [sum_range_succ,ih,sum_range_succ (fun i => S (i+1)*(w (i+1)-w i))]
      rw [show S (j+1)=S j+f j from sum_range_succ _ _]
      ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have ha := mul_le_mul (hf n le_rfl) hu (norm_nonneg _) hb
  have hh : ‖∑ i∈range n,S (i+1)*(w (i+1)-w i)‖ ≤ ∑ _i∈range n,B*D := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    rw [norm_mul]
    exact mul_le_mul (hf _ h) (hw i h) (norm_nonneg _) hb
  exact (add_le_add ha hh).trans_eq (by rw [sum_const,nsmul_eq_mul,card_range];ring)

#print axioms lip_e
#print axioms abel
end ChenAtlasWeil
