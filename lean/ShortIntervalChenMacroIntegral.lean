/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenMacroQuadrature

namespace ChenMacroQuadrature
open Finset Real MeasureTheory
open scoped ENNReal

private def lengthJ (i : ℕ) := (600-i)/2+1-i
private noncomputable def unitMass : ℝ≥0∞ := ENNReal.ofReal ((1:ℝ)/10^12)
noncomputable def square (i j : ℕ) : Set (ℝ×ℝ) :=
  Set.Ico ((i:ℝ)/600) (((i:ℝ)+1)/600) ×ˢ Set.Ico ((j:ℝ)/600) (((j:ℝ)+1)/600)

private theorem measurable_square (i j : ℕ) : MeasurableSet (square i j) :=
  measurableSet_Ico.prod measurableSet_Ico

private noncomputable def cell (i j : ℕ) : ℝ×ℝ → ℝ≥0∞ :=
  (square i j).indicator (fun _ => ((ticket i j:ℕ):ℝ≥0∞)*ENNReal.ofReal ((600:ℝ)^2/10^12))

private theorem measurable_cell (i j : ℕ) : Measurable (cell i j) :=
  measurable_const.indicator (measurable_square i j)

private noncomputable def strip (i : ℕ) (p : ℝ×ℝ) : ℝ≥0∞ :=
  ∑ k∈range (lengthJ i), cell i (i+k) p

private theorem strip_measurable (i : ℕ) : Measurable (strip i) :=
  Finset.measurable_fun_sum _ (fun k _ => measurable_cell i (i+k))

private theorem cell_integral (i j : ℕ) :
    ∫⁻ p, cell i j p ∂(volume.prod volume) = (ticket i j:ℝ≥0∞)*unitMass := by
  rw [cell, lintegral_indicator_const (measurable_square ..)]
  rw [square, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have h (v : ℝ) : (v+1)/600-v/600 = 1/600 := by ring
  rw [h,h,mul_assoc,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/600),
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤600^2/10^12)]
  norm_num [unitMass]

private theorem rowAux_sum (i n : ℕ) : rowAux i n = ∑ k∈range n,ticket i (i+k) := by
  induction n with
  | zero => simp [rowAux]
  | succ n ih => simp [rowAux,ih,sum_range_succ]

private theorem table_sum (n : ℕ) : table n = ∑ k∈range n,row (74+k) := by
  induction n with
  | zero => simp [table]
  | succ n ih => simp [table,ih,sum_range_succ]

private theorem strip_integral (i : ℕ) :
    ∫⁻ p, strip i p ∂(volume.prod volume) = (row i:ℝ≥0∞)*unitMass := by
  unfold strip
  rw [lintegral_finsetSum _ (fun k _ => measurable_cell i (i+k))]
  simp_rw [cell_integral]
  rw [←sum_mul,row,rowAux_sum,Nat.cast_sum]
  rfl

/-- Generic quadrature on the ordered mesh. The integrand may be extended
by zero outside its support; no regularity assumption is needed for the upper bound. -/
theorem mesh_integral_upper (K : ℝ×ℝ → ℝ≥0∞)
    (hK : ∀ p, K p=0 ∨ ∃ i j : ℕ, 74 ≤ i ∧ i ≤ 200 ∧ i ≤ j ∧ j ≤ (600-i)/2 ∧
      p ∈ square i j ∧ K p ≤ (ticket i j:ℝ≥0∞)*ENNReal.ofReal ((600:ℝ)^2/10^12)) :
    ∫⁻ p,K p ∂(volume.prod volume) ≤
      ENNReal.ofReal ((507986864446:ℝ)/10^12) := by
  have hpoint (p : ℝ×ℝ) : K p ≤ ∑ l∈range 127, strip (74+l) p := by
    rcases hK p with h | ⟨i,j,hi,hi',hj,hj',hp,hw⟩
    · rw [h]; exact zero_le
    have him : i-74 ∈ range 127 := mem_range.mpr (by omega)
    have hjm : j-i ∈ range (lengthJ i) := by
      apply mem_range.mpr; unfold lengthJ; omega
    have hl := single_le_sum (f:=fun l => strip (74+l) p) (fun _ _ => zero_le) him
    rw [show 74+(i-74)=i by omega] at hl
    have hb := single_le_sum (f:=fun k => cell i (i+k) p) (fun _ _ => zero_le) hjm
    rw [show i+(j-i)=j by omega] at hb
    have hc : cell i j p = _ := Set.indicator_of_mem hp _
    exact hw.trans (hc ▸ hb.trans hl)
  calc
    _ ≤ _ := lintegral_mono hpoint
    _ = ∑ l∈range 127,(row (74+l):ℝ≥0∞)*unitMass := by
      rw [lintegral_finsetSum _ (fun l _ => strip_measurable (74+l))]
      simp_rw [strip_integral]
    _ = _ := by
      rw [←sum_mul, ←Nat.cast_sum, ←table_sum,table_exact]
      unfold unitMass
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      norm_num

end ChenMacroQuadrature

#print axioms ChenMacroQuadrature.mesh_integral_upper
