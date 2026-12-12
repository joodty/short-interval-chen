/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchBarrierLogs

/-! The isolated one-mark triple tail with largest prime exponent
in [0.4535,0.6235]. All quantities are normalized by E = 2 exp(gamma).
The pointwise price K is 4u/d at the reflected level d. -/
namespace ChenAqBarrier
open Real MeasureTheory
set_option maxHeartbeats 1200000
noncomputable section

def line (d w : ℝ) := Real.log ((d+right-w)/d)
def both (w : ℝ) := line a w + line b w
def density (K : ℝ → ℝ) (w : ℝ) := (a/8)*both w*K w/(w*(1-w))
def tail (K : ℝ → ℝ) := ∫ w in left..right, density K w

lemma line_nonneg {d w : ℝ} (hd : 0 < d) (hw : w ∈ Set.Icc left right) :
    0 ≤ line d w := by
  apply Real.log_nonneg
  exact (one_le_div hd).mpr (by linarith only [hw.2])

lemma line_cont {d : ℝ} (hd : 0 < d) : ContinuousOn (line d) (Set.Icc left right) := by
  apply Real.continuousOn_log.comp ((continuousOn_const.sub continuousOn_id).div_const d)
  intro w hw
  exact div_ne_zero (show d+right-w ≠ 0 by linarith only [hd,hw.2]) hd.ne'

lemma line_area {d : ℝ} (hd : 0 < d) :
    (∫ w in left..right, line d w) = (d+width)*Real.log ((d+width)/d)-width := by
  let F := fun w => (d+right-w)*(1-line d w)
  have h : ∀ w ∈ Set.uIcc left right, HasDerivAt F (line d w) w := by
    intro w hw
    rw [Set.uIcc_of_le lr] at hw
    have hu : 0 < d+right-w := by linarith only [hd,hw.2]
    have hc := (hasDerivAt_id' w).const_sub (d+right)
    have hh := hc.mul ((((hc.div_const d).log (div_pos hu hd).ne')).const_sub 1)
    convert hh using 1
    · rfl
    · dsimp [line]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((line_cont hd).intervalIntegrable_of_Icc lr)]
  dsimp only [F,line]
  rw [add_sub_cancel_right,div_self hd.ne',Real.log_one,
    show d+right-left=d+width by unfold right left width;ring]
  ring

lemma both_area : 1464/10000 ≤ ∫ w in left..right, both w := by
  unfold both
  rw [intervalIntegral.integral_add ((line_cont a_pos).intervalIntegrable_of_Icc lr)
    ((line_cont b_pos).intervalIntegrable_of_Icc lr),line_area a_pos,line_area b_pos]
  linarith only [area]

lemma density_ge {K : ℝ → ℝ} {w : ℝ} (hw : w ∈ Set.Icc left right)
    (hk : 43/5 ≤ K w) : (43/10*a)*both w ≤ density K w := by
  have hw0 := lt_of_lt_of_le (show 0 < left by norm_num [left]) hw.1
  have hw1 := lt_of_le_of_lt hw.2 (show right < 1 by norm_num [right])
  have hb : 0 ≤ both w := add_nonneg (line_nonneg a_pos hw) (line_nonneg b_pos hw)
  have ha := a_pos
  have hwq : w*(1-w) ≤ 1/4 := by nlinarith only [sq_nonneg (w-1/2)]
  unfold density
  rw [le_div_iff₀ (mul_pos hw0 (sub_pos.mpr hw1))]
  calc
    _ ≤ 43/10*a*both w*(1/4) := mul_le_mul_of_nonneg_left hwq (by positivity)
    _ = (a/8)*both w*(43/5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)

theorem tail_ge {K : ℝ → ℝ} (hi : IntervalIntegrable (density K) volume left right)
    (hk : ∀ w ∈ Set.Icc left right, 43/5 ≤ K w) : 5854/100000 ≤ tail K := by
  have ha := a_pos
  have he : ContinuousOn (fun w => (43/10*a)*both w) (Set.Icc left right) :=
    continuousOn_const.mul ((line_cont a_pos).add (line_cont b_pos))
  apply le_trans _ (intervalIntegral.integral_mono_on lr (he.intervalIntegrable_of_Icc lr)
    hi (fun w hw => density_ge hw (hk w hw)))
  rw [intervalIntegral.integral_const_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left both_area (show 0 ≤ 43/10*a by positivity))
  norm_num [a]

#print axioms line_area
#print axioms both_area
#print axioms tail_ge
end
end ChenAqBarrier
