/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchBarrierLogs

/-! Comparison of the direct and marked integrals of Aquila §7.2,
both divided by the common positive factor E = 2 exp(gamma).
For D-b ≤ 3a the second contribution has no extra breakpoint. -/
namespace ChenAqBarrier
open Real MeasureTheory
set_option maxHeartbeats 1000000
noncomputable section

def upper (P : ℝ) := max 3 P
def kernel (v : ℝ) := Real.log (v-2)/(v-1)
def directInt (P : ℝ) := ∫ v in (3:ℝ)..upper P, kernel v * Real.log (P/v)
def markInt (P : ℝ) := ∫ v in (3:ℝ)..upper P, kernel v * Real.log (P*(P+1-v)/v)
def arg (D : ℝ) := (D-a)/a
def direct (D : ℝ) :=
  a/D*(Real.log (arg D)+directInt (arg D)) -
  a/(2*D)*(Real.log (b*arg D/(D-b))+markInt (arg D))

lemma kernel_cont (P : ℝ) : ContinuousOn kernel (Set.Icc 3 P) := by
  apply (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) ?_).div
    (continuousOn_id.sub continuousOn_const)
  · intro t ht
    change t-1 ≠ 0
    linarith only [ht.1]
  · intro t ht
    change t-2 ≠ 0
    linarith only [ht.1]

lemma point {P v : ℝ} (hv : v ∈ Set.Icc (3:ℝ) P) :
    2*(kernel v * Real.log (P/v)) ≤ kernel v * Real.log (P*(P+1-v)/v) := by
  have hv0 : 0 < v := by linarith only [hv.1]
  have hp := hv0.trans_le hv.2
  have he : P/v ≤ P+1-v := by
    apply (div_le_iff₀ hv0).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv.2) (show 0 ≤ v-1 by linarith only [hv.1])]
  have hh : P/v*(P/v) ≤ P*(P+1-v)/v := by
    rw [show P*(P+1-v)/v=P/v*(P+1-v) by ring]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have ht := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity)] at ht
  have hk : 0 ≤ kernel v := div_nonneg (Real.log_nonneg (by linarith only [hv.1]))
    (by linarith only [hv.1])
  linarith only [mul_le_mul_of_nonneg_left ht hk]

theorem correction (P : ℝ) : 2*directInt P ≤ markInt P := by
  rcases le_total P 3 with h|h
  · simp [directInt,markInt,upper,max_eq_left h]
  have hp : 0 < P := by linarith
  have hv : ∀ v ∈ Set.Icc (3:ℝ) P, v ≠ 0 := fun v hv => by linarith only [hv.1]
  have hf : ContinuousOn (fun v : ℝ => Real.log (P/v)) (Set.Icc 3 P) := by
    apply Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id hv)
    intro v hh
    exact div_ne_zero hp.ne' (hv v hh)
  have hg : ContinuousOn (fun v : ℝ => Real.log (P*(P+1-v)/v)) (Set.Icc 3 P) := by
    apply Real.continuousOn_log.comp ((continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id)).div continuousOn_id hv)
    intro v hh
    exact div_ne_zero (mul_ne_zero hp.ne' (show P+1-v ≠ 0 by linarith only [hh.2])) (hv v hh)
  unfold directInt markInt upper
  rw [max_eq_right h,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h
    ((continuousOn_const.mul ((kernel_cont P).mul hf)).intervalIntegrable_of_Icc h)
    (((kernel_cont P).mul hg).intervalIntegrable_of_Icc h)
  exact fun _ hv => point hv

lemma arg_logs {D : ℝ} (hl : b < D) :
    2*Real.log (arg D) - Real.log (b*arg D/(D-b)) = Real.log (ratio D) := by
  have ha := a_pos
  have hb := b_pos
  have had := sub_pos.mpr (a_lt_b.trans hl)
  have hbd := sub_pos.mpr hl
  unfold ratio arg
  rw [Real.log_div had.ne' ha.ne',Real.log_div (by positivity) hbd.ne',
    Real.log_mul hb.ne' (by positivity),Real.log_div had.ne' ha.ne',
    Real.log_div (by positivity) (by positivity),
    Real.log_mul had.ne' hbd.ne',Real.log_mul ha.ne' hb.ne']
  ring

theorem direct_le {D : ℝ} (hl : b < D) (hu : D ≤ c) : direct D ≤ 583/10000 := by
  have ha := a_pos
  have hd := b_pos.trans hl
  apply le_trans _ (budget hl hu)
  rw [←arg_logs hl,direct,show a/D=2*(a/(2*D)) by ring]
  linarith only [mul_le_mul_of_nonneg_left (correction (arg D))
    (show 0 ≤ a/(2*D) by positivity)]

#print axioms correction
#print axioms direct_le
end
end ChenAqBarrier
