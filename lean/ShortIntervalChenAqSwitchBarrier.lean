/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchBarrierDirect
import ShortIntervalChenAqSwitchBarrierTail

/-!
A strict obstruction for the unchanged Aquila half-mark score, §7 of
https://hexagonmath.org/pdf/2612.01170v1 . It suffices to charge only
the one-mark triple slice 0.4535 ≤ w ≤ 0.6235. This compares leading
coefficients, without asserting distribution or excluding other sieves.
-/
namespace ChenAqBarrier
open Real MeasureTheory
set_option maxHeartbeats 1200000
noncomputable section

def price (u : ℝ) (d : ℝ → ℝ) (w : ℝ) := 4*u / d (min w (1-w))

def t₀ (w : ℝ) := max a (1-2*w)
def t₁ (w : ℝ) := min ((1-w)/2) (min (1-w-b) b)

theorem inner {w : ℝ} (hw : w ∈ Set.Icc left right) :
    t₀ w = a ∧ t₁ w = 1-w-b ∧ t₀ w ≤ t₁ w := by
  unfold t₀ t₁
  obtain ⟨hl,hu⟩ := hw
  unfold left at hl
  unfold right at hu
  unfold a b
  rw [max_eq_left (by linarith),min_eq_left (show 1-w-567/2000 ≤ 567/2000 by linarith),
    min_eq_right (by linarith)]
  exact ⟨rfl,rfl,by linarith⟩

theorem log_identity {w : ℝ} (hw : w ∈ Set.Icc left right) :
    both w = Real.log (t₁ w*(1-w-t₀ w)/(t₀ w*(1-w-t₁ w))) := by
  obtain ⟨h₀,h₁,_⟩ := inner hw
  rw [h₀,h₁,show 1-w-(1-w-b)=b by ring]
  have ha := a_pos
  have hb := b_pos
  have h₀ : 0 < a+right-w := by linarith only [ha,hw.2]
  have h₁ : 0 < b+right-w := by linarith only [hb,hw.2]
  unfold both line
  rw [←Real.log_mul (by positivity) (by positivity),div_mul_div_comm,
    show a+right-w=1-w-b by unfold a right b; ring,
    show b+right-w=1-w-a by unfold a right b; ring]

/-- The density equals the integrand in (13), including u but divided by E. -/
theorem density_eq {w : ℝ} (hw : w ∈ Set.Icc left right) (u : ℝ) (d : ℝ → ℝ)
    (hd : 0 < d (min w (1-w))) :
    density (price u d) w = u*a/(2*w*(1-w)*d (min w (1-w))) *
      Real.log (t₁ w*(1-w-t₀ w)/(t₀ w*(1-w-t₁ w))) := by
  have hw0 := lt_of_lt_of_le (show 0 < left by norm_num [left]) hw.1
  have hw1 := sub_pos.mpr (lt_of_le_of_lt hw.2 (show right < 1 by norm_num [right]))
  rw [density,price,log_identity hw]
  field_simp
  ring

theorem obstruction {D other : ℝ} {K : ℝ → ℝ}
    (hl : b < D) (hu : D ≤ c) (ho : 0 ≤ other)
    (hi : IntervalIntegrable (density K) volume left right)
    (hk : ∀ w ∈ Set.Icc left right, 43/5 ≤ K w) :
    direct D - tail K - other ≤ -(24/100000) := by
  linarith only [direct_le hl hu,tail_ge hi hk,ho]

theorem anchored {D other : ℝ} {d : ℝ → ℝ}
    (hl : b < D) (hu : D ≤ c) (ho : 0 ≤ other)
    (hi : IntervalIntegrable (density (price (817/1000) d)) volume left right)
    (hd : ∀ w ∈ Set.Icc left right, 0 < d (min w (1-w)) ∧ d (min w (1-w)) ≤ 4487/12000) :
    direct D - tail (price (817/1000) d) - other ≤ -(24/100000) := by
  apply obstruction hl hu ho hi
  intro w hw
  rw [price,le_div_iff₀ (hd w hw).1]
  linarith only [(hd w hw).2]

theorem moving {D other : ℝ} {d : ℝ → ℝ}
    (hl : b < D) (hu : D ≤ c) (ho : 0 ≤ other)
    (hi : IntervalIntegrable (density (price 1 d)) volume left right)
    (hd : ∀ w ∈ Set.Icc left right, 0 < d (min w (1-w)) ∧
      d (min w (1-w)) ≤ 697/800 - 1/2 + 1/19) :
    direct D - tail (price 1 d) - other ≤ -(24/100000) := by
  apply obstruction hl hu ho hi
  intro w hw
  rw [price,le_div_iff₀ (hd w hw).1]
  linarith only [(hd w hw).2]

/-- With the same shorter-cutoff formula, D < a+b already has a negative
budget even if all switched terms are omitted. -/
theorem before_switch {D : ℝ} (hl : b < D) (hu : D < a+b) : direct D < 0 := by
  have ha := a_pos
  have hb := b_pos
  have hd := b_pos.trans hl
  have hr : ratio D < 1 := by
    apply (div_lt_one (mul_pos ha hb)).mpr
    nlinarith only [mul_pos hd (sub_pos.mpr hu)]
  have ht := Real.log_neg (ratio_pos hl) hr
  rw [←arg_logs hl] at ht
  have hpos : 0 < a/(2*D) := by positivity
  rw [direct,show a/D=2*(a/(2*D)) by ring]
  linarith only [mul_neg_of_pos_of_neg hpos ht,
    mul_le_mul_of_nonneg_left (correction (arg D)) hpos.le]

theorem moving_at_current_level : direct (37124/100000) < 0 :=
  before_switch (by norm_num [b]) (by norm_num [a,b])

#print axioms density_eq
#print axioms obstruction
#print axioms anchored
#print axioms moving
#print axioms before_switch
end
end ChenAqBarrier
