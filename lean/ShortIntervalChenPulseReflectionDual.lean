/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenHourPairsScale

/-!
Scalar low- and high-frequency envelopes for PulseReflectionDual (V1)-(V9).
The cusp inversion and spectral estimates remain analytic inputs.
-/
namespace ChenPulse.ReflectionDual
set_option maxHeartbeats 800000
variable {K Q B z l ξ γ κ δ : ℝ}

noncomputable def reflection (K Q B : ℝ) : ℝ :=
  min Q (B+max K (7/64*(Q-B)))

noncomputable def direct (K Q B : ℝ) : ℝ :=
  min Q (B+K+7/64*max 0 (Q-B-2*K))

noncomputable def raw (Q B z l γ κ : ℝ) : ℝ :=
  min (Q-γ-z-l) (κ+B+γ+l-z)

lemma high (hz : 0 ≤ z) (hl : 0 ≤ l) (hg : 0 ≤ γ)
    (hh : κ+l-z ≤ K) :
    raw Q B z l γ κ ≤ min Q (B+K) + γ := by
  unfold raw
  rcases min_choice Q (B+K) with h|h <;> rw [h]
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

lemma high_reflect (hz : 0 ≤ z) (hl : 0 ≤ l) (hg : 0 ≤ γ)
    (hh : κ+l-z ≤ K) :
    raw Q B z l γ κ ≤ reflection K Q B + γ := by
  refine le_trans (high hz hl hg hh) ?_
  exact add_le_add_left (min_le_min le_rfl (by linarith [le_max_left K (7/64*(Q-B))])) _

lemma high_direct (hz : 0 ≤ z) (hl : 0 ≤ l) (hg : 0 ≤ γ)
    (hh : κ+l-z ≤ K) :
    raw Q B z l γ κ ≤ direct K Q B + γ := by
  refine le_trans (high hz hl hg hh) ?_
  exact add_le_add_left (min_le_min le_rfl (by linarith [le_max_left (0:ℝ) (Q-B-2*K)])) _

lemma low_reflect (hz : ξ ≤ z) (hξ : 0 ≤ ξ) (hv : 2*ξ ≤ z+l) (hg : 0 ≤ γ) :
    raw Q B z l γ 0 - (1-2*(7/64))*(z+l-2*ξ) ≤ reflection K Q B + γ := by
  have h1 : raw Q B z l γ 0 ≤ Q-γ-z-l := min_le_left _ _
  have h2 : raw Q B z l γ 0 ≤ 0+B+γ+l-z := min_le_right _ _
  unfold reflection
  rcases min_choice Q (B+max K (7/64*(Q-B))) with h|h <;> rw [h]
  · linarith
  · linarith [le_max_right K (7/64*(Q-B))]

lemma low_direct (hz : 0 ≤ z) (hξ : 0 ≤ ξ) (hK : 2*ξ ≤ K)
    (hv : 2*ξ ≤ z+l) (hg : 0 ≤ γ) :
    raw Q B z l γ 0 - (1-2*(7/64))*(z+l-2*ξ) ≤ direct K Q B + γ := by
  have h1 : raw Q B z l γ 0 ≤ Q-γ-z-l := min_le_left _ _
  have h2 : raw Q B z l γ 0 ≤ 0+B+γ+l-z := min_le_right _ _
  unfold direct
  rcases min_choice Q (B+K+7/64*max 0 (Q-B-2*K)) with h|h <;> rw [h]
  · linarith
  · linarith [le_max_right (0:ℝ) (Q-B-2*K)]

lemma absorb {g W ω : ℝ} (hg : 0 ≤ γ) (hu : 0 ≤ g) (ho : ω ≤ γ+g)
    (hW : W ≤ B+γ) :
    -2*γ-g+ω/2+max K (W-δ)/2 ≤ max K (B-δ)/2 := by
  rcases max_choice K (W-δ) with h|h <;> rw [h]
  · linarith [le_max_left K (B-δ)]
  · linarith [le_max_right K (B-δ)]

lemma example_reflection :
    let K : ℝ := 13/100
    let y : ℝ := 12004/100000
    let Q := 3*y
    let base := Q-1/2-(y-10004/100000)/2+max K (1/2-Q)/2
    base + max K (Q-14/100)/2 = 3012/100000 ∧
    base + max K (reflection K Q y-14/100)/2 = -(1494/100000) := by
  norm_num [reflection,max_def,min_def]

#print axioms high_reflect
#print axioms high_direct
#print axioms low_reflect
#print axioms low_direct
#print axioms absorb
#print axioms example_reflection
end ChenPulse.ReflectionDual
