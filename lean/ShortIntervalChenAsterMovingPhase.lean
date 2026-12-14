/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterMovingSplit

/-! The three stationary phase terms after shifting the common Mellin
variable, including the extra short-completion error on the diagonal. -/
namespace ChenAster.Moving
set_option maxHeartbeats 1200000
variable {h d σ₀ u v w t : ℝ}

noncomputable def loss (d h σ₀ t : ℝ) := 2*d-h+σ₀+5*t/2

theorem small_band (hd : d≤3717/10000) (ht : t≤4/100)
    (hl : t+8712/10000≤h)
    (hs : 2*σ₀≤3*τ h-h) :
    loss d h σ₀ t ≤ -(1/100) := by
  unfold τ at hs
  unfold loss
  linarith

theorem large_band (hd : d≤3717/10000) (hn : 3715/10000≤d)
    (hh : h≤100001/100000) (ht : 4/100<t)
    (hl : t+8712/10000≤h) (hs : 2*σ₀≤3*τ h-h)
    (hz : 0≤σ₀) (hu : u≤v) (hv : v≤w) (hw : w+σ₀≤τ h) (he : u+v+w+σ₀=h) :
    let U:=d+t-u
    let B:=2*(d+t)-v-w
    let V:=1/50
    let E:=loss d h σ₀ t
    35/1000≤d+t-w ∧ E+7/1000 ≤ (U+σ₀+V)/2 ∧
    E+9/1000 ≤ d/4+t/2-V ∧ E+11/1000 ≤ B/2-d/4+t/2-V ∧
    E+1/10 ≤ (U+σ₀+V+B)/2-d/4 := by
  unfold τ at hs hw
  dsimp only [loss]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms small_band
#print axioms large_band
end ChenAster.Moving
