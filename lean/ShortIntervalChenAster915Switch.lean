/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenAster.NewSwitch
set_option maxHeartbeats 2000000
variable {ζ α d D y : ℝ}

/-- Choose the displacement once for the entire range of e. The positive
branch of the maximum compensates for a short final correlation sum. -/
theorem short (hz : 0 ≤ ζ) (hal : 1/3-1/1000000 ≤ α) (hau : α ≤ 1/2)
    (hdl : (1-2*ζ)/2-1/100000 ≤ d) (hdu : d ≤ D)
    (hyl : d-(α-ζ)+4/100000 ≤ y) (hyu : y ≤ D-(α-ζ)+4/100000)
    (h₁ : D+16/100000 ≤ (3*α-2*ζ+4*(1-2*ζ))/10)
    (h₂ : D+16/100000 ≤ (2*α+8*(1-2*ζ))/17)
    (h₃ : D+16/100000 ≤ (5*α-3*ζ+12*(1-2*ζ))/27)
    (h₄ : D+16/100000 ≤ 8*(1-2*ζ)/15)
    (h₅ : D+16/100000 ≤ 1-ζ-α) :
    3/100000 ≤ y ∧ d-y ≤ α-ζ-4/100000 ∧
    ∃ v ∈ Set.Icc (0:ℝ) ζ, ∀ e : ℝ, 0 ≤ e →
      let E := d+y-(1-α-ζ)-e
      E+1/100000 ≤ y ∧
      4*E+1/100000 ≤ α-2*y-v ∧
      8*E+1/100000 ≤ d-e ∧
      8*E+1/100000 ≤ 2*α-ζ-d+e+v ∧
      1/100000 ≤ α-2*y-v := by
  let t := 17*D-2*α+ζ-8*(1-2*ζ)+5/10000
  have ht : t ≤ ζ := by unfold t; linarith only [h₂]
  refine ⟨by linarith only [hau,hdl,hyl],by linarith only [hyl],
    max 0 t,⟨le_max_left _ _,max_le hz ht⟩,?_⟩
  intro e he
  dsimp only
  refine ⟨by linarith only [hdu,h₅,he],?_,by linarith only [hdu,hyu,h₄,he],?_,?_⟩
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    exact max_le (by linarith only [hdu,hyu,h₁,he])
      (by unfold t; linarith only [hdu,hyu,h₃,he])
  · have h := le_max_right (0:ℝ) t
    unfold t at h ⊢
    linarith only [h,hdu,hyu,he]
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    exact max_le (by linarith only [hal,hyu,h₁])
      (by unfold t; linarith only [hau,hyu,h₁])

/-- The long branch has room in both completion costs. -/
theorem long (_hz : 0 ≤ ζ) (hzu : ζ ≤ 85501/1000000)
    (_hal : 1/3-1/1000000 ≤ α) (hau : α ≤ 1/2)
    (hdl : (1-2*ζ)/2-1/100000 ≤ d) (hdu : d ≤ D)
    (hyl : d-(α-ζ)+4/100000 ≤ y) (hyu : y ≤ D-(α-ζ)+4/100000)
    (hD : D+16/100000 ≤ (4*(1-2*ζ)+5*(α-ζ))/12) :
    3/100000 ≤ y ∧ d-y ≤ α-ζ-4/100000 ∧
    (7*d+5*y-4*(1-2*ζ))/2 ≤ -(1/100000) ∧
    3/2*d+1/2*y-(1-2*ζ) ≤ -(1/100000) := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

#print axioms short
#print axioms long
end ChenAster.NewSwitch
