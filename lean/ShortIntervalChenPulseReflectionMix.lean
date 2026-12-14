/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenHourPairsScale

/-!
Multiprime reflection: the three-box fourth-moment inequality, including
a variable conductor level depending on the minimum group length.
This is a scalar implication, not a proof of a prime distribution estimate.
-/
namespace ChenPulse.Reflection
open ChenHour.PairsScale
set_option maxHeartbeats 900000
variable {x y z d h s e a X M L : ℝ}

def boxes (a x y z : ℝ) : Prop :=
  0≤a ∧ a≤x ∧ a≤y ∧ a≤z ∧ x≤46/68 ∧ y≤46/68 ∧ z≤46/68 ∧ x+y+z=1

lemma envelopes (hs : boxes a x y z) {b : ℝ}
    (h₀ : 1-h-2*d ≤ b) (h₁ : 1-2*h+46/68 ≤ b)
    (h₂ : 2-3*h+2*d-a ≤ b) (h₃ : 2-4*h+4*d ≤ b) :
    expense h d x y z ≤ b := by
  obtain ⟨_,hx,hy,hz,kx,ky,kz,hval⟩ := hs
  unfold expense
  rcases max_choice (0:ℝ) (2*d-h+x) with hx'|hx' <;>
    rcases max_choice (0:ℝ) (2*d-h+y) with hy'|hy' <;>
      rcases max_choice (0:ℝ) (2*d-h+z) with hz'|hz' <;>
        rw [hx',hy',hz'] <;> linarith

lemma cap (hs : boxes a x y z) (he : 22/1000≤e)
    (hs₂ : s≤2255/10000+e+a/2) (hs₃ : s≤317/1000+e/2) (hu : s≤3757/10000)
    (hh : 817/1000≤h) (hl : 1/10≤d)
    (hd : d≤ s/(817/1000)*(2*h-817/1000)) :
    expense h d x y z ≤ 2*e ∧ expense h d x y z ≤ d-5/100 := by
  have h' : d≤ s+(h-817/1000) := by
    nlinarith only [hd,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh),hh]
  have ha := hs.1
  constructor <;> apply envelopes hs <;> linarith

def selected (a s : ℝ) : Prop :=
  (a=4/68 ∧ s=356900/1000000) ∨
  (a=5/68 ∧ s=364250/1000000) ∨
  (a=6/68 ∧ s=368000/1000000)

theorem checked (hs : boxes a x y z) (ha : selected a s) (hh : 817/1000≤h) (hl : 1/10≤d)
    (hd : d≤ s/(817/1000)*(2*h-817/1000)) :
    expense h d x y z ≤ 2*(102/1000) ∧ expense h d x y z ≤ d-5/100 := by
  apply cap hs (by norm_num) _ _ _ hh hl hd
  all_goals rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num

theorem mix_count (hs : boxes a x y z) (ha : selected a s) (hh : 817/1000≤h) (hl : 1/10≤d)
    (hd : d≤ s/(817/1000)*(2*h-817/1000))
    (hX : 1≤X) (hL : 1≤L) (hsmall : 2*L≤X^(5/100:ℝ))
    (h : M^2 ≤ L*X^(expense h d x y z)*(1+M^2/X^d)) :
    M ≤ 2*L*X^(102/1000:ℝ) := by
  obtain ⟨h₁,h₂⟩ := checked hs ha hh hl hd
  exact global_count hX hL hsmall h₁ h₂ h

#print axioms envelopes
#print axioms cap
#print axioms checked
#print axioms mix_count
end ChenPulse.Reflection
