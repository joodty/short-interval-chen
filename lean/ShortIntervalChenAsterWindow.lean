/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Exact exponent bookkeeping for the two-variable completion in the
dispersion argument. This is a numerical feasibility test only. -/
namespace ChenAster.Window
open Real
variable {a b d y m l x t : ℝ}

/-- The length of the frequency list is O(N^(x+2*y-m+ε)), also when that
exponent is negative. In that case the nonzero list eventually vanishes. -/
noncomputable def cost (m l x y : ℝ) :=
  2*(x+2*y-m)+2*max 0 (x+2*y-l)-x/2-2*y

def feasible (m l d y : ℝ) : Prop :=
  0<y ∧ y<d ∧ d-y < min m l ∧ cost m l (d-y) y < 0

lemma cost_down (m l x y : ℝ) (ht : 0≤t) :
    cost m l (x-t) y + 3*t/2 ≤ cost m l x y := by
  have h := max_le_max (le_refl (0:ℝ))
    (show x-t+2*y-l ≤ x+2*y-l by linarith)
  unfold cost
  linarith only [h]

lemma all_divisors (h : feasible m l d y) (ht : 0≤t) :
    d-y-t<l ∧ d-y-t < m ∧ cost m l (d-y-t) y<0 := by
  obtain ⟨_,_,h',hc⟩ := h
  have := lt_min_iff.mp h'
  exact ⟨by linarith,by linarith,by linarith [cost_down m l (d-y) y ht]⟩

lemma crossing (hh : m+l≤2*d) (hm : d-y < min m l) :
    cost m l (d-y) y = (7*d+5*y-4*(m+l))/2 := by
  have hv := (lt_min_iff.mp hm).1
  rw [cost,max_eq_right (by linarith : 0≤d-y+2*y-l)]
  ring

theorem criterion (hh : m+l≤2*d) :
    feasible m l d y ↔ 0<y ∧ y<d ∧ d-min m l<y ∧ 7*d+5*y<4*(m+l) := by
  constructor
  · rintro ⟨hp,hu,hm,hc⟩
    rw [crossing hh hm] at hc
    exact ⟨hp,hu,by linarith,by linarith⟩
  rintro ⟨hp,hu,hm,hc⟩
  have h : d-y < min m l := by linarith
  exact ⟨hp,hu,h,by rw [crossing hh h];linarith⟩

theorem exists_factor (ha : 0<a) (hab : a≤b) (hh : a+b≤2*d) :
    (∃ y, feasible a b d y) ↔ 12*d<9*a+4*b := by
  simp only [criterion hh,min_eq_left hab]
  constructor
  · rintro ⟨y,_,_,hy,hc⟩
    linarith
  intro hu
  obtain ⟨y,hl,hm⟩ := exists_between (show d-a < min d ((4*(a+b)-7*d)/5) from
    lt_min (by linarith) (by linarith))
  obtain ⟨hy,hc⟩ := lt_min_iff.mp hm
  exact ⟨y,by linarith,hy,hl,by linarith⟩

theorem balanced (ha : 0<a) (hh : a≤d) :
    (∃ y, feasible a a d y) ↔ d<13*a/12 := by
  rw [exists_factor ha le_rfl (by linarith)]
  constructor <;> intro <;> linarith

theorem origin (hd : 817/2000≤d) :
    (∃ y, feasible (817/2000) (817/2000) d y) ↔ d<10621/24000 := by
  rw [balanced (by norm_num) hd]
  norm_num

theorem moving (hd : 297/800≤d) :
    (∃ y, feasible (297/800) (297/800) d y) ↔ d<1287/3200 := by
  rw [balanced (by norm_num) hd]
  norm_num

theorem counterexample_family (hab : a+b=817/1000) (ha : 37/100 < a) (hb : 37/100 < b) :
    feasible a b (425/1000) (55/1000) := by
  rw [criterion (by linarith)]
  have hm := lt_min ha hb
  exact ⟨by norm_num,by norm_num,by linarith,by linarith⟩

theorem marker_gap (h : y=89/1000 ∨ y=231/1000 ∨ 178/1000≤y) :
    ¬feasible (817/2000) (817/2000) (409/1000) y := by
  rw [criterion (by norm_num)]
  rintro ⟨_,_,_,hh⟩
  rcases h with h|h|h <;> linarith

#print axioms all_divisors
#print axioms criterion
#print axioms exists_factor
#print axioms origin
#print axioms moving
#print axioms counterexample_family
#print axioms marker_gap
end ChenAster.Window
