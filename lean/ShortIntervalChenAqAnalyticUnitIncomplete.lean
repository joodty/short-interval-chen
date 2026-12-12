/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitSmallTerms

/-! Eliminate the two unit restrictions. Only one translated residue class
modulo m*s retains an unscaled unit rounding error. -/
namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 700000

lemma joint_shift {m s k : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hc : m.Coprime s) (hk : k.Coprime (m*s)) (c u v : ℕ) :
    ∃ w : ℕ, ∀ j : ℕ, hit m u (c+k*j)*hit s v (c+k*j) =
      if m*s∣j+w then (1:ℝ) else 0 := by
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder hc u v
  obtain ⟨w,hw⟩ := position (Nat.mul_pos hm hs) hk c x
  refine ⟨w,?_⟩
  intro j
  have he : (Nat.ModEq m (c+k*j) u ∧ Nat.ModEq s (c+k*j) v) ↔ m*s∣j+w := by
    rw [←hw,←Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨fun h => ⟨h.1.trans hx.symm,h.2.trans hy.symm⟩,fun h => ⟨h.1.trans hx,h.2.trans hy⟩⟩
  unfold hit
  by_cases ha : Nat.ModEq m (c+k*j) u <;> by_cases hb : Nat.ModEq s (c+k*j) v <;>
    simp [←he,ha,hb]

lemma assemble {A B C J T E F G : ℝ} (ha : |A-T| ≤ E) (hb : |B-T| ≤ F)
    (hc : |C-T| ≤ G) : |J-A-B+C - (J-T)| ≤ E + F + G := by
  rw [show J-A-B+C - (J-T) = (C-T)-((A-T)+(B-T)) by ring]
  exact (abs_sub _ _).trans ((add_le_add hc ((abs_add_le _ _).trans
    (add_le_add ha hb))).trans_eq (by ring))

theorem incomplete {m s N p t k c : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hc : m.Coprime s)
    (hp : p.Coprime m) (ht : t.Coprime s)
    (hN : N.Coprime m) (hN' : N.Coprime s) (hk : k.Coprime (m*s)) :
    ∃ w : ℕ, ∀ B L : ℕ, p*(c+k*(B+L)) ≤ N → t*(c+k*(B+L)) ≤ N →
    |(∑ j∈Ioc B (B+L), row N m (p*(c+k*j))*row N s (t*(c+k*j))) -
      ((∑ j∈Ioc B (B+L), if m*s∣j+w then (1:ℝ) else 0) - (L:ℝ)/(m*s))| ≤
      price s + price m + price (m*s) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero s := ⟨hs.ne'⟩
  let u := repr (root hp hN)
  let v := repr (root ht hN')
  obtain ⟨w,hw⟩ := joint_shift hm hs hc hk c u v
  refine ⟨w,?_⟩
  intro B L h₁ h₂
  have he (j : ℕ) (hj : j∈Ioc B (B+L)) :
      row N m (p*(c+k*j))*row N s (t*(c+k*j)) =
        (if m*s∣j+w then (1:ℝ) else 0) - hit m u (c+k*j)*main s (c+k*j)
          - hit s v (c+k*j)*main m (c+k*j) + main m (c+k*j)*main s (c+k*j) := by
    have h := Nat.add_le_add_left (Nat.mul_le_mul_left k (mem_Ioc.mp hj).2) c
    rw [row_target hp hN ((Nat.mul_le_mul_left p h).trans h₁),
      row_target ht hN' ((Nat.mul_le_mul_left t h).trans h₂),←hw]
    unfold u v
    ring
  have h' := mixed_error hs hm hc.symm (show k.Coprime (s*m) by rwa [mul_comm]) c v B L
  rw [mul_comm (s:ℝ) (m:ℝ)] at h'
  rw [sum_congr rfl he,sum_add_distrib,sum_sub_distrib,sum_sub_distrib]
  exact assemble (mixed_error hm hs hc hk c u B L) h' (main_error hm hs hc hk c B L)

#print axioms incomplete
end ChenAqUnit.Crt
