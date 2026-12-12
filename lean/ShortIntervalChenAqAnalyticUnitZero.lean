/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitRoot
import ShortIntervalChenAqAnalyticUnitCorrelate
import ShortIntervalChenAqAnalyticUnitProgression

/-! The exact common-conductor term in a period of two centered rows.
For g = gcd(m,s) this is a unit-residue indicator at g minus 1/φ(g). -/
namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 680000

theorem period {m s N p t k c B : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hp : p.Coprime m) (ht : t.Coprime s)
    (hN : N.Coprime m) (hN' : N.Coprime s) (hk : k.Coprime (Nat.lcm m s))
    (h₁ : p*(c+k*(B+Nat.lcm m s)) ≤ N)
    (h₂ : t*(c+k*(B+Nat.lcm m s)) ≤ N) :
    (∑ j∈Ioc B (B+Nat.lcm m s), row N m (p*(c+k*j))*row N s (t*(c+k*j))) =
      (if Nat.ModEq (Nat.gcd m s) p t then 1 else 0) - 1/((Nat.gcd m s).totient:ℝ) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero s := ⟨hs.ne'⟩
  let _ : NeZero (Nat.lcm m s) := ⟨(Nat.lcm_pos hm hs).ne'⟩
  have hq : Nat.lcm m s ∣ m*s := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have he (j : ℕ) (hj : j∈Ioc B (B+Nat.lcm m s)) : p*(c+k*j) ≤ N ∧ t*(c+k*j) ≤ N := by
    have h := Nat.add_le_add_left (Nat.mul_le_mul_left k (mem_Ioc.mp hj).2) c
    exact ⟨(Nat.mul_le_mul_left p h).trans h₁,(Nat.mul_le_mul_left t h).trans h₂⟩
  apply Eq.trans _ ((correlate (root hp hN) (root ht hN')).trans (by
    simp only [compatible hp ht hN hN']))
  apply progression (B:=B) (c:=c) hk
  · intro j hj h
    obtain ⟨ha,hb⟩ := he j hj
    by_cases hi : (c+k*j).Coprime m
    · have hi' : ¬(c+k*j).Coprime s := fun h' => h ((hi.mul_right h').coprime_dvd_right hq)
      rw [vanish hN' hi' hb,mul_zero]
    · rw [vanish hN hi ha,zero_mul]
  · intro j hj hi
    obtain ⟨ha,hb⟩ := he j hj
    rw [row_unit (Nat.dvd_lcm_left m s) hp hN hi ha,
      row_unit (Nat.dvd_lcm_right m s) ht hN' hi hb]
    rfl

#print axioms period
end ChenAqUnit.Crt
