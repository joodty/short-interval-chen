/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTMixed

/-! No rounding terms are estimated separately. The four zero-frequency
contributions cancel before the exact finite phase is retained. -/
namespace ChenOrbitAbel.CRT
open Finset ChenAqUnit ChenAqUnit.Crt
open scoped Classical
set_option maxHeartbeats 680000

lemma target_equation {m p : ℕ} (hm : 0 < m) (hp : p.Coprime m) (N : ℕ) :
    Nat.ModEq m (p*target N p m) N := by
  let _ : NeZero m := ⟨hm.ne'⟩
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_mul,target,ZMod.natCast_zmod_val,←mul_assoc,
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p m).mpr hp),one_mul]

lemma row_phase {m p i N : ℕ} (hm : 0 < m) (hp : p.Coprime m) (hi : p*i ≤ N) :
    row N m (p*i) = hit m (target N p m) i - main m i := by
  have h := target_equation hm hp N
  have he : m∣N-p*i ↔ Nat.ModEq m i (target N p m) := by
    rw [←Nat.modEq_iff_dvd' hi]
    exact ⟨fun u => Nat.ModEq.cancel_left_of_coprime hp.symm (u.trans h.symm),
      fun u => (u.mul_left p).trans h⟩
  have hu : (p*i).Coprime m ↔ i.Coprime m :=
    Nat.coprime_mul_iff_left.trans (and_iff_right hp)
  simp only [row,hit,main,he,hu]

lemma row_empty {m N p i : ℕ} (hN : N.Coprime m) (hp : ¬p.Coprime m) (hi : p*i ≤ N) :
    row N m (p*i) = 0 := by
  rw [Nat.mul_comm p i]
  exact vanish hN hp (by rwa [Nat.mul_comm])

theorem exact_range {N p t m s c k J : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hc : m.Coprime s) (hN : N.Coprime m) (hN' : N.Coprime s)
    (hk : k.Coprime (m*s))
    (hp : ∀ j∈range J, p*(c+k*j) ≤ N) (ht : ∀ j∈range J, t*(c+k*j) ≤ N) :
    (∑ j∈range J, row N m (p*(c+k*j))*row N s (t*(c+k*j))) =
      exactPhase N p t m s c k J := by
  unfold exactPhase
  split
  · rename_i hu
    let u := target N p m
    let v := target N t s
    have he (j : ℕ) (hj : j∈range J) :
        row N m (p*(c+k*j))*row N s (t*(c+k*j)) =
        hit m u (c+k*j)*hit s v (c+k*j) - hit m u (c+k*j)*main s (c+k*j)
          - hit s v (c+k*j)*main m (c+k*j) + main m (c+k*j)*main s (c+k*j) := by
      rw [row_phase hm hu.1 (hp j hj),row_phase hs hu.2 (ht j hj)]
      unfold u v
      ring
    have h' := mixed hs hm hc.symm (show k.Coprime (s*m) by rwa [mul_comm]) c v J
    rw [mul_comm (s:ℝ) (m:ℝ)] at h'
    rw [sum_congr rfl he,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
      ChenOrbitAbel.CRT.joint hm hs hc hk,mixed hm hs hc hk,h',principal hm hs hc hk]
    unfold u v
    ring
  · rename_i hu
    apply sum_eq_zero
    intro j hj
    by_cases ha : p.Coprime m
    · have hb : ¬t.Coprime s := fun hb => hu ⟨ha,hb⟩
      rw [row_empty hN' hb (ht j hj),mul_zero]
    · rw [row_empty hN ha (hp j hj),zero_mul]

#print axioms exact_range
end ChenOrbitAbel.CRT
