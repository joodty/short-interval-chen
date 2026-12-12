/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitEndpoint

/-! Exact CRT phases for the complete set of correction terms on a
range. The shift includes -1 because range J starts at zero. -/
namespace ChenOrbitAbel.CRT
open Finset ChenAqUnit.Crt ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 640000
noncomputable section

def target (N p m : ℕ) := ((p:ZMod m)⁻¹*N).val

def combine (m s u v : ℕ) : ℕ :=
  if h : m.Coprime s then (Nat.chineseRemainder h u v).val else 0

def shift (q c k x : ℕ) := (((k:ZMod q)⁻¹*((c:ZMod q)-x))-1).val

def wave (m s u v c k J : ℕ) : ℝ :=
  oscillation (m*s) (shift (m*s) c k (combine m s u v)) 0 J

def mixedPhase (m s u c k J : ℕ) : ℝ :=
  (∑ d∈s.divisors, (μ d:ℝ)*wave m d u 0 c k J)/s.totient

def exactPhase (N p t m s c k J : ℕ) : ℝ :=
  if p.Coprime m ∧ t.Coprime s then
    wave m s (target N p m) (target N t s) c k J -
    mixedPhase m s (target N p m) c k J -
    mixedPhase s m (target N t s) c k J +
    mixedPhase 1 (m*s) 0 c k J
  else 0

lemma shift_iff {q k : ℕ} (hq : 0 < q) (hk : k.Coprime q) (c u j : ℕ) :
    Nat.ModEq q (c+k*j) u ↔ q∣j+1+shift q c k u := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime k q).mpr hk
  unfold Nat.ModEq shift
  rw [←ZMod.natCast_eq_natCast_iff',←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,
    Nat.cast_add,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,←sub_eq_zero]
  have he : (k:ZMod q)*(j+1+((k:ZMod q)⁻¹*((c:ZMod q)-u)-1)) = (c:ZMod q)+k*j-u := by
    rw [mul_add,mul_sub,←mul_assoc,ZMod.mul_inv_of_unit _ hu]
    ring
  rw [←he]
  conv_lhs => rw [←mul_zero (k:ZMod q)]
  exact hu.mul_right_inj

lemma pair_iff {m s k : ℕ} (hm : 0 < m) (hs : 0 < s) (hc : m.Coprime s)
    (hk : k.Coprime (m*s)) (c u v j : ℕ) :
    (Nat.ModEq m (c+k*j) u ∧ Nat.ModEq s (c+k*j) v) ↔
      m*s∣j+1+shift (m*s) c k (combine m s u v) := by
  unfold combine
  rw [dite_eq_left hc,←shift_iff (Nat.mul_pos hm hs) hk,←Nat.modEq_and_modEq_iff_modEq_mul hc]
  obtain ⟨hx,hy⟩ := (Nat.chineseRemainder hc u v).property
  exact ⟨fun h => ⟨h.1.trans hx.symm,h.2.trans hy.symm⟩,fun h => ⟨h.1.trans hx,h.2.trans hy⟩⟩

lemma joint {m s k : ℕ} (hm : 0 < m) (hs : 0 < s) (hc : m.Coprime s)
    (hk : k.Coprime (m*s)) (c u v J : ℕ) :
    (∑ j∈range J,hit m u (c+k*j)*hit s v (c+k*j)) =
      (J:ℝ)/(m*s) + wave m s u v c k J := by
  let w := shift (m*s) c k (combine m s u v)
  have he : (∑ j∈range J,hit m u (c+k*j)*hit s v (c+k*j)) =
      ∑ j∈Ioc 0 (0+J), if m*s∣j+w then (1:ℝ) else 0 := by
    refine Finset.sum_bij' (fun j _ => j+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      obtain h := mem_range.mp hj
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro j hj
      obtain h := mem_Ioc.mp hj
      exact mem_range.mpr (by omega)
    · intro j _
      omega
    · intro j hj
      obtain h := mem_Ioc.mp hj
      omega
    · intro j _
      have he := pair_iff hm hs hc hk c u v j
      unfold hit w
      by_cases ha : Nat.ModEq m (c+k*j) u <;> by_cases hb : Nat.ModEq s (c+k*j) v <;>
        simp [←he,ha,hb]
  have h := rounded (m*s) w 0 J
  rw [he,←Nat.cast_mul]
  exact (sub_eq_iff_eq_add'.mp h)

#print axioms joint
end
end ChenOrbitAbel.CRT
