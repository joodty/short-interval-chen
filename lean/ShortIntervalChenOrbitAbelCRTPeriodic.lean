/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTTones
import ShortIntervalChenOrbitAbelCRTSignal

namespace ChenOrbitAbel.CRT
open Finset
open scoped Classical
set_option maxHeartbeats 720000
noncomputable section
variable {m s k N p t c J : ℕ} [NeZero m] [NeZero s]

lemma signal_pair (hp : p.Coprime m) (ht : t.Coprime s) (i : ℕ) :
    signal (target N p m:ZMod m) i * signal (target N t s:ZMod s) i = ((m:ℂ)*s)⁻¹ *
      ∑ h∈active m, ∑ l∈active s, spectrum N p h * spectrum N t l * tone i h l := by
  rw [reconstruct,reconstruct,mul_mul_mul_comm,←mul_inv,sum_mul]
  congr 1
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  unfold tone spectrum
  rw [ite_eq_left hp,ite_eq_left ht]
  ring

theorem spectrum_global (hc : m.Coprime s) (hk : k.Coprime (m*s)) :
    (exactPhase N p t m s c k J:ℂ) =
      ((m:ℂ)*s)⁻¹ * ∑ h∈active m, ∑ l∈active s, harmonic N p t c k J h l := by
  rw [exact_signal hc hk]
  by_cases hp : p.Coprime m
  · by_cases ht : t.Coprime s
    · rw [ite_eq_left (And.intro hp ht)]
      unfold total
      simp_rw [signal_pair hp ht]
      rw [←mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro h _
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [←mul_sum,kernel_expand]
      rfl
    · simp [ht,harmonic,spectrum]
  · simp [hp,harmonic,spectrum]

lemma power_period (h : ZMod m) (l : ZMod s) :
    (tone k h l)^(m*s) = 1 := by
  rw [Nat.mul_comm m s,pow_mul,power_right,←AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]

lemma phase_period (hc : m.Coprime s) (hk : k.Coprime (m*s)) :
    exactPhase N p t m s c k J = exactPhase N p t m s c k (J % (m*s)) := by
  apply Complex.ofReal_injective
  rw [spectrum_global hc hk,spectrum_global hc hk]
  congr 1
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro l _
  have he : tone k h l ^ J = tone k h l ^ (J % (m*s)) := by
    calc
      _ = tone k h l ^ (J % (m*s) + m*s*(J/(m*s))) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,power_period,one_pow,mul_one]
  have hk' : kernel c k J h l = kernel c k (J % (m*s)) h l := by
    unfold kernel
    congr 1
    apply mul_right_cancel₀ (sub_ne_zero.mpr (nontrivial hc hk hh l))
    rw [geom_sum_mul,geom_sum_mul,he]
  rw [harmonic,harmonic,hk']

#print axioms spectrum_global
#print axioms phase_period
end
end ChenOrbitAbel.CRT
