/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTCore

namespace ChenOrbitAbel.CRT
open Finset ChenAqUnit ChenAqUnit.Crt ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 650000

lemma expand_main {s : ℕ} (hs : 0 < s) (i : ℕ) :
    main s i = (∑ d∈s.divisors, (μ d:ℝ)*hit d 0 i)/s.totient := by
  have he := unit_mu i s hs
  have hf (d : ℕ) : (if d∣i then (μ d:ℝ) else 0) = (μ d:ℝ)*hit d 0 i := by
    simp [hit,Nat.modEq_zero_iff_dvd,mul_ite]
  simp_rw [hf] at he
  rw [←he]
  unfold main
  split <;> simp

lemma mixed {m s k : ℕ} (hm : 0 < m) (hs : 0 < s) (h : m.Coprime s)
    (hk : k.Coprime (m*s)) (c u J : ℕ) :
    (∑ j∈range J,hit m u (c+k*j)*main s (c+k*j)) =
      (J:ℝ)/(m*s) + mixedPhase m s u c k J := by
  have he (j : ℕ) : hit m u (c+k*j)*main s (c+k*j) =
      (∑ d∈s.divisors, (μ d:ℝ)*(hit m u (c+k*j)*hit d 0 (c+k*j)))/s.totient := by
    rw [expand_main hs,←mul_div_assoc,mul_sum]
    apply congrArg (fun x : ℝ => x / s.totient)
    apply sum_congr rfl
    intro d _
    ring
  have hd (d : ℕ) (hd : d∈s.divisors) :
      (∑ j∈range J,(μ d:ℝ)*(hit m u (c+k*j)*hit d 0 (c+k*j))) =
        ((J:ℝ)/m)*((μ d:ℝ)/d)+(μ d:ℝ)*wave m d u 0 c k J := by
    have h₁ := (Nat.mem_divisors.mp hd).1
    have h₂ := hk.coprime_dvd_right (Nat.mul_dvd_mul_left m h₁)
    rw [←mul_sum,ChenOrbitAbel.CRT.joint hm (Nat.pos_of_mem_divisors hd)
      (h.coprime_dvd_right h₁) h₂]
    ring
  have hφ : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  simp_rw [he]
  rw [←sum_div,sum_comm,sum_congr rfl hd,sum_add_distrib,←mul_sum,density hs,
    add_div,mixedPhase]
  congr 1
  have hm' : (0:ℝ) < m := by positivity
  have hs' : (0:ℝ) < s := by positivity
  field_simp

lemma principal {m s k : ℕ} (hm : 0 < m) (hs : 0 < s) (h : m.Coprime s)
    (hk : k.Coprime (m*s)) (c J : ℕ) :
    (∑ j∈range J,main m (c+k*j)*main s (c+k*j)) =
      (J:ℝ)/(m*s) + mixedPhase 1 (m*s) 0 c k J := by
  have he (i : ℕ) : main m i*main s i = hit 1 0 i*main (m*s) i := by
    have hu : Nat.ModEq 1 i 0 := by unfold Nat.ModEq;omega
    unfold main hit
    rw [ite_eq_left hu,one_mul,Nat.totient_mul h,Nat.cast_mul]
    by_cases ha : i.Coprime m
    · by_cases hb : i.Coprime s
      · rw [ite_eq_left ha,ite_eq_left hb,ite_eq_left (ha.mul_right hb),div_mul_div_comm,one_mul]
      · rw [ite_eq_right hb,ite_eq_right (show ¬i.Coprime (m*s) from
          fun h => hb (Nat.coprime_mul_iff_right.mp h).2),mul_zero]
    · rw [ite_eq_right ha,ite_eq_right (show ¬i.Coprime (m*s) from
        fun h => ha (Nat.coprime_mul_iff_right.mp h).1),zero_mul]
  simp_rw [he]
  simpa only [Nat.cast_one,one_mul,Nat.cast_mul] using
    mixed (by decide : 0 < 1) (Nat.mul_pos hm hs) (Nat.coprime_one_left (m*s))
      (show k.Coprime (1*(m*s)) by simpa using hk) c 0 J

#print axioms mixed
#print axioms principal
end ChenOrbitAbel.CRT
