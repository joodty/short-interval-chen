/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTMass

namespace ChenOrbitAbel.CRT
open Finset ChenAqUnit.Crt
open scoped Classical
set_option maxHeartbeats 690000
noncomputable section
variable {m s : ℕ} [NeZero m] [NeZero s]

def total (u : ZMod m) (v : ZMod s) (c k J : ℕ) :=
  ∑ j∈range J, signal u ((c+k*j:ℕ):ZMod m) * signal v ((c+k*j:ℕ):ZMod s)

lemma total_bound (u : ZMod m) (v : ZMod s) (c k J : ℕ) :
    ‖total u v c k J‖ ≤ ∑ j∈range J,magnitude u v (trace m s c k j) := by
  unfold total
  apply (norm_sum_le _ _).trans_eq
  simp only [magnitude,trace,norm_mul]

theorem exact_signal {N p t c k J : ℕ} (hc : m.Coprime s) (hk : k.Coprime (m*s)) :
    (exactPhase N p t m s c k J:ℂ) =
      if p.Coprime m ∧ t.Coprime s then
        total (target N p m:ZMod m) (target N t s:ZMod s) c k J else 0 := by
  have hm := NeZero.pos m
  have hs := NeZero.pos s
  unfold exactPhase
  by_cases hu : p.Coprime m ∧ t.Coprime s
  · rw [ite_eq_left hu,ite_eq_left hu]
    unfold total
    simp_rw [←signal_nat,←Complex.ofReal_mul]
    rw [←Complex.ofReal_sum]
    congr 1
    symm
    let u := target N p m
    let v := target N t s
    have he (j : ℕ) (_ : j∈range J) :
        (hit m u (c+k*j)-main m (c+k*j))*(hit s v (c+k*j)-main s (c+k*j)) =
        hit m u (c+k*j)*hit s v (c+k*j) - hit m u (c+k*j)*main s (c+k*j)
          - hit s v (c+k*j)*main m (c+k*j) + main m (c+k*j)*main s (c+k*j) := by
      ring
    have h' := mixed hs hm hc.symm (show k.Coprime (s*m) by rwa [mul_comm]) c v J
    rw [mul_comm (s:ℝ) (m:ℝ)] at h'
    rw [sum_congr rfl he,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
      ChenOrbitAbel.CRT.joint hm hs hc hk,mixed hm hs hc hk,h',principal hm hs hc hk]
    unfold u v
    ring
  · rw [ite_eq_right hu,ite_eq_right hu,Complex.ofReal_zero]

lemma exact_majorant {N p t c k J : ℕ} (hc : m.Coprime s) (hk : k.Coprime (m*s)) :
    |exactPhase N p t m s c k J| ≤
      ∑ j∈range J, magnitude (target N p m:ZMod m) (target N t s:ZMod s) (trace m s c k j) := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,exact_signal hc hk]
  split
  · exact total_bound _ _ _ _ _
  · rw [norm_zero]
    exact sum_nonneg (fun _ _ => magnitude_nn _ _ _)

#print axioms exact_signal
#print axioms exact_majorant
end
end ChenOrbitAbel.CRT
