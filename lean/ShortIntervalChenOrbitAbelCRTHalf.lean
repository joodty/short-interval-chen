/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTPeriodic

namespace ChenOrbitAbel.CRT
open Finset
open scoped Classical
set_option maxHeartbeats 760000
noncomputable section

lemma half_mass {S T : Finset ℕ} (f : ℕ → ℂ) (hs : S ⊆ T)
    (hz : ∑ i∈T,f i = 0) (hm : (∑ i∈T,‖f i‖) ≤ 4) : ‖∑ i∈S,f i‖ ≤ 2 := by
  have ha := norm_sum_le S f
  have hb := norm_sum_le (T \ S) f
  rw [sum_sdiff_eq_sub hs,hz,zero_sub,norm_neg] at hb
  rw [←sum_sdiff hs (f:=fun i => ‖f i‖)] at hm
  linarith

theorem half_phase {r s k N p t c J : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : r.Coprime s) (hk : k.Coprime (r*s)) :
    |exactPhase N p t r s c k J| ≤ 2 := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let _ : NeZero s := ⟨hs.ne'⟩
  rw [phase_period hc hk,←Real.norm_eq_abs,←Complex.norm_real,exact_signal hc hk]
  by_cases hu : p.Coprime r ∧ t.Coprime s
  · rw [ite_eq_left hu]
    have hz := congrArg Complex.ofReal (phase_period (J:=r*s) (N:=N) (p:=p) (t:=t)
      (c:=c) hc hk)
    rw [exact_signal hc hk,exact_signal hc hk,ite_eq_left hu,ite_eq_left hu,
      Nat.mod_self] at hz
    have h₀ : total (target N p r:ZMod r) (target N t s:ZMod s) c k (r*s) = 0 := by
      simpa only [total,range_zero,sum_empty] using hz
    unfold total at h₀ ⊢
    apply half_mass _ (range_mono (Nat.mod_lt _ (Nat.mul_pos hr hs)).le) h₀
    have hi : Set.InjOn (trace r s c k) (range (r*s)) :=
      fun _ ha _ hb he => trace_inj hc hk c (mem_range.mp ha) (mem_range.mp hb) he
    simpa only [magnitude,trace,norm_mul] using
      mass_sub (target N p r:ZMod r) (target N t s:ZMod s) _ hi
  · rw [ite_eq_right hu,norm_zero]
    norm_num

#print axioms half_phase
end
end ChenOrbitAbel.CRT
