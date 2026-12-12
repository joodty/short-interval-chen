/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTFourier

namespace ChenOrbitAbel.CRT
open Finset ChenAqUnit ChenAqUnit.Crt
open scoped Classical
set_option maxHeartbeats 670000
noncomputable section
variable {m : ℕ} [NeZero m]

def active (m : ℕ) [NeZero m] : Finset (ZMod m) := univ.erase 0

def spectrum (N p : ℕ) (h : ZMod m) : ℂ :=
  if p.Coprime m then coeff (target N p m : ZMod m) h else 0

lemma spectrum_zero (N p : ℕ) : spectrum N p (0:ZMod m) = 0 := by
  unfold spectrum
  split
  · exact coeff_zero _
  · rfl

lemma spectrum_bound (N p : ℕ) (h : ZMod m) : ‖spectrum N p h‖ ≤ 2 := by
  unfold spectrum
  split
  · exact coeff_bound _ _
  · simp

lemma signal_nat (u i : ℕ) :
    (((hit m u i - main m i):ℝ):ℂ) = signal (u:ZMod m) i := by
  have he : ((i:ZMod m) = u) ↔ Nat.ModEq m i u := ZMod.natCast_eq_natCast_iff' _ _ _
  simp only [hit,main,signal,he,ZMod.isUnit_iff_coprime,Complex.ofReal_sub,
    apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,Complex.ofReal_inv,
    Complex.ofReal_natCast,one_div]

lemma row_reconstruct {N p i : ℕ} (hn : N.Coprime m) (hi : p*i ≤ N) :
    (row N m (p*i):ℂ) = (m:ℂ)⁻¹ * ∑ h∈active m,
      ZMod.stdAddChar (h*(i:ZMod m)) * spectrum N p h := by
  by_cases hp : p.Coprime m
  · rw [row_phase (NeZero.pos m) hp hi,signal_nat]
    simp only [spectrum,ite_eq_left hp,active]
    exact reconstruct _ _
  · rw [row_empty hn hp hi]
    simp [spectrum,hp]

#print axioms spectrum_bound
#print axioms row_reconstruct
end
end ChenOrbitAbel.CRT
