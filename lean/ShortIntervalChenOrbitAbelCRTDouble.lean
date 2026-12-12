/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTSpectrum

namespace ChenOrbitAbel.CRT
open Finset ChenAqUnit
open scoped Classical
set_option maxHeartbeats 720000
noncomputable section

variable {m s : ℕ} [NeZero m] [NeZero s]

def tone (c : ℕ) (h : ZMod m) (l : ZMod s) : ℂ :=
  ZMod.stdAddChar (h*(c:ZMod m)) * ZMod.stdAddChar (l*(c:ZMod s))

def kernel (c k J : ℕ) (h : ZMod m) (l : ZMod s) : ℂ :=
  tone c h l * ∑ j∈range J, (tone k h l)^j

def harmonic (N p t c k J : ℕ) (h : ZMod m) (l : ZMod s) : ℂ :=
  spectrum N p h * spectrum N t l * kernel c k J h l

lemma character_shift (c k j : ℕ) (h : ZMod m) :
    ZMod.stdAddChar (h*((c+k*j:ℕ):ZMod m)) =
      ZMod.stdAddChar (h*(c:ZMod m)) * ZMod.stdAddChar (h*(k:ZMod m))^j := by
  rw [Nat.cast_add,Nat.cast_mul,mul_add,AddChar.map_add_eq_mul,
    ←AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  congr 2
  ring

lemma kernel_expand (c k J : ℕ) (h : ZMod m) (l : ZMod s) :
    (∑ j∈range J,tone (c+k*j) h l) = kernel c k J h l := by
  rw [kernel,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold tone
  rw [character_shift,character_shift,mul_pow]
  ring

lemma row_product {N p t i : ℕ} (hN : N.Coprime m) (hN' : N.Coprime s)
    (hp : p*i ≤ N) (ht : t*i ≤ N) :
    ((row N m (p*i)*row N s (t*i):ℝ):ℂ) = ((m:ℂ)*s)⁻¹ *
      ∑ h∈active m, ∑ l∈active s, spectrum N p h * spectrum N t l * tone i h l := by
  rw [Complex.ofReal_mul,row_reconstruct hN hp,row_reconstruct hN' ht]
  rw [mul_mul_mul_comm,←mul_inv,sum_mul]
  congr 1
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  unfold tone
  ring

theorem full {N p t c k J : ℕ}
    (hN : N.Coprime m) (hN' : N.Coprime s)
    (hp : ∀ j∈range J, p*(c+k*j) ≤ N) (ht : ∀ j∈range J, t*(c+k*j) ≤ N) :
    ((∑ j∈range J, row N m (p*(c+k*j))*row N s (t*(c+k*j)):ℝ):ℂ) =
      ((m:ℂ)*s)⁻¹ * ∑ h∈active m, ∑ l∈active s, harmonic N p t c k J h l := by
  rw [Complex.ofReal_sum,sum_congr rfl (fun j hj => row_product hN hN' (hp j hj) (ht j hj)),
    ←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro h _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [←mul_sum,kernel_expand]
  rfl

theorem phase_spectrum {N p t c k J : ℕ}
    (hc : m.Coprime s) (hN : N.Coprime m) (hN' : N.Coprime s)
    (hk : k.Coprime (m*s)) (hp : ∀ j∈range J, p*(c+k*j) ≤ N)
    (ht : ∀ j∈range J, t*(c+k*j) ≤ N) :
    (exactPhase N p t m s c k J:ℂ) =
      ((m:ℂ)*s)⁻¹ * ∑ h∈active m, ∑ l∈active s, harmonic N p t c k J h l := by
  rw [←exact_range (NeZero.pos m) (NeZero.pos s) hc hN hN' hk hp ht]
  exact full hN hN' hp ht

#print axioms full
#print axioms phase_spectrum
end
end ChenOrbitAbel.CRT
