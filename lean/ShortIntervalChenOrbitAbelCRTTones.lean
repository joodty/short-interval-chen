/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTDouble

/-! The two residue frequencies inject into nontrivial complex roots of
unity when both moduli and the stride are coprime. -/
namespace ChenOrbitAbel.CRT
open Finset
open scoped Classical
set_option maxHeartbeats 720000
noncomputable section
variable {m s k : ℕ} [NeZero m] [NeZero s]

lemma tone_norm (c : ℕ) (h : ZMod m) (l : ZMod s) : ‖tone c h l‖ = 1 := by
  rw [tone,norm_mul,char_norm,char_norm,mul_one]

lemma power_right (k : ℕ) (h : ZMod m) (l : ZMod s) :
    (tone k h l)^s = ZMod.stdAddChar ((s:ZMod m)*(h*(k:ZMod m))) := by
  unfold tone
  rw [mul_pow,←AddChar.map_nsmul_eq_pow,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
    nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one,mul_one]

lemma first_injective (hc : m.Coprime s) (hk : k.Coprime m)
    {h h' : ZMod m} {l l' : ZMod s} (he : tone k h l = tone k h' l') : h=h' := by
  have hf := congrArg (fun z : ℂ => z^s) he
  rw [power_right,power_right] at hf
  have h₁ := (ZMod.isUnit_iff_coprime s m).mpr hc.symm
  have h₂ := (ZMod.isUnit_iff_coprime k m).mpr hk
  exact h₂.mul_left_inj.mp (h₁.mul_right_inj.mp (ZMod.injective_stdAddChar hf))

theorem tone_injective (hc : m.Coprime s) (hk : k.Coprime (m*s))
    {h h' : ZMod m} {l l' : ZMod s} (he : tone k h l = tone k h' l') : h=h' ∧ l=l' := by
  obtain ⟨hm,hs⟩ := Nat.coprime_mul_iff_right.mp hk
  refine ⟨first_injective hc hm he,?_⟩
  have hf : tone k l h = tone k l' h' := by
    unfold tone at he ⊢
    rw [mul_comm,he,mul_comm]
  exact first_injective hc.symm hs hf

lemma nontrivial (hc : m.Coprime s) (hk : k.Coprime (m*s))
    {h : ZMod m} (hh : h∈active m) (l : ZMod s) : tone k h l ≠ 1 := by
  intro he
  have h₀ : tone k (0:ZMod m) (0:ZMod s) = 1 := by simp [tone]
  exact (ne_of_mem_erase hh) (tone_injective hc hk (he.trans h₀.symm)).1

lemma kernel_bound (c k J : ℕ) (h : ZMod m) (l : ZMod s) :
    ‖kernel c k J h l‖ ≤ J := by
  rw [kernel,norm_mul,tone_norm,one_mul]
  exact (norm_sum_le _ _).trans_eq (by simp [norm_pow,tone_norm])

lemma kernel_ratio (c J : ℕ) (hc : m.Coprime s) (hk : k.Coprime (m*s))
    {h : ZMod m} (hh : h∈active m) (l : ZMod s) :
    ‖kernel c k J h l‖ ≤ 2 / ‖tone k h l - 1‖ := by
  rw [kernel,norm_mul,tone_norm,one_mul,
    le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (nontrivial hc hk hh l))),
    ←norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow,tone_norm,one_pow,norm_one]; norm_num)

theorem harmonic_bound {N p t c J : ℕ} (hc : m.Coprime s) (hk : k.Coprime (m*s))
    {h : ZMod m} (hh : h∈active m) (l : ZMod s) :
    ‖harmonic N p t c k J h l‖ ≤ 4 * min (J:ℝ) (2 / ‖tone k h l - 1‖) := by
  rw [harmonic,norm_mul,norm_mul]
  apply mul_le_mul _ (le_min (kernel_bound ..) (kernel_ratio c J hc hk hh l))
    (norm_nonneg _) (by norm_num)
  exact (mul_le_mul (spectrum_bound ..) (spectrum_bound ..) (norm_nonneg _) (by norm_num)).trans_eq
    (by norm_num)

#print axioms tone_injective
#print axioms harmonic_bound
end
end ChenOrbitAbel.CRT
