/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTSpectrum

/-! Total variation of two independent unit-centered rows. -/
namespace ChenOrbitAbel.CRT
open Finset
open scoped Classical
set_option maxHeartbeats 630000
noncomputable section
variable {m s : ℕ} [NeZero m] [NeZero s]

lemma signal_mass (u : ZMod m) : (∑ x : ZMod m, ‖signal u x‖) ≤ 2 := by
  have hφ : (0:ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))
  have h : (∑ x : ZMod m, if IsUnit x then (1:ℝ) else 0) = (m.totient:ℝ) := by
    apply Complex.ofReal_injective
    have h' := sum_units (m:=m) (fun _ => (1:ℂ))
    simpa only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_one,
      Complex.ofReal_zero,Complex.ofReal_natCast,sum_const,card_univ,
      ZMod.card_units_eq_totient,nsmul_eq_mul,mul_one] using h'
  calc
    _ ≤ ∑ x : ZMod m, ((if x=u then (1:ℝ) else 0) +
        (if IsUnit x then (1:ℝ) else 0)*(m.totient:ℝ)⁻¹) := by
      apply sum_le_sum
      intro x _
      unfold signal
      apply (norm_sub_le _ _).trans
      split_ifs <;> simp
    _ = 2 := by
      rw [sum_add_distrib,←sum_mul,h,mul_inv_cancel₀ hφ.ne']
      simp
      norm_num

def magnitude (u : ZMod m) (v : ZMod s) (x : ZMod m × ZMod s) : ℝ :=
  ‖signal u x.1‖ * ‖signal v x.2‖

lemma magnitude_nn (u : ZMod m) (v : ZMod s) (x : ZMod m × ZMod s) :
    0 ≤ magnitude u v x := by unfold magnitude;positivity

lemma product_mass (u : ZMod m) (v : ZMod s) :
    (∑ x : ZMod m × ZMod s,magnitude u v x) ≤ 4 := by
  rw [Fintype.sum_prod_type]
  unfold magnitude
  simp only [←mul_sum,←sum_mul]
  exact (mul_le_mul (signal_mass u) (signal_mass v) (sum_nonneg (fun _ _ => norm_nonneg _))
    (by norm_num)).trans_eq (by norm_num)

def trace (m s c k j : ℕ) : ZMod m × ZMod s := (((c+k*j:ℕ):ZMod m),((c+k*j:ℕ):ZMod s))

lemma trace_inj {k : ℕ} (hc : m.Coprime s) (hk : k.Coprime (m*s))
    (c : ℕ) {i j : ℕ} (hi : i < m*s) (hj : j < m*s)
    (he : trace m s c k i = trace m s c k j) : i=j := by
  have h₁ : Nat.ModEq m (c+k*i) (c+k*j) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (congrArg Prod.fst he)
  have h₂ : Nat.ModEq s (c+k*i) (c+k*j) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (congrArg Prod.snd he)
  have h₃ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁,h₂⟩
  have h₄ : Nat.ModEq (m*s) i j :=
    Nat.ModEq.cancel_left_of_coprime hk.symm (Nat.ModEq.add_left_cancel' c h₃)
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h₄

lemma mass_sub (u : ZMod m) (v : ZMod s) {S : Finset ℕ}
    (f : ℕ→ ZMod m × ZMod s) (hf : Set.InjOn f S) :
    (∑ i∈S,magnitude u v (f i)) ≤ 4 := by
  rw [←sum_image hf (f:=magnitude u v)]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
    magnitude_nn u v _)).trans (product_mass u v)

#print axioms mass_sub
#print axioms trace_inj
end
end ChenOrbitAbel.CRT
