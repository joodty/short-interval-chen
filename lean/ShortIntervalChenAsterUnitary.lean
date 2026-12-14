/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterLocal

/-! In the mean-zero subspace of functions on the group of units,
convolution with a punctured additive character rescales correlations by p. -/
namespace ChenAster.Local
open Finset
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 1300000
variable {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ}

def corr (f : (ZMod p)ˣ → ℂ) (a b : (ZMod p)ˣ) :=
  ∑ t : (ZMod p)ˣ, f (a*t) * conj (f (b*t))

def step (ψ : AddChar (ZMod p) ℂ) (f : (ZMod p)ˣ → ℂ) (t : (ZMod p)ˣ) :=
  ∑ z : (ZMod p)ˣ, ψ z.val * f (t/z)

lemma unit_orth (hne : ψ ≠ 1) (a b : (ZMod p)ˣ) :
    (∑ t : (ZMod p)ˣ, ψ (a.val*t.val)*conj (ψ (b.val*t.val))) =
    (if a=b then (p:ℂ) else 0)-1 := by
  simp only [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,← sub_eq_add_neg,← sub_mul]
  by_cases h : a=b
  · have hp := Fact.out (p:=p.Prime)
    subst b
    simp [AddChar.map_zero_eq_one,ZMod.card_units_eq_totient,Nat.totient_prime hp,
      Nat.cast_sub hp.one_le]
  have ha : a.val-b.val ≠ 0 := sub_ne_zero.mpr fun he => h (Units.ext he)
  rw [ite_eq_right h,zero_sub]
  exact punctured_mul hne (Units.mk0 _ ha)

lemma step_eq (ψ : AddChar (ZMod p) ℂ) (f : (ZMod p)ˣ → ℂ) (a t : (ZMod p)ˣ) :
    step ψ f (a*t) = ∑ z : (ZMod p)ˣ, ψ (z.val*t.val) * f (a/z) := by
  have h := (Equiv.mulRight t).bijective.sum_comp
    (fun z : (ZMod p)ˣ => ψ z.val*f (a*t/z))
  refine h.symm.trans ?_
  apply sum_congr rfl
  intro z _
  change ψ (z.val*t.val) * f (a*t/(z*t)) = _
  have hd : a*t/(z*t)=a/z := by
    simp only [div_eq_mul_inv,mul_inv_rev,←mul_assoc,mul_inv_cancel_right]
  rw [hd]

lemma divide_sum (f : (ZMod p)ˣ → ℂ) (a : (ZMod p)ˣ) :
    ∑ z : (ZMod p)ˣ, f (a/z) = ∑ z : (ZMod p)ˣ, f z := by
  simp only [div_eq_mul_inv]
  exact ((Equiv.inv (ZMod p)ˣ).bijective.sum_comp
    (fun z : (ZMod p)ˣ => f (a*z))).trans ((Equiv.mulLeft a).bijective.sum_comp f)

lemma step_zero (f : (ZMod p)ˣ → ℂ) (hf : ∑ t, f t = 0) :
    ∑ t, step ψ f t = 0 := by
  unfold step
  rw [sum_comm]
  refine sum_eq_zero fun z _ => ?_
  have hz := (Equiv.mulRight z⁻¹).bijective.sum_comp f
  rw [←mul_sum,show (∑ t, f (t/z)) = 0 by simpa [div_eq_mul_inv,hf] using hz,mul_zero]

lemma correlation_step (hne : ψ ≠ 1) (f : (ZMod p)ˣ → ℂ) (hf : ∑ t, f t = 0)
    (a b : (ZMod p)ˣ) : corr (step ψ f) a b = p * corr f a b := by
  unfold corr
  simp only [step_eq,map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  have he : ∀ z : (ZMod p)ˣ, (∑ t : (ZMod p)ˣ, ∑ w : (ZMod p)ˣ,
      ψ (z.val*t.val)*f (a/z)*(conj (ψ (w.val*t.val))*conj (f (b/w)))) =
      p * (f (a/z) * conj (f (b/z))) := by
    intro z
    rw [sum_comm]
    have hv (w : (ZMod p)ˣ) :
        (∑ t : (ZMod p)ˣ, ψ (z.val*t.val)*f (a/z)*
          (conj (ψ (w.val*t.val))*conj (f (b/w)))) =
        (if z=w then p*(f (a/z)*conj (f (b/w))) else 0) -
          f (a/z)*conj (f (b/w)) := by
      calc
        _ = (∑ t : (ZMod p)ˣ, ψ (z.val*t.val)*conj (ψ (w.val*t.val))) *
              (f (a/z)*conj (f (b/w))) := by
          rw [sum_mul]
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [unit_orth hne,sub_mul,ite_mul,zero_mul,one_mul]
    simp only [hv,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,←mul_sum,←map_sum,
      divide_sum f b,hf,map_zero,mul_zero,sub_zero]
  simp_rw [he,div_eq_mul_inv]
  exact (Equiv.inv (ZMod p)ˣ).bijective.sum_comp (fun t : (ZMod p)ˣ =>
    p*(f (a*t)*conj (f (b*t))))

#print axioms unit_orth
#print axioms correlation_step
end
end ChenAster.Local
