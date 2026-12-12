/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaSixCenter

/-! Exact sixth trace after removal of the constant component. -/
namespace ChenNovaSix
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

variable {ι κ : Type*}

noncomputable def trace6 (I : Finset ι) (J : Finset κ) (A : ι→κ→ℝ) : ℝ :=
  ∑ i∈I, ∑ j∈J, (P I J A i j)^2

lemma row_P (I : Finset ι) (J : Finset κ) (A : ι→κ→ℝ) (i : ι) :
    row J (P I J A) i = ∑ u∈I, gram J A i u * row J A u := by
  simp only [row,P_gram,mul_sum]
  rw [sum_comm]

lemma mass_center_P {I : Finset ι} {J : Finset κ} {A : ι→κ→ℝ} {c : ℝ}
    (h : Regular I J A c) : mass I J (P I J (center A c)) = 0 := by
  unfold mass
  apply sum_eq_zero
  intro i _
  rw [row_P]
  apply sum_eq_zero
  intro u hu
  rw [(regular_center h).1 u hu,mul_zero,mul_zero]

/-- Rectangular version, including empty index sets. The contribution
    of the constant component is (c² |I| |J|)³. -/
theorem trace6_regular {I : Finset ι} {J : Finset κ} {A : ι→κ→ℝ} {c : ℝ}
    (h : Regular I J A c) :
    trace6 I J (center A c) = trace6 I J A - (c^2*I.card*J.card)^3 := by
  let D := c^3*I.card*J.card
  let B := center A c
  have hm : (∑ i∈I, ∑ j∈J, P I J B i j) = 0 := mass_center_P h
  have he (i : ι) (hi : i∈I) (j : κ) (hj : j∈J) :
      (P I J A i j)^2 =
      (P I J B i j)^2 + 2*D*P I J B i j + D^2 := by
    unfold B D
    rw [P_regular h hi hj]
    ring
  have ht : trace6 I J A =
      ∑ i∈I, ∑ j∈J, ((P I J B i j)^2 + 2*D*P I J B i j + D^2) :=
    sum_congr rfl (fun i hi => sum_congr rfl (he i hi))
  rw [ht]
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,hm,mul_zero,add_zero]
  change trace6 I J B = trace6 I J B + J.card*(I.card*D^2) - _
  unfold D
  ring

theorem trace6_square (I : Finset ι) (J : Finset κ) (A : ι→κ→ℝ) (Q : ℕ) (d : ℝ)
    (hQ : 0<Q) (hI : I.card=Q) (hJ : J.card=Q)
    (hr : ∀ i∈I, (∑ j∈J, A i j)=d) (hc : ∀ j∈J, (∑ i∈I, A i j)=d) :
    trace6 I J (fun i j => A i j-d/Q) = trace6 I J A - d^6 := by
  have h := regular_of_square I J A Q d hI hJ hr hc
  change trace6 I J (center A (d/Q)) = _
  rw [trace6_regular h,hI,hJ]
  have he : (d/Q)^2*(Q:ℝ)*Q = d^2 := by field_simp
  rw [he,←pow_mul]

#print axioms mass_center_P
#print axioms trace6_regular
#print axioms trace6_square
end ChenNovaSix
