/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaSix

/-! The exact change of the triple product under subtraction of a
    constant matrix. No regularity is assumed in P_center. -/
namespace ChenNovaSix
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable {ι κ : Type*}

noncomputable def center (A : ι→κ→ℝ) (c : ℝ) (i : ι) (j : κ) := A i j-c
noncomputable def row (J : Finset κ) (A : ι→κ→ℝ) (i : ι) := ∑ j∈J, A i j
noncomputable def col (I : Finset ι) (A : ι→κ→ℝ) (j : κ) := ∑ i∈I, A i j
noncomputable def mass (I : Finset ι) (J : Finset κ) (A : ι→κ→ℝ) := ∑ i∈I, row J A i
noncomputable def gram (J : Finset κ) (A : ι→κ→ℝ) (i u : ι) := ∑ v∈J, A i v*A u v

theorem P_gram (I : Finset ι) (J : Finset κ) (A : ι→κ→ℝ) (i : ι) (j : κ) :
    P I J A i j = ∑ u∈I, gram J A i u * A u j := by
  simp only [P,gram,sum_mul]

lemma gram_sum (I : Finset ι) (J : Finset κ) (A : ι→κ→ℝ) (i : ι) :
    (∑ u∈I, gram J A i u) = ∑ v∈J, A i v*col I A v := by
  simp only [gram,col,mul_sum]
  rw [sum_comm]

theorem gram_center (J : Finset κ) (A : ι→κ→ℝ) (c : ℝ) (i u : ι) :
    gram J (center A c) i u =
      gram J A i u - c*row J A i - c*row J A u + J.card*c^2 := by
  have he (v : κ) : center A c i v*center A c u v =
      A i v*A u v - c*A i v - c*A u v + c^2 := by unfold center; ring
  simp only [gram,he,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,row]

theorem P_center (I : Finset ι) (J : Finset κ) (A : ι→κ→ℝ) (c : ℝ) (i : ι) (j : κ) :
    P I J (center A c) i j = P I J A i j -
      c * ((∑ v∈J, A i v*col I A v) + row J A i*col I A j + ∑ u∈I, row J A u*A u j) +
      c^2 * (I.card*row J A i + mass I J A + J.card*col I A j) -
      c^3 * I.card * J.card := by
  have he (u : ι) : gram J (center A c) i u * center A c u j =
      gram J A i u*A u j -
      c * (gram J A i u + row J A i*A u j + row J A u*A u j) +
      c^2 * (row J A i + row J A u + J.card*A u j) - c^3*J.card := by
    rw [gram_center,center]
    ring
  rw [P_gram,P_gram,←gram_sum]
  simp only [he,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mass,col]
  ring

/-- Row and column sums of a rectangular matrix at constant density c. -/
def Regular (I : Finset ι) (J : Finset κ) (A : ι→κ→ℝ) (c : ℝ) : Prop :=
  (∀ i∈I, row J A i=J.card*c) ∧ (∀ j∈J, col I A j=I.card*c)

lemma row_center (J : Finset κ) (A : ι→κ→ℝ) (c : ℝ) (i : ι) :
    row J (center A c) i = row J A i-J.card*c := by
  simp only [row,center,sum_sub_distrib,sum_const,nsmul_eq_mul]

lemma col_center (I : Finset ι) (A : ι→κ→ℝ) (c : ℝ) (j : κ) :
    col I (center A c) j = col I A j-I.card*c := by
  simp only [col,center,sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem regular_center {I : Finset ι} {J : Finset κ} {A : ι→κ→ℝ} {c : ℝ}
    (h : Regular I J A c) : Regular I J (center A c) 0 := by
  constructor
  · intro i hi
    rw [row_center,h.1 i hi,sub_self,mul_zero]
  · intro j hj
    rw [col_center,h.2 j hj,sub_self,mul_zero]

lemma regular_mass {I : Finset ι} {J : Finset κ} {A : ι→κ→ℝ} {c : ℝ}
    (h : Regular I J A c) : mass I J A = I.card*(J.card*c) := by
  unfold mass
  rw [sum_congr rfl h.1,sum_const,nsmul_eq_mul]

theorem P_regular {I : Finset ι} {J : Finset κ} {A : ι→κ→ℝ} {c : ℝ}
    (h : Regular I J A c) {i : ι} {j : κ} (hi : i∈I) (hj : j∈J) :
    P I J (center A c) i j = P I J A i j - c^3 * I.card * J.card := by
  have hv : (∑ v∈J, A i v*col I A v) = row J A i*(I.card*c) := by
    unfold row
    rw [sum_mul]
    exact sum_congr rfl (fun v hv => by rw [h.2 v hv])
  have hu : (∑ u∈I, row J A u*A u j) = (J.card*c)*col I A j := by
    unfold col
    rw [mul_sum]
    exact sum_congr rfl (fun u hu => by rw [h.1 u hu])
  rw [P_center,hv,hu,h.1 i hi,h.2 j hj,regular_mass h]
  ring

theorem regular_of_square (I : Finset ι) (J : Finset κ) (A : ι→κ→ℝ) (Q : ℕ) (d : ℝ)
    (hI : I.card=Q) (hJ : J.card=Q)
    (hr : ∀ i∈I, (∑ j∈J, A i j)=d) (hc : ∀ j∈J, (∑ i∈I, A i j)=d) :
    Regular I J A (d/Q) := by
  constructor
  · intro i hi
    have hQ : 0<Q := hI ▸ card_pos.mpr ⟨i,hi⟩
    rw [row,hr i hi,hJ,mul_div_cancel₀ _ (by positivity : (Q:ℝ)≠0)]
  · intro j hj
    have hQ : 0<Q := hJ ▸ card_pos.mpr ⟨j,hj⟩
    rw [col,hc j hj,hI,mul_div_cancel₀ _ (by positivity : (Q:ℝ)≠0)]

theorem P_square (I : Finset ι) (J : Finset κ) (A : ι→κ→ℝ) (Q : ℕ) (d : ℝ)
    (hI : I.card=Q) (hJ : J.card=Q)
    (hr : ∀ i∈I, (∑ j∈J, A i j)=d) (hc : ∀ j∈J, (∑ i∈I, A i j)=d)
    {i : ι} {j : κ} (hi : i∈I) (hj : j∈J) :
    P I J (fun i j => A i j-d/Q) i j = P I J A i j - d^3/Q := by
  have hQ : 0<Q := hI ▸ card_pos.mpr ⟨i,hi⟩
  have h := regular_of_square I J A Q d hI hJ hr hc
  change P I J (center A (d/Q)) i j = _
  rw [P_regular h hi hj,hI,hJ]
  congr 1
  field_simp

#print axioms P_center
#print axioms P_regular
#print axioms regular_of_square
#print axioms P_square
end ChenNovaSix
