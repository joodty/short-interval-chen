/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaVaughan

namespace ChenNovaVaughan
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 1400000

noncomputable def increment (k : ℕ) := Real.log ((k+1:ℕ):ℝ)-Real.log k

lemma increment_nonneg (k : ℕ) : 0 ≤ increment k := by
  by_cases hk : k=0
  · simp [increment,hk]
  · exact sub_nonneg.mpr (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.le_succ k)))

lemma increment_total (Q : ℕ) : (∑ k∈range Q, increment k) = Real.log Q := by
  simpa [increment] using sum_range_sub (fun k : ℕ => Real.log (k:ℝ)) Q

/-- Finite Abel summation using suffixes, with a positive measure of total
    mass log Q. The convention log 0 = 0 makes it valid also for P=0. -/
theorem suffix_expansion (P Q : ℕ) (g : ℕ→ℝ) :
    (∑ j∈Ioc P Q, g j*Real.log j) =
      ∑ k∈range Q, increment k * (∑ j∈Ioc (max P k) Q, g j) := by
  have hs (j : ℕ) (hj : j∈Ioc P Q) :
      g j*Real.log j = ∑ k∈range Q, if k<j then increment k*g j else 0 := by
    have he : (range Q).filter (fun k => k<j)=range j := by
      ext k
      obtain ⟨_,hu⟩ := mem_Ioc.mp hj
      simp only [mem_filter,mem_range]
      omega
    rw [←sum_filter,he,←sum_mul,increment_total,mul_comm]
  rw [sum_congr rfl hs,sum_comm]
  apply sum_congr rfl
  intro k _
  have he : (Ioc P Q).filter (fun j => k<j) = Ioc (max P k) Q := by
    ext j
    simp only [mem_filter,mem_Ioc,max_lt_iff]
    tauto
  rw [←sum_filter,he,mul_sum]

theorem log_suffix_bound (P Q : ℕ) (g : ℕ→ℝ) (B : ℝ)
    (h : ∀ t : ℕ, P≤t → |∑ j∈Ioc t Q,g j| ≤ B) :
    |∑ j∈Ioc P Q, g j*Real.log j| ≤ Real.log Q * B := by
  rw [suffix_expansion]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← increment_total Q, sum_mul]
  apply sum_le_sum
  intro k _
  rw [abs_mul,abs_of_nonneg (increment_nonneg k)]
  exact mul_le_mul_of_nonneg_left (h _ (le_max_left _ _)) (increment_nonneg _)

lemma log_row_bound {L R i : ℕ} (f : ℕ→ℝ) (B : ℝ) (hLR : L≤R)
    (h : ∀ t : ℕ, L/i≤t → t≤R/i → |∑ j∈Ioc t (R/i), f (i*j)| ≤ B) :
    |∑ j∈Ioc (L/i) (R/i), f (i*j)*(μ i:ℝ)*Real.log j| ≤ Real.log (R/i:ℕ) * B := by
  have hB : 0≤B := by
    simpa using h (R/i) (Nat.div_le_div_right hLR) le_rfl
  apply log_suffix_bound _ _ (fun j => f (i*j)*(μ i:ℝ)) B
  intro t ht
  by_cases ht' : t≤R/i
  · rw [←sum_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mu_le _)).trans (h t ht ht')
  · simpa [Ioc_eq_empty_of_le (le_of_not_ge ht')] using hB

lemma log_add_div_le {R i : ℕ} (hi : i∈Ioc 0 R) :
    Real.log (R/i:ℕ) + Real.log i ≤ Real.log R := by
  obtain ⟨hi0,hir⟩ := mem_Ioc.mp hi
  have hq := Nat.div_pos hir hi0
  rw [←Real.log_mul (by positivity) (by positivity),←Nat.cast_mul]
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.div_mul_le_self _ _))

lemma unit_row_bound {L R i : ℕ} (U V : ℕ) (f : ℕ→ℝ) (B : ℝ)
    (h : |∑ j∈Ioc (L/i) (R/i), f (i*j)|≤B) :
    |∑ j∈Ioc (L/i) (R/i), f (i*j)*alpha U V i*1| ≤ Real.log i * B := by
  simp only [mul_one,←sum_mul]
  rw [abs_mul,mul_comm]
  exact mul_le_mul (alpha_bound _ _ _) h (abs_nonneg _) (Real.log_natCast_nonneg _)

theorem typeI_bound (L R U V : ℕ) (f E : ℕ→ℝ) (hLR : L≤R) (hV : 1≤V)
    (h : ∀ i∈Ioc 0 (min (U*V) R), ∀ t : ℕ, L/i≤t → t≤R/i →
      |∑ j∈Ioc t (R/i), f (i*j)| ≤ E i) :
    |box L R 0 (min U R) 0 (fun i => (μ i:ℝ)) (fun j => Real.log j) f -
      box L R 0 (min (U*V) R) 0 (alpha U V) (fun _ => 1) f| ≤
      Real.log R * ∑ i∈Ioc 0 (min (U*V) R), E i := by
  let T := Ioc 0 (min (U*V) R)
  let S := Ioc 0 (min U R)
  have hs : S ⊆ T := by
    intro i hi
    obtain ⟨hi0,hiu⟩ := mem_Ioc.mp hi
    have hu : U≤U*V := by simpa using Nat.mul_le_mul_left U hV
    exact mem_Ioc.mpr ⟨hi0,hiu.trans (min_le_min hu le_rfl)⟩
  have hE (i : ℕ) (hi : i∈T) : 0≤E i := by
    simpa using h i hi (R/i) (Nat.div_le_div_right hLR) le_rfl
  simp only [box,Nat.zero_max]
  apply (abs_sub _ _).trans
  calc
    _ ≤ (∑ i∈S, Real.log (R/i:ℕ)*E i) + ∑ i∈T, Real.log i*E i := by
      apply add_le_add
      · apply (abs_sum_le_sum_abs _ _).trans
        exact sum_le_sum (fun i hi => log_row_bound f (E i) hLR (h i (hs hi)))
      · apply (abs_sum_le_sum_abs _ _).trans
        exact sum_le_sum (fun i hi => unit_row_bound U V f (E i)
          (h i hi (L/i) le_rfl (Nat.div_le_div_right hLR)))
    _ ≤ (∑ i∈T, Real.log (R/i:ℕ)*E i) + ∑ i∈T, Real.log i*E i :=
      add_le_add (sum_le_sum_of_subset_of_nonneg hs
        (fun i hi _ => mul_nonneg (Real.log_natCast_nonneg _) (hE i hi))) le_rfl
    _ ≤ _ := by
      rw [←sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [←add_mul]
      have hir : i∈Ioc 0 R := mem_Ioc.mpr
        ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans (min_le_right _ _)⟩
      exact mul_le_mul_of_nonneg_right (log_add_div_le hir) (hE i hi)

/-- Both Type I terms share a single log R loss. No coefficient threshold
    or exception set is needed beyond the stated suffix-sum hypothesis. -/
theorem typeI_reduction (L R U V : ℕ) (f E : ℕ→ℝ) (hLR : L≤R) (hV : 1≤V) (hVL : V≤L)
    (h : ∀ i∈Ioc 0 (min (U*V) R), ∀ t : ℕ, L/i≤t → t≤R/i →
      |∑ j∈Ioc t (R/i), f (i*j)| ≤ E i) :
    |(∑ n∈Ioc L R, f n*vonMangoldt n) -
      box L R U (R/(V+1)) V (beta U) vonMangoldt f| ≤
      Real.log R * ∑ i∈Ioc 0 (min (U*V) R), E i := by
  rw [decompose_of_le L R U V f hVL,add_sub_cancel_right]
  exact typeI_bound L R U V f E hLR hV h

#print axioms suffix_expansion
#print axioms log_suffix_bound
#print axioms typeI_bound
#print axioms typeI_reduction
end ChenNovaVaughan
