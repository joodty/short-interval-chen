/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchTripleCollapse

/-! Discrete partial summation on an arbitrary finite support. The threshold
is chosen only after all modulus pairs have been summed. -/
namespace ChenOrbitAbel
open Finset ChenAqRecip
open scoped Classical
set_option maxHeartbeats 680000

theorem layers {B : ℕ} {S : Finset ℕ} (w F : ℕ→ℝ)
    (hw : w 0 = 0) (hs : ∀ d∈S, d ≤ B) :
    (∑ d∈S,w d * F d) =
      ∑ k∈range B, (w (k+1)-w k)*(∑ d∈S.filter (fun d => k+1 ≤ d),F d) := by
  simp_rw [sum_filter,mul_sum]
  rw [sum_comm (s:=range B)]
  apply sum_congr rfl
  intro d hd
  have he : (range B).filter (fun k => k+1 ≤ d) = range d := by
    ext k
    have h := hs d hd
    simp only [mem_filter,mem_range]
    omega
  simp_rw [mul_ite,mul_zero]
  rw [←sum_filter,he,←sum_mul,sum_range_sub,hw,sub_zero]

theorem monotone_tail {B : ℕ} {S : Finset ℕ} {C : ℝ}
    (w F : ℕ→ℝ) (hw : w 0 = 0) (hm : Monotone w) (hc : w B ≤ C)
    (hs : ∀ d∈S, d ≤ B) :
    ∃ D : ℕ, (∑ d∈S,w d * F d) ≤ C*(∑ d∈S.filter (fun d => D ≤ d),F d) := by
  let T (k : ℕ) := ∑ d∈S.filter (fun d => k+1 ≤ d),F d
  have hb : B∈range (B+1) := mem_range.mpr (Nat.lt_succ_self B)
  obtain ⟨k,_,hk⟩ := exists_max_image (range (B+1)) T ⟨B,hb⟩
  have hz : S.filter (fun d => B+1 ≤ d) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact (Nat.not_succ_le_self B) (h.trans (hs d hd))
  have ht : 0 ≤ T k := by
    have h := hk B hb
    simpa only [T,hz,sum_empty] using h
  refine ⟨k+1,?_⟩
  rw [layers w F hw hs]
  calc
    _ ≤ ∑ j∈range B, (w (j+1)-w j)*T k := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hk j (mem_range.mpr
        ((mem_range.mp hj).trans (Nat.lt_succ_self B))))
        (sub_nonneg.mpr (hm (Nat.le_succ _)))
    _ ≤ _ := by
      rw [←sum_mul,sum_range_sub,hw,sub_zero]
      exact mul_le_mul_of_nonneg_right hc ht

lemma split_mono (W p : ℕ) : Monotone (fun d => splitLog W d p) := by
  intro i j hij
  unfold splitLog
  apply sum_le_sum
  intro x _
  by_cases h : W < i*x.1 ∧ W < i*x.2
  · have h' : W < j*x.1 ∧ W < j*x.2 :=
      ⟨h.1.trans_le (Nat.mul_le_mul_right _ hij),h.2.trans_le (Nat.mul_le_mul_right _ hij)⟩
    rw [ite_eq_left h,ite_eq_left h']
  · rw [ite_eq_right h]
    split
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl

noncomputable def cost (N W m p t d : ℕ) : ℝ :=
  (m:ℝ)*d * (splitLog W d p / Real.log N) * (splitLog W d t / Real.log N)

lemma factor {N p : ℕ} (hN : 1 < N) (hp : p ≤ N) (W d : ℕ) :
    0 ≤ splitLog W d p / Real.log N ∧ splitLog W d p / Real.log N ≤ 1 := by
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  obtain ⟨h₁,h₂⟩ := splitLog_bound W d p
  refine ⟨div_nonneg h₁ hl.le,(div_le_iff₀ hl).mpr ?_⟩
  rw [one_mul]
  apply h₂.trans
  by_cases h : 0 < p
  · exact Real.log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr hp)
  · rw [Nat.eq_zero_of_le_zero (le_of_not_gt h),Nat.cast_zero,Real.log_zero]
    exact hl.le

lemma cost_mono (N W m p t : ℕ) : Monotone (cost N W m p t) := by
  intro i j hij
  have hl := Real.log_natCast_nonneg N
  have h₁ := div_nonneg (splitLog_bound W i p).1 hl
  have h₂ := div_nonneg (splitLog_bound W i t).1 hl
  apply mul_le_mul _ (div_le_div_of_nonneg_right (split_mono W t hij) hl) h₂
    (mul_nonneg (by positivity) (div_nonneg (splitLog_bound W j p).1 hl))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right (split_mono W p hij) hl) h₁ (by positivity)

lemma cost_le {N p t : ℕ} (hN : 1 < N) (hp : p ≤ N) (ht : t ≤ N) (W m d : ℕ) :
    cost N W m p t d ≤ (m:ℝ)*d := by
  obtain ⟨ha,h₁⟩ := factor hN hp W d
  obtain ⟨_,h₂⟩ := factor hN ht W d
  unfold cost
  exact (mul_le_of_le_one_right (mul_nonneg (by positivity) ha) h₂).trans
    (mul_le_of_le_one_right (by positivity) h₁)

theorem common_tail_limit {N W m p t : ℕ} {S : Finset ℕ}
    (hN : 1 < N) (hp : p ≤ N) (ht : t ≤ N) (hs : S ⊆ Ioc 0 W)
    (B : ℕ) (hs' : ∀ d∈S, d ≤ B) (F : ℕ→ℝ) :
    ∃ D : ℕ, (∑ d∈S, cost N W m p t d * F d) ≤
      (m:ℝ)*B*(∑ d∈S.filter (fun d => D ≤ d), F d) := by
  apply monotone_tail (B:=min W B) _ _ (by simp [cost]) (cost_mono ..)
  · exact (cost_le hN hp ht W m (min W B)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right W B)) (Nat.cast_nonneg _))
  · intro d hd
    exact le_min (mem_Ioc.mp (hs hd)).2 (hs' d hd)

theorem common_tail {N W m p t : ℕ} {S : Finset ℕ}
    (hN : 1 < N) (hp : p ≤ N) (ht : t ≤ N) (hs : S ⊆ Ioc 0 W) (F : ℕ→ℝ) :
    ∃ D : ℕ, (∑ d∈S, cost N W m p t d * F d) ≤
      (m:ℝ)*W*(∑ d∈S.filter (fun d => D ≤ d), F d) :=
  common_tail_limit hN hp ht hs W (fun _ hd => (mem_Ioc.mp (hs hd)).2) F

#print axioms common_tail
#print axioms common_tail_limit
end ChenOrbitAbel
