/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenFluxDyadBase

/-! A band of a matrix indexed by the larger coordinate is the
difference of two square prefixes of that same matrix. Only bands
whose lower edge actually meets the window need a prefix estimate. -/
namespace ChenFlux
open Finset
open scoped Classical
set_option maxHeartbeats 870000

def dyadLimit (Y i : ℕ) := min Y (2^i - 1)

lemma dyad_prefix (X Y i : ℕ) (F : ℕ→ℕ→ℂ) :
    (∑ j∈Ioc X (dyadLimit Y i),∑ k∈Ioc X (dyadLimit Y i),F j k) =
    ∑ j∈Ioc X Y,∑ k∈Ioc X Y,if lane j k < i then F j k else 0 := by
  have hs : Ioc X (dyadLimit Y i) = (Ioc X Y).filter (fun j=>j < 2^i) := by
    ext j
    rw [dyadLimit,mem_filter,mem_Ioc,mem_Ioc]
    omega
  rw [hs,sum_filter]
  apply sum_congr rfl
  intro j hj
  have hpos : 0 < j := (Nat.zero_le X).trans_lt (mem_Ioc.mp hj).1
  have hl (k : ℕ) : lane j k < i ↔ j < 2^i ∧ k < 2^i := by
    rw [lane,Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (hpos.trans_le (le_max_left j k)).ne',max_lt_iff]
  by_cases h : j < 2^i
  · rw [ite_eq_left h,sum_filter]
    apply sum_congr rfl
    intro k _
    simp only [hl,h,true_and]
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro k _
    exact ite_eq_right (fun hk => h ((hl k).mp hk).1)

lemma dyad_difference (X Y i : ℕ) (F : ℕ→ℕ→ℂ) :
    (∑ j∈Ioc X Y,∑ k∈Ioc X Y,if lane j k = i then F j k else 0) =
    (∑ j∈Ioc X (dyadLimit Y (i+1)),∑ k∈Ioc X (dyadLimit Y (i+1)),F j k) -
      (∑ j∈Ioc X (dyadLimit Y i),∑ k∈Ioc X (dyadLimit Y i),F j k) := by
  rw [dyad_prefix,dyad_prefix,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  split_ifs <;> first | omega | simp

lemma dyad_log (N : ℕ) : ((Nat.log 2 N + 1:ℕ):ℝ) ≤ 1+2*Real.log N := by
  have hb := Real.natLog_le_logb N 2
  change ((Nat.log 2 N:ℕ):ℝ) ≤ Real.log N / Real.log 2 at hb
  have hhalf : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₂ := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hb
  have h₃ := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N))
  push_cast
  linarith

theorem dyad_est {N R h X : ℕ} {B : ℝ} (hh : 0 < h) (hr : R ≤ N) (hb : 0 ≤ B)
    (f : ℕ→ℕ→ℕ→ℂ)
    (hf : ∀ i : ℕ, h*bucketSize i ≤ 2*R → ∀ y : ℕ, y ≤ R/h →
      ‖∑ j∈Ioc X y,∑ k∈Ioc X y,f i j k‖ ≤ B) :
    ‖∑ j∈Ioc X (R/h),∑ k∈Ioc X (R/h),f (lane j k) j k‖ ≤
      6*(1+Real.log N)*B := by
  let I := Ioc X (R/h)
  let M := Nat.log 2 N + 1
  let layer (i : ℕ) := ∑ j∈I,∑ k∈I,if lane j k = i then f i j k else 0
  have hm (j : ℕ) (hj : j∈I) (k : ℕ) (hk : k∈I) : max j k ≤ R/h :=
    max_le (mem_Ioc.mp hj).2 (mem_Ioc.mp hk).2
  have he : (∑ j∈I,∑ k∈I,f (lane j k) j k) = ∑ i∈range M,layer i := by
    unfold layer
    rw [sum_comm (s:=range M)]
    apply sum_congr rfl
    intro j hj
    rw [sum_comm (s:=range M)]
    apply sum_congr rfl
    intro k hk
    have hu : lane j k ∈ range M := mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right ((hm j hj k hk).trans ((Nat.div_le_self R h).trans hr))))
    simp [hu]
  have hl (i : ℕ) : ‖layer i‖ ≤ 2*B := by
    by_cases hi : h*bucketSize i ≤ 2*R
    · unfold layer I
      rw [dyad_difference]
      exact (norm_sub_le _ _).trans ((add_le_add
        (hf i hi _ (min_le_left _ _)) (hf i hi _ (min_le_left _ _))).trans_eq (two_mul B).symm)
    · have hz : layer i = 0 := by
        apply sum_eq_zero
        intro j hj
        apply sum_eq_zero
        intro k hk
        apply ite_eq_right
        intro hv
        have h₁ : 0 < max j k :=
          ((Nat.zero_le X).trans_lt (mem_Ioc.mp hj).1).trans_le (le_max_left _ _)
        have h₂ := (Nat.le_div_iff_mul_le hh).mp (hm j hj k hk)
        apply hi
        rw [←hv]
        calc
          _ ≤ h*(2*max j k) := Nat.mul_le_mul_left _ (lane_size h₁).2
          _ = 2*(max j k*h) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h₂
      rw [hz,norm_zero]
      positivity
  rw [he]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun i _=>hl i)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have hlog := Real.log_natCast_nonneg N
  have hM : (M:ℝ)*2 ≤ 6*(1+Real.log N) := by
    unfold M
    linarith only [dyad_log N,hlog]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hM hb

#print axioms dyad_difference
#print axioms dyad_est
end ChenFlux
