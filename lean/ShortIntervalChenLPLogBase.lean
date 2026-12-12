/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchRecipAnyRows

/-! A common endpoint expansion of the Vaughan logarithm. The lower
restriction p ≤ z is absorbed into the coefficient, so the log term
costs a single batch, without a logarithmic loss. -/

namespace ChenLPLog
open Finset ArithmeticFunction ChenAtlasV ChenNovaVaughan ChenAqUnit ChenAqRecip
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1400000
noncomputable section
variable {N L R W V₀ q p b : ℕ} {Q X : Finset ℕ} {U : ℕ → ℕ} {B : ℝ}

def coeff (N z p : ℕ) : ℝ := if p ≤ z then (μ p:ℝ) * Real.log N else 0

lemma coeff_le (N z p : ℕ) : |coeff N z p| ≤ Real.log N := by
  have hn := Real.log_natCast_nonneg N
  unfold coeff
  split
  · rw [abs_mul,abs_of_nonneg hn]
    exact mul_le_of_le_one_left hn (mu_le _)
  · rw [abs_zero]
    exact hn

lemma log_interval (hp : 0<p) (hb : 0<b) :
    (∑ z∈Ico p (p*b),increment z) = Real.log b := by
  have h : p≤p*b := le_mul_of_one_le_right (Nat.zero_le _) hb
  rw [sum_Ico_eq_sub _ h,increment_total,increment_total,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]
  ring

lemma entry (N q : ℕ) (hp : 0<p) (hb : b∈Ioc (L/p) (R/p)) :
    Real.log N * (row N q (p*b) * (μ p:ℝ) * Real.log b) =
      ∑ z∈range R,if z<p*b then increment z * (coeff N z p * row N q (p*b)) else 0 := by
  have hn := (mem_Ioc.mp ((row_iff L R hp).mp hb)).2
  have hb₀ := (Nat.zero_le _).trans_lt (mem_Ioc.mp hb).1
  rw [←sum_filter]
  have hx : (range R).filter (fun z => z<p*b) = range (p*b) := by
    ext z
    simp only [mem_filter,mem_range]
    omega
  rw [hx]
  have he : (range (p*b)).filter (fun z => p≤z) = Ico p (p*b) := by
    ext z
    simp only [mem_filter,mem_range,mem_Ico]
    tauto
  rw [←log_interval hp hb₀,←he,sum_filter,mul_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  unfold coeff
  split <;> ring

lemma row_expand (N q L R : ℕ) (hp : 0<p) :
    Real.log N * (∑ b∈Ioc (L/p) (R/p), row N q (p*b) * (μ p:ℝ) * Real.log b) =
      ∑ z∈range R,increment z * (coeff N z p *
        ∑ b∈Ioc ((max L z)/p) (R/p),row N q (p*b)) := by
  rw [mul_sum,sum_congr rfl (fun _ hb => entry N q hp hb),sum_comm]
  apply sum_congr rfl
  intro z _
  have he : (Ioc (L/p) (R/p)).filter (fun b => z<p*b) =
      Ioc ((max L z)/p) (R/p) := by
    ext b
    rw [mem_filter,row_iff L R hp,row_iff _ R hp,mem_Ioc,mem_Ioc,max_lt_iff]
    tauto
  rw [←sum_filter,he,mul_sum,mul_sum]

def large (N q L R : ℕ) (X : Finset ℕ) :=
  ∑ p∈X,∑ b∈Ioc (L/p) (R/p), row N q (p*b) * (μ p:ℝ) * Real.log b

theorem expand (N q L R : ℕ) (hx : ∀ p∈X,0<p) :
    Real.log N * large N q L R X =
      ∑ z∈range R,increment z * batch N q (max L z) R X (coeff N z) := by
  unfold large batch
  rw [mul_sum,sum_congr rfl (fun p hp => row_expand N q L R (hx p hp)),sum_comm]
  apply sum_congr rfl
  intro z _
  rw [mul_sum]

theorem split_box (N q L R : ℕ) (u : ℕ) (hu : u≤W) (hw : W≤R) :
    box L R 0 (min u R) 0 (fun i => (μ i:ℝ)) (fun j => Real.log j) (row N q) =
    box L R 0 (min (min u V₀) R) 0 (fun i => (μ i:ℝ)) (fun j => Real.log j) (row N q) +
      large N q L R ((Ioc V₀ W).filter (fun p => p≤u)) := by
  have h₁ : (Ioc 0 (min u R)).filter (fun p => p≤V₀) = Ioc 0 (min (min u V₀) R) := by
    ext p
    simp only [mem_Ioc,mem_filter]
    omega
  have h₂ : (Ioc 0 (min u R)).filter (fun p => ¬p≤V₀) =
      (Ioc V₀ W).filter (fun p => p≤u) := by
    ext p
    simp only [mem_Ioc,mem_filter]
    omega
  simp only [ChenNovaVaughan.box,Nat.zero_max,large]
  rw [←h₁,←h₂,sum_filter_add_sum_filter_not]

#print axioms expand
#print axioms split_box
end
end ChenLPLog
