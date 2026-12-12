/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenOrbit
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 1200000

def bottom (i : ℕ) := 2^i
def ceiling (i : ℕ) := 2^(i+1)-1

def band (S : Finset ℕ) (i : ℕ) :=
  S.filter (fun d => bottom i≤d ∧ d≤ceiling i)

lemma ceiling_gt (i : ℕ) : 0<ceiling i := by
  have h : 0<(2:ℕ)^i := by positivity
  unfold ceiling
  rw [pow_succ]
  omega

lemma band_eq {S : Finset ℕ} (hs : ∀ d∈S,0<d) (i : ℕ) :
    band S i = S.filter (fun d => Nat.log 2 d=i) := by
  apply filter_congr
  intro d hd
  have h₁ : Nat.log 2 d< i ↔ d<2^i := Nat.log_lt_iff_lt_pow (by decide) (hs d hd).ne'
  have h₂ : Nat.log 2 d< i+1 ↔ d<2^(i+1) := Nat.log_lt_iff_lt_pow (by decide) (hs d hd).ne'
  have h₃ : 0<(2:ℕ)^(i+1) := by positivity
  unfold bottom ceiling
  omega

lemma band_sum {S : Finset ℕ} {N : ℕ} (hs : S ⊆ Icc 1 N) (f : ℕ→ℝ) :
    (∑ i∈range (Nat.log 2 N+1),∑ d∈band S i, f d) = ∑ d∈S, f d := by
  have h (d : ℕ) (hd : d∈S) : 0<d := (mem_Icc.mp (hs hd)).1
  simp_rw [band_eq h]
  apply sum_fiberwise_of_maps_to
  intro d hd
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (hs hd)).2))

lemma harvest {N : ℕ} (F : ℕ→ℝ) :
    ∃ i∈range (Nat.log 2 N+1), (∑ j∈range (Nat.log 2 N+1),F j) ≤
      ((Nat.log 2 N+1:ℕ):ℝ)*F i := by
  obtain ⟨i,hi,h⟩ := exists_max_image (range (Nat.log 2 N+1)) F
    ⟨0,mem_range.mpr (by omega)⟩
  exact ⟨i,hi,(sum_le_sum h).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])⟩

#print axioms band_sum
#print axioms harvest
end ChenOrbit
