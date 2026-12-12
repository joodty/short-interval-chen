/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Powers of two strictly above the larger coordinate. -/
namespace ChenFlux

def bucketSize (i : ℕ) := 2^(i+1)
def lane (j k : ℕ) := Nat.log 2 (max j k)

lemma lane_size {j k : ℕ} (hj : 0 < max j k) :
    max j k < bucketSize (lane j k) ∧ bucketSize (lane j k) ≤ 2*max j k := by
  unfold bucketSize lane
  refine ⟨Nat.lt_pow_succ_log_self (by decide : 1 < 2) _,?_⟩
  rw [pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hj.ne')

#print axioms lane_size
end ChenFlux
