/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTSignal

/-! A translation estimate over arbitrary sets of incongruent starting
points. The length can depend on the starting point. -/
namespace ChenOrbitAbel.CRT
open Finset
open scoped Classical
set_option maxHeartbeats 670000

variable {m s k N p t c J K : ℕ} {C : Finset ℕ}

theorem one_window (hm : 0 < m) (hs : 0 < s) (hc : m.Coprime s) (hk : k.Coprime (m*s))
    (hj : J ≤ m*s) : |exactPhase N p t m s c k J| ≤ 4 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero s := ⟨hs.ne'⟩
  apply (exact_majorant hc hk).trans
  apply mass_sub
  intro i hi j hj' he
  exact trace_inj hc hk c ((mem_range.mp hi).trans_le hj) ((mem_range.mp hj').trans_le hj) he

lemma origin_injection [NeZero m] [NeZero s] (hc : m.Coprime s)
    (hi : ∀ a∈C, ∀ b∈C, Nat.ModEq (m*s) a b → a=b) (k j : ℕ) :
    Set.InjOn (fun c => trace m s c k j) C := by
  intro a ha b hb he
  have h₁ : Nat.ModEq m (a+k*j) (b+k*j) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (congrArg Prod.fst he)
  have h₂ : Nat.ModEq s (a+k*j) (b+k*j) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (congrArg Prod.snd he)
  exact hi a ha b hb (Nat.ModEq.add_right_cancel' (k*j)
    ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁,h₂⟩))

theorem shift_l1 (hm : 0 < m) (hs : 0 < s) (hc : m.Coprime s) (hk : k.Coprime (m*s))
    (hi : ∀ a∈C, ∀ b∈C, Nat.ModEq (m*s) a b → a=b)
    (len : ℕ→ℕ) (hl : ∀ a∈C,len a ≤ K) :
    (∑ a∈C,|exactPhase N p t m s a k (len a)|) ≤ 4*K := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero s := ⟨hs.ne'⟩
  let u := (target N p m:ZMod m)
  let v := (target N t s:ZMod s)
  calc
    _ ≤ ∑ a∈C, ∑ j∈range K,magnitude u v (trace m s a k j) := by
      apply sum_le_sum
      intro a ha
      apply (exact_majorant hc hk).trans
      exact sum_le_sum_of_subset_of_nonneg (range_mono (hl a ha))
        (fun _ _ _ => magnitude_nn _ _ _)
    _ ≤ _ := by
      rw [sum_comm]
      exact (sum_le_sum (fun j (_ : j∈range K) =>
        mass_sub u v _ (origin_injection hc hi k j))).trans_eq
          (by rw [sum_const,nsmul_eq_mul,card_range,mul_comm])

theorem shift_l2 (hm : 0 < m) (hs : 0 < s) (hc : m.Coprime s) (hk : k.Coprime (m*s))
    (hi : ∀ a∈C, ∀ b∈C, Nat.ModEq (m*s) a b → a=b)
    (len : ℕ→ℕ) (hl : ∀ a∈C,len a ≤ K) (hK : K ≤ m*s) :
    (∑ a∈C,(exactPhase N p t m s a k (len a))^2) ≤ 16*K := by
  calc
    _ ≤ 4*∑ a∈C,|exactPhase N p t m s a k (len a)| := by
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      rw [←sq_abs,sq]
      exact mul_le_mul_of_nonneg_right (one_window hm hs hc hk ((hl a ha).trans hK))
        (abs_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (shift_l1 hm hs hc hk hi len hl)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

#print axioms one_window
#print axioms shift_l1
#print axioms shift_l2
end ChenOrbitAbel.CRT
