/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasRed

namespace ChenNarrowColor
open Finset
open scoped Classical
set_option maxHeartbeats 350000

lemma cost_weaken {a H L K Z : ℝ} (ha : 0<a) (hH : 0<H) (hL : 0<L) (hk : 0≤K)
    (hk' : K≤L^10) (h : a^2*H^2/(16*L^32)≤K^2*Z) :
    a^2*H^2/(16*L^52) ≤ Z := by
  have hz : 0<Z := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (sq_nonneg _)
  have h₅ := h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hk' 2) hz.le)
  apply (mul_le_mul_iff_right₀ (show 0<(L^10)^2 by positivity)).mp
  apply le_trans _ h₅
  apply le_of_eq
  field_simp <;> ring

theorem partition (hc : colorLaw) {X : Finset ℕ} (f : ℕ→ℕ→ℝ)
    {a H L : ℝ} (ha : 0<a) (hh : 0<H) (hl : 1≤L)
    (ht : ∀ r∈X, (2:ℝ)^r.primeFactors.card ≤ L^10)
    (htest : a^2*H^2/(16*L^32) ≤ crossTest X f) :
    ∃ U⊆X, ∃ V⊆X, (∀ r∈U, ∀ s∈V,Disjoint r.primeFactors s.primeFactors) ∧
      a^2*H^2/(16*L^52) ≤ ∑ r∈U,∑ s∈V,f r s := by
  let K := ⌊L^10⌋₊
  have hL : 0<L := by linarith
  have hk : 0<K := by
    change 1≤⌊L^10⌋₊
    exact Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ hl)
  have hk' : (K:ℝ) ≤ L^10 := Nat.floor_le (by positivity)
  have hw (r : ℕ) (hr : r∈X) : tintCost r ≤ K := by
    change tintCost r≤⌊L^10⌋₊
    apply Nat.le_floor
    rw [tintCost,Nat.cast_pow,Nat.cast_ofNat]
    exact ht r hr
  obtain ⟨U,hu,V,hv,hd,h₂⟩ := red_blue hc f hk hw
  exact ⟨U,hu,V,hv,hd,cost_weaken ha hh hL (Nat.cast_nonneg K) hk' (htest.trans h₂)⟩

#print axioms partition
end ChenNarrowColor
