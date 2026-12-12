/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitMixed
import ShortIntervalChenAqAnalyticUnitZero

/-! Individual incomplete-period errors for each of the lower-cost terms. -/
namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 640000

noncomputable def hit (m u i : ℕ) : ℝ := if Nat.ModEq m i u then 1 else 0
noncomputable def main (m i : ℕ) : ℝ := if i.Coprime m then 1/(m.totient:ℝ) else 0
noncomputable def price (m : ℕ) := (m.divisors.card:ℝ)/m.totient

variable {m s k N p i : ℕ}

lemma row_target [NeZero m] (hp : p.Coprime m) (hN : N.Coprime m) (hl : p*i ≤ N) :
    row N m (p*i) = hit m (repr (root hp hN)) i - main m i := by
  have he : m∣N-p*i ↔ Nat.ModEq m i (repr (root hp hN)) := by
    rw [←Nat.modEq_iff_dvd' hl]
    exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hp.symm
      (h.trans (solution hp hN).symm),fun h => (h.mul_left p).trans (solution hp hN)⟩
  have hu : (p*i).Coprime m ↔ i.Coprime m := Nat.coprime_mul_iff_left.trans (and_iff_right hp)
  simp only [row,hit,main,he,hu]

lemma mixed_error (hm : 0 < m) (hs : 0 < s) (h : m.Coprime s)
    (hk : k.Coprime (m*s)) (c u B L : ℕ) :
    |(∑ j∈Ioc B (B+L),hit m u (c+k*j)*main s (c+k*j)) - (L:ℝ)/(m*s)| ≤ price s := by
  have hφ : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  have he (j : ℕ) : hit m u (c+k*j)*main s (c+k*j) =
      (if Nat.ModEq m (c+k*j) u ∧ (c+k*j).Coprime s then (1:ℝ) else 0)/s.totient := by
    unfold hit main
    by_cases ha : Nat.ModEq m (c+k*j) u <;> by_cases hb : (c+k*j).Coprime s <;>
      simp [ha,hb]
    split_ifs
    rw [one_div]
  simp_rw [he]
  rw [←sum_div,div_sub' hφ.ne',mul_comm (s.totient:ℝ) ((L:ℝ)/(m*s)),abs_div,abs_of_pos hφ]
  exact div_le_div_of_nonneg_right (mixed_count hm hs h hk c u B L) hφ.le

lemma main_error (hm : 0 < m) (hs : 0 < s) (h : m.Coprime s)
    (hk : k.Coprime (m*s)) (c B L : ℕ) :
    |(∑ j∈Ioc B (B+L),main m (c+k*j)*main s (c+k*j)) - (L:ℝ)/(m*s)| ≤ price (m*s) := by
  have hφ : (0:ℝ) < (m*s).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hm hs)
  have he (j : ℕ) : main m (c+k*j)*main s (c+k*j) =
      (if (c+k*j).Coprime (m*s) then (1:ℝ) else 0)/(m*s).totient := by
    unfold main
    rw [Nat.totient_mul h,Nat.cast_mul]
    by_cases ha : (c+k*j).Coprime m <;> by_cases hb : (c+k*j).Coprime s <;>
      simp [Nat.coprime_mul_iff_right,ha,hb]
    rw [ite_eq_left hb,ite_eq_left ha,ite_eq_left (And.intro ha hb)]
    ring
  have h' := unit_count (Nat.mul_pos hm hs) hk c B L
  rw [Nat.cast_mul] at h'
  simp_rw [he]
  rw [←sum_div,div_sub' hφ.ne',mul_comm ((m*s).totient:ℝ) ((L:ℝ)/(m*s)),abs_div,abs_of_pos hφ]
  exact div_le_div_of_nonneg_right h' hφ.le

#print axioms mixed_error
#print axioms main_error
end ChenAqUnit.Crt
