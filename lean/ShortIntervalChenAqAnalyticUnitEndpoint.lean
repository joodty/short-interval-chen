/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitIncomplete

/-! Exact endpoint form. The residue w is chosen once for all windows. -/
namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 650000

lemma floor_cast (x q : ℕ) :
    Int.fract ((x:ℝ)/q) = (x:ℝ)/q - ((x/q:ℕ):ℝ) := by
  rw [Int.fract,Int.floor_div_natCast,Int.floor_natCast,Int.ofNat_ediv_ofNat]
  norm_cast

lemma rounded (q w B L : ℕ) :
    (∑ j∈Ioc B (B+L), if q∣j+w then (1:ℝ) else 0) - (L:ℝ)/q =
      Int.fract (((B+w:ℕ):ℝ)/q) - Int.fract (((B+L+w:ℕ):ℝ)/q) := by
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,ChenNovaTypeI.shifted,
    floor_cast,floor_cast]
  have hc := ChenNovaTypeI.counts (B+w) (B+L+w) q (by omega)
  have ht : (((Ioc (B+w) (B+L+w)).filter (q∣·)).card:ℝ) + (((B+w)/q:ℕ):ℝ) =
      (((B+L+w)/q:ℕ):ℝ) := by exact_mod_cast hc
  rw [←ht]
  push_cast
  ring

noncomputable def oscillation (q w B L : ℕ) : ℝ :=
  Int.fract (((B+w:ℕ):ℝ)/q) - Int.fract (((B+L+w:ℕ):ℝ)/q)

theorem endpoint_error {m s N p t k c : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hc : m.Coprime s)
    (hp : p.Coprime m) (ht : t.Coprime s)
    (hN : N.Coprime m) (hN' : N.Coprime s) (hk : k.Coprime (m*s)) :
    ∃ w : ℕ, ∀ B L : ℕ, p*(c+k*(B+L)) ≤ N → t*(c+k*(B+L)) ≤ N →
    |(∑ j∈Ioc B (B+L), row N m (p*(c+k*j))*row N s (t*(c+k*j))) -
      oscillation (m*s) w B L| ≤ price s + price m + price (m*s) := by
  obtain ⟨w,hw⟩ := incomplete (c:=c) hm hs hc hp ht hN hN' hk
  refine ⟨w,?_⟩
  intro B L hp' ht'
  unfold oscillation
  rw [←rounded,Nat.cast_mul]
  exact hw B L hp' ht'

#print axioms endpoint_error
end ChenAqUnit.Crt
