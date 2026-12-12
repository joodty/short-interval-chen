/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaProgression
import ShortIntervalChenNovaVaughanSuffix
import ShortIntervalChenAqAnalyticUnitBase

namespace ChenAtlasV
open Filter Finset Real ChenNovaTypeI ChenNovaVaughan ChenAqUnit
open scoped Classical Topology
set_option maxHeartbeats 800000

lemma residue {q k b : ℕ} (hk : k<q) : q ∣ b+(q-k) ↔ b%q=k := by
  have hq : 0<q := by omega
  let : NeZero q := ⟨hq.ne'⟩
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_sub hk.le,ZMod.natCast_self,
    zero_sub,←sub_eq_add_neg,sub_eq_zero]
  constructor
  · intro h
    have he := congrArg ZMod.val h
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hk] using he
  · intro h
    rw [←h,ZMod.natCast_mod]

lemma unit_indicator (q b : ℕ) (hq : 0<q) :
    (if b.Coprime q then (1:ℝ) else 0) =
      ∑ k∈(range q).filter q.Coprime, if q∣b+(q-k) then (1:ℝ) else 0 := by
  have he : q.Coprime (b%q) ↔ b.Coprime q := by
    rw [Nat.coprime_comm]
    simp only [Nat.coprime_iff_gcd_eq_one,(Nat.mod_modEq b q).gcd_eq]
  by_cases hc : b.Coprime q
  · have hk := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt b hq),he.mpr hc⟩
    rw [sum_eq_single_of_mem (b%q) hk]
    · simp [hc,(residue (Nat.mod_lt b hq)).mpr rfl]
    · intro k hkn hne
      exact ite_eq_right (fun h => hne ((residue (mem_range.mp (mem_filter.mp hkn).1)).mp h).symm)
  · rw [ite_eq_right hc]
    symm
    apply sum_eq_zero
    intro k hk
    apply ite_eq_right
    intro h
    have he' := (residue (mem_range.mp (mem_filter.mp hk).1)).mp h
    exact hc (he.mp (he'.symm ▸ (mem_filter.mp hk).2))

lemma unit_mean (L R q : ℕ) (hq : 0<q) (hl : L≤R) :
    |(∑ b∈Ioc L R, if b.Coprime q then (1:ℝ) / q.totient else 0) -
      ((R-L:ℕ):ℝ)/q| ≤ 1 := by
  let S := (range q).filter q.Coprime
  let a (k : ℕ) := (((Ioc L R).filter (fun b => q∣b+(q-k))).card:ℝ)
  let t := ((R-L:ℕ):ℝ)/q
  have hS : S.card=q.totient := (Nat.totient_eq_card_coprime q).symm
  have hp : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have he : (∑ b∈Ioc L R, if b.Coprime q then (1:ℝ) / q.totient else 0) =
      (∑ k∈S, a k) / q.totient := by
    have he' : (∑ k∈S,a k) = ∑ b∈Ioc L R, if b.Coprime q then (1:ℝ) else 0 := by
      simp_rw [unit_indicator q _ hq]
      rw [sum_comm (s:=Ioc L R)]
      apply sum_congr rfl
      intro k _
      simp [a]
    rw [he',sum_div]
    apply sum_congr rfl
    intro b _
    split <;> simp
  rw [he]
  change |(∑ k∈S, a k) / q.totient - t| ≤ 1
  rw [show (∑ k∈S,a k) / (q.totient:ℝ) - t =
    ((∑ k∈S,a k) - t*q.totient)/q.totient by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  have hconst : t*q.totient=∑ _k∈S,t := by rw [sum_const,nsmul_eq_mul,hS,mul_comm]
  rw [hconst,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun k (_ : k∈S) => count_err L R (q-k) q hq hl)).trans_eq
      (by rw [sum_const,nsmul_eq_mul,hS,mul_one]))

#print axioms unit_mean
end ChenAtlasV
