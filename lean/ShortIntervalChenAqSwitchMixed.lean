/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasRow

/-! Mixed atom/unit averages for coprime moduli. A single CRT class
has discrepancy at most one, even on an incomplete interval. -/
namespace ChenAqMixed
open Finset ChenNovaTypeI ChenAqUnit ChenAtlasV
open scoped Classical
set_option maxHeartbeats 1300000
noncomputable section

def hit (N r n : ℕ) : ℝ := if r ∣ N-n then 1 else 0
def mean (m n : ℕ) : ℝ := if n.Coprime m then 1/(m.totient:ℝ) else 0

lemma compatible {r m : ℕ} (hc : r.Coprime m) (j k : ℕ) :
    ∃ l : ℕ, ∀ b : ℕ, r∣b+j ∧ m∣b+k ↔ r*m∣b+l := by
  let l : ℕ := Nat.chineseRemainder hc j k
  have hr : l%r=j%r := (Nat.chineseRemainder hc j k).property.1
  have hm : l%m=k%m := (Nat.chineseRemainder hc j k).property.2
  refine ⟨l,fun b => ?_⟩
  have h₁ : r∣b+l ↔ r∣b+j := by
    simp only [Nat.dvd_iff_mod_eq_zero,Nat.add_mod b,hr]
  have h₂ : m∣b+l ↔ m∣b+k := by
    simp only [Nat.dvd_iff_mod_eq_zero,Nat.add_mod b,hm]
  rw [←h₁,←h₂]
  exact ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,fun h =>
    ⟨dvd_trans (dvd_mul_right r m) h,dvd_trans (dvd_mul_left m r) h⟩⟩

lemma residue_mass {N a r m L R : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hc : r.Coprime m) (ha : r.Coprime a) (hl : L ≤ R) (he : a*R ≤ N) (k : ℕ) :
    |(∑ b∈Ioc L R, hit N r (a*b)*(if m∣b+k then (1:ℝ) else 0)) -
      ((R-L:ℕ):ℝ)/(r*m:ℕ)| ≤ 1 := by
  obtain ⟨j,hj⟩ := translate N a r hr ha
  obtain ⟨l,hll⟩ := compatible hc j k
  have hh : (∑ b∈Ioc L R, hit N r (a*b)*(if m∣b+k then (1:ℝ) else 0)) =
      (((Ioc L R).filter (fun b => r*m∣b+l)).card:ℝ) := by
    rw [←mul_one ((((Ioc L R).filter (fun b => r*m∣b+l)).card):ℝ),←nsmul_eq_mul,
      ←sum_const,sum_filter]
    apply sum_congr rfl
    intro b hb
    simp only [hit,hj b ((Nat.mul_le_mul_left a (mem_Ioc.mp hb).2).trans he),←hll]
    split_ifs <;> norm_num <;> tauto
  rw [hh]
  exact count_err L R l (r*m) (Nat.mul_pos hr hm) hl

lemma mixed_mean {N a r m L R : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hc : r.Coprime m) (ha : r.Coprime a) (hb : m.Coprime a)
    (hl : L ≤ R) (he : a*R ≤ N) :
    |(∑ b∈Ioc L R, hit N r (a*b)*mean m (a*b)) - ((R-L:ℕ):ℝ)/(r*m:ℕ)| ≤ 1 := by
  let S := (range m).filter m.Coprime
  let F (k : ℕ) := ∑ b∈Ioc L R, hit N r (a*b)*(if m∣b+(m-k) then (1:ℝ) else 0)
  let t := ((R-L:ℕ):ℝ)/(r*m:ℕ)
  have hS : S.card=m.totient := (Nat.totient_eq_card_coprime m).symm
  have hp : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hh : ∑ b∈Ioc L R, hit N r (a*b)*mean m (a*b) = (∑ k∈S, F k) / m.totient := by
    unfold F
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro b _
    rw [←mul_sum,←unit_indicator m b hm]
    simp only [mean,Nat.coprime_mul_iff_left]
    have hba := hb.symm
    split_ifs <;> first | tauto | ring
  rw [hh]
  change |(∑ k∈S,F k) / m.totient - t| ≤ 1
  rw [show (∑ k∈S,F k) / (m.totient:ℝ) - t =
    ((∑ k∈S,F k) - t*m.totient)/m.totient by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  have hconst : t*m.totient=∑ _k∈S,t := by rw [sum_const,nsmul_eq_mul,hS,mul_comm]
  rw [hconst,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun k (_ : k∈S) => residue_mass hr hm hc ha hl he (m-k))).trans_eq
      (by rw [sum_const,nsmul_eq_mul,hS,mul_one]))

#print axioms compatible
#print axioms mixed_mean
end
end ChenAqMixed
