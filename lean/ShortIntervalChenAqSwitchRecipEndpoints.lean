/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchRecip
import ShortIntervalChenNovaProgression

/-! Exact endpoint reciprocity. The extra shift by N makes every
auxiliary floor nonnegative, including when the modulus p is one. -/
namespace ChenAqRecip
open Finset
open scoped Classical
set_option maxHeartbeats 1300000

lemma shift_exists (N : ℕ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    ∃ k : ℕ, p*k+N = N*q*(inv p q+p) := by
  let : NeZero p := ⟨hp.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime q p).mpr hc.symm
  have ht : N ≤ N*q*(inv p q+p) :=
    (Nat.le_mul_of_pos_right N hq).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hd : p ∣ N*q*(inv p q+p)-N := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_add,inv_cast,ZMod.natCast_self,add_zero,mul_assoc,ZMod.mul_inv_of_unit _ hu,
      mul_one,sub_self]
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,by omega⟩

lemma shift_test {N p q b k : ℕ} (hc : p.Coprime q)
    (hk : p*k+N = N*q*(inv p q+p)) (he : p*b ≤ N) :
    q ∣ N-p*b ↔ q ∣ b+k := by
  have ht : q ∣ p*k+N := hk.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left q N) _
  have hu : N-p*b + p*(b+k) = p*k+N := by rw [mul_add];omega
  constructor
  · intro h
    apply hc.symm.dvd_of_dvd_mul_left
    exact (show p*(b+k)=p*k+N-(N-p*b) by omega).symm ▸ Nat.dvd_sub ht h
  intro h
  have h' : q ∣ p*(b+k) := dvd_mul_of_dvd_right h _
  exact (show N-p*b=p*k+N-p*(b+k) by omega).symm ▸ Nat.dvd_sub ht h'

lemma phase_shift {N p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hk : p*k+N = N*q*(inv p q+p)) (Z : ℕ) :
    phase N Z p q + N = ((Z:ℝ)+k*p)/(q*p) := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have ht : (p:ℝ)*k+N=N*(q:ℝ)*(inv p q+p) := by exact_mod_cast hk
  unfold phase
  field_simp
  linarith only [ht]

lemma floor_shift {N p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hk : p*k+N = N*q*(inv p q+p)) (Z : ℕ) :
    ⌊phase N Z p q⌋ = (((Z/p+k)/q:ℕ):ℤ) - N := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  let j := (Z/p+k)/q
  have hlo : j*(q*p) ≤ Z+k*p := by
    rw [←mul_assoc]
    apply (Nat.mul_le_mul_right _ (Nat.div_mul_le_self (Z/p+k) q)).trans
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self Z p) _
  have hhi : Z+k*p < (j+1)*(q*p) := by
    have hs : Z < (Z/p+1)*p := by rw [mul_comm];exact Nat.lt_mul_div_succ _ hp
    have ht : Z/p+k < (j+1)*q := by rw [mul_comm];exact Nat.lt_mul_div_succ _ hq
    rw [←mul_assoc]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right p (Nat.succ_le_of_lt ht))
    rw [Nat.succ_eq_add_one,add_right_comm,add_mul]
    omega
  have hl : (j:ℝ) ≤ phase N Z p q + N := by
    rw [phase_shift hp hq hk,le_div_iff₀ (mul_pos hq' hp')]
    exact_mod_cast hlo
  have hu : phase N Z p q + N < (j:ℝ)+1 := by
    rw [phase_shift hp hq hk,div_lt_iff₀ (mul_pos hq' hp')]
    exact_mod_cast hhi
  rw [Int.floor_eq_iff]
  push_cast
  change (j:ℝ) - N ≤ _ ∧ _ < (j:ℝ) - N + 1
  constructor <;> linarith only [hl,hu]

theorem endpoints {N L R p q : ℕ} (hl : L ≤ R) (he : R ≤ N)
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    (((Ioc (L/p) (R/p)).filter (fun b => q ∣ N-p*b)).card:ℝ) -
      ((R:ℝ)-L)/p/q = Int.fract (phase N L p q) - Int.fract (phase N R p q) := by
  obtain ⟨k,hk⟩ := shift_exists N hp hq hc
  have hs : (Ioc (L/p) (R/p)).filter (fun b => q ∣ N-p*b) =
      (Ioc (L/p) (R/p)).filter (fun b => q ∣ b+k) := by
    apply filter_congr
    intro b hb
    exact shift_test hc hk ((Nat.mul_le_mul_left p (mem_Ioc.mp hb).2).trans
      ((Nat.mul_div_le R p).trans he))
  have hlr : L/p ≤ R/p := Nat.div_le_div_right hl
  have ht := ChenNovaTypeI.counts (L/p+k) (R/p+k) q (Nat.add_le_add_right hlr _)
  have ht' : ((((Ioc (L/p+k) (R/p+k)).filter (q ∣ ·)).card:ℕ):ℝ) +
      (((L/p+k)/q:ℕ):ℝ) = (((R/p+k)/q:ℕ):ℝ) := by exact_mod_cast ht
  rw [hs,ChenNovaTypeI.shifted,Int.fract,Int.fract,floor_shift hp hq hk,floor_shift hp hq hk]
  simp only [Int.cast_sub,Int.cast_natCast]
  unfold phase
  simp only [div_eq_mul_inv]
  linarith only [ht']

#print axioms shift_exists
#print axioms floor_shift
#print axioms endpoints
end ChenAqRecip
