/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTMass
import ShortIntervalChenAqAnalyticSawGrouped

/-! Bounds for a centered row restricted to a second congruence.
The modulus on the outer progression need not be squarefree. -/
namespace ChenOrbitAbel.CRT
open Finset ChenAqUnit
open scoped Classical
set_option maxHeartbeats 710000
noncomputable section

def amp (N q y : ℕ) : ℝ :=
  if h : 0 < q then
    let _ : NeZero q := ⟨h.ne'⟩
    ‖signal (N:ZMod q) (y:ZMod q)‖
  else 0

lemma amp_val {q : ℕ} [NeZero q] (N y : ℕ) : amp N q y = ‖signal (N:ZMod q) (y:ZMod q)‖ := by
  simp [amp,NeZero.pos q]

def mass (N m q y : ℕ) : ℝ := if Nat.ModEq m y N then amp N q y else 0

lemma amp_nn (N q y : ℕ) : 0 ≤ amp N q y := by
  by_cases h : 0 < q
  · let _ : NeZero q := ⟨h.ne'⟩
    rw [amp_val]
    exact norm_nonneg _
  · simp [amp,h]
lemma mass_nn (N m q y : ℕ) : 0 ≤ mass N m q y := by
  unfold mass
  split
  · exact amp_nn ..
  · exact le_rfl

lemma amp_eq {N y q : ℕ} [NeZero q] (hy : y ≤ N) : amp N q y = |row N q y| := by
  rw [amp_val]
  rw [←signal_nat,Complex.norm_real,Real.norm_eq_abs]
  unfold ChenAqUnit.Crt.hit ChenAqUnit.Crt.main row
  simp only [Nat.modEq_iff_dvd' hy]

lemma amp_le {q : ℕ} [NeZero q] (N y : ℕ) : amp N q y ≤ 1 := by
  rw [amp_val]
  rw [←signal_nat,Complex.norm_real,Real.norm_eq_abs]
  have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hl : (0:ℝ) ≤ 1/q.totient := by positivity
  have hh : (1:ℝ)/q.totient ≤ 1 := one_div_le_one_div_of_le zero_lt_one hφ |>.trans_eq (by norm_num)
  unfold ChenAqUnit.Crt.hit ChenAqUnit.Crt.main
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

lemma amp_unit {q N a j : ℕ} [NeZero q] (hn : N.Coprime q) (ha : ¬a.Coprime q) :
    amp N q (a*j) = 0 := by
  have h₁ : ¬(a*j).Coprime q := fun h => ha (Nat.coprime_mul_iff_left.mp h).1
  have h₂ : ¬Nat.ModEq q (a*j) N := fun h => h₁ (h.gcd_eq.trans hn)
  rw [amp_val]
  rw [←signal_nat,ChenAqUnit.Crt.hit,ChenAqUnit.Crt.main,ite_eq_right h₂,ite_eq_right h₁]
  simp

lemma inject_selected {m q N A a b k : ℕ} (hc : m.Coprime q)
    (hn : N.Coprime m) (ha : a.Coprime q) (hk : k.Coprime (m*q))
    {S : Finset ℕ} (hs : S ⊆ Ico A (A+m*q)) :
    Set.InjOn (fun j => ((a*(b+k*j):ℕ):ZMod q))
      (S.filter (fun j => Nat.ModEq m (a*(b+k*j)) N)) := by
  intro i hi j hj he
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  obtain ⟨hj,h₂⟩ := mem_filter.mp hj
  have hu : (a*(b+k*i)).Coprime m := h₁.gcd_eq.trans hn
  have h₃ : Nat.ModEq q (a*(b+k*i)) (a*(b+k*j)) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
  have hv := (Nat.coprime_mul_iff_left.mp hu).1.mul_right ha
  have h₄ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁.trans h₂.symm,h₃⟩
  have h₅ := Nat.ModEq.cancel_left_of_coprime hk.symm
    (Nat.ModEq.add_left_cancel' b (Nat.ModEq.cancel_left_of_coprime hv.symm h₄))
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp (hs hi)
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp (hs hj)
  rcases lt_trichotomy i j with hl|hl|hl
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp h₅)
    omega
  · exact hl
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp h₅.symm)
    omega

lemma short_mass {m q N A a b k : ℕ} [NeZero q] (hc : m.Coprime q)
    (hn : N.Coprime m) (hN : N.Coprime q) (hk : k.Coprime (m*q))
    {S : Finset ℕ} (hs : S ⊆ Ico A (A+m*q)) :
    (∑ j∈S,mass N m q (a*(b+k*j))) ≤ 2 := by
  unfold mass
  rw [←sum_filter]
  by_cases ha : a.Coprime q
  · have hi := inject_selected (b:=b) hc hn ha hk hs
    simp_rw [amp_val]
    rw [←sum_image hi (f:=fun y : ZMod q => ‖signal (N:ZMod q) y‖)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)).trans
      (signal_mass _)
  · simp [amp_unit hN ha]

#print axioms short_mass
end
end ChenOrbitAbel.CRT
