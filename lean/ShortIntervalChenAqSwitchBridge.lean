/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchCut
import ShortIntervalChenLPLog

/-! A common estimate for the unweighted progression batches handles
both Type I terms with independent, modulus-dependent cutoffs. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenTensor ChenNovaVaughan ChenAqUnit ChenAtlasV
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1600000
noncomputable section

theorem split_batch (N q L R : ℕ) {V₀ W : ℕ} (hv : V₀≤W) (c : ℕ→ℝ) :
    batch N q L R (Ioc 0 W) c =
      batch N q L R (Ioc 0 V₀) c + batch N q L R (Ioc V₀ W) c := by
  have ht : Ioc V₀ W ⊆ Ioc 0 W := by
    intro p hp
    rw [mem_Ioc] at hp ⊢
    omega
  have he : Ioc 0 W \ Ioc V₀ W = Ioc 0 V₀ := by
    ext p
    simp only [mem_sdiff,mem_Ioc]
    omega
  unfold batch
  rw [←he,sum_sdiff ht]

theorem second_bound {N L R V₀ W k : ℕ} {Q : Finset ℕ} {B : ℝ}
    (hl : L≤R) (he : R≤N) (hv : V₀≤W) (hw : W≤L)
    (hq : ∀ q∈Q,0<q ∧ q.Coprime N) (hk : Q.card<2^k)
    (hd : ∀ c : ℕ→ℝ, (∀ p∈Ioc V₀ W, |c p|≤Real.log N) →
      (∑ q∈Q, |batch N q L R (Ioc V₀ W) c|) ≤ B)
    (U V : ℕ→ℕ) (hu : ∀ q∈Q, U q*V q≤W) :
    (∑ q∈Q, |box L R 0 (min (U q*V q) R) 0 (alpha (U q) (V q)) (fun _ => 1) (row N q)|) ≤
      2*Real.log N*V₀*Q.card + (k:ℝ)^2*B := by
  have hx : Ioc V₀ W ⊆ Icc 1 N := by
    intro p hp
    rw [mem_Ioc] at hp
    rw [mem_Icc]
    omega
  have hm : Ioc 0 V₀ ⊆ Ioc 0 N := by
    intro p hp
    rw [mem_Ioc] at hp ⊢
    omega
  have hh : (∑ q∈Q, |batch N q L R (Ioc V₀ W) (alpha (U q) (V q))|) ≤ (k:ℝ)^2*B :=
    cut_alpha (F:=fun q p => ∑ b∈Ioc (L/p) (R/p), row N q (p*b)) hx hk hd U V
  apply le_trans _ (add_le_add le_rfl hh)
  rw [show 2*Real.log N*V₀*Q.card = ∑ _q∈Q, 2*(V₀:ℝ)*Real.log N by
    rw [sum_const,nsmul_eq_mul]; ring,←sum_add_distrib]
  apply sum_le_sum
  intro q hq'
  rw [extend_batch N q L (hu q hq') (hw.trans hl),split_batch _ _ _ _ hv]
  apply (abs_add_le _ _).trans
  have hs := missing (U:=U q) (V:=V q) hl he (hq q hq').1 (hq q hq').2 hm
  rw [Nat.card_Ioc,Nat.sub_zero] at hs
  exact add_le_add hs le_rfl

theorem bridge_window {N L R V₀ W k : ℕ} {Q : Finset ℕ} {B : ℝ}
    (hl : L≤R) (he : R≤N) (hg : 1≤Real.log N) (hv : V₀≤W) (hw : W≤L)
    (hq : ∀ q∈Q,0<q ∧ q.Coprime N) (hk : Q.card<2^k) (hb : 0≤B)
    (hd : ∀ Z : ℕ, L≤Z → Z≤R → ∀ c : ℕ→ℝ, (∀ p∈Ioc V₀ W, |c p|≤Real.log N) →
      (∑ q∈Q, |batch N q Z R (Ioc V₀ W) c|) ≤ B)
    (U V : ℕ→ℕ) (hu : ∀ q∈Q, 1≤U q ∧ 1≤V q ∧ U q*V q≤W) :
    (∑ q∈Q, |(∑ n∈Ioc L R, row N q n * vonMangoldt n) -
      box L R (U q) (R/(V q+1)) (V q) (beta (U q)) vonMangoldt (row N q)|) ≤
      4*Real.log N*V₀*Q.card + k*B + (k:ℝ)^2*B := by
  have hx : Ioc V₀ W ⊆ Icc 1 N := by
    intro p hp
    rw [mem_Ioc] at hp
    rw [mem_Icc]
    omega
  have hU (q : ℕ) (h : q∈Q) : U q≤W :=
    (Nat.le_mul_of_pos_right _ (hu q h).2.1).trans (hu q h).2.2
  have hV (q : ℕ) (h : q∈Q) : V q≤L :=
    ((Nat.le_mul_of_pos_left _ (hu q h).1).trans (hu q h).2.2).trans hw
  have h₁ := ChenLPLog.first_opt (V₀:=V₀) (B:=(k:ℝ)*B) hl he hw hq hU hg
    (by positivity) (fun Z hz hz' c hc => cut_one
      (F:=fun q p => ∑ b∈Ioc (Z/p) (R/p), row N q (p*b))
      hx hk (hd Z hz hz') U c hc)
  have h₂ := second_bound hl he hv hw hq hk (hd L le_rfl hl) U V (fun q h => (hu q h).2.2)
  apply le_trans _ ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro q h
  rw [decompose_of_le L R (U q) (V q) _ (hV q h),add_sub_cancel_right]
  exact abs_sub _ _

theorem bridge_opt {N A H V₀ W k : ℕ} {Q : Finset ℕ} {B : ℝ}
    (he : A+H/2≤N) (hg : 1≤Real.log N) (hv : V₀≤W) (hw : W≤A+H/4)
    (hs : Q⊆Icc 1 N) (hn : ∀ q∈Q,q.Coprime N) (hk : Q.card<2^k) (hb : 0≤B)
    (hd : ∀ Z : ℕ, A+H/4≤Z → Z≤A+H/2 → ∀ c : ℕ→ℝ, (∀ p∈Ioc V₀ W, |c p|≤Real.log N) →
      (∑ q∈Q, |batch N q Z (A+H/2) (Ioc V₀ W) c|) ≤ B)
    (U V : ℕ→ℕ) (hu : ∀ q∈Q, 1≤U q ∧ 1≤V q ∧ U q*V q≤W) :
    (∑ q∈Q, |vm N A H q - typeIIq N A H (U q) (V q) q|) ≤
      4*Real.log N*V₀*Q.card + k*B + (k:ℝ)^2*B :=
  bridge_window (by omega) he hg hv hw (fun q h => ⟨(mem_Icc.mp (hs h)).1,hn q h⟩)
    hk hb hd U V hu

theorem bridge {N A H V₀ W k : ℕ} {Q : Finset ℕ} {B : ℝ}
    (he : A+H/2≤N) (hg : 1≤Real.log N) (hv : V₀≤W) (hw : W≤A+H/4)
    (hs : Q⊆Icc 1 N) (hn : ∀ q∈Q,q.Coprime N) (hk : Q.card<2^k) (hb : 0≤B)
    (hd : ∀ Z : ℕ, A+H/4≤Z → Z≤A+H/2 → ∀ c : ℕ→ℝ, (∀ p∈Ioc V₀ W, |c p|≤Real.log N) →
      (∑ q∈Q, |batch N q Z (A+H/2) (Ioc V₀ W) c|) ≤ B)
    (U V : ℕ→ℕ) (hu : ∀ q∈Q, 1≤U q ∧ 1≤V q ∧ U q*V q≤W) :
    (∑ q∈Q, |vm N A H q - typeIIq N A H (U q) (V q) q|) ≤
      4*Real.log N*V₀*Q.card + (1+Real.log N)*k*B + (k:ℝ)^2*B := by
  apply (bridge_opt he hg hv hw hs hn hk hb hd U V hu).trans
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by linarith)

#print axioms second_bound
#print axioms bridge_window
#print axioms bridge_opt
#print axioms bridge
end
end ChenAqRecip
