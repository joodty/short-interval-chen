/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenPanGeometry

namespace ChenActualQuarterScales
open Filter Real ShortIntervalChenPanGeometry
open scoped Topology

lemma fifth_width {N A H : ℕ} (hA : A+H≤N) (hH : 20≤H) :
    productLo N A H≤productHi N A H ∧
    H≤5*(productHi N A H-productLo N A H) ∧ productHi N A H-productLo N A H≤H := by
  unfold productLo productHi
  omega

lemma locally_separated {N A H : ℕ} (hN : 20≤N) (hA : 2*A≤N) (hH : A+H≤N) (hs : 20*H≤N) :
    4*(productHi N A H-productLo N A H)≤productLo N A H := by
  have hh := (product_endpoints hN hA hH).1
  unfold productLo productHi at *
  omega

theorem scales (h η : ℝ) (hh : 0 < h) (hη : h<η) :
    ∀ᶠ N : ℕ in atTop, ∀ A H : ℕ, 2*A≤N → A+H≤N → (N:ℝ)^η≤H →
    let L := productLo N A H
    let R := productHi N A H
    let Q := ⌈2*(N:ℝ)^(1/1000:ℝ)⌉₊
    L≤R ∧ R≤N ∧ (N:ℝ)^h≤(R-L:ℕ) ∧ R-L≤H ∧
      3≤L ∧ 2≤Q ∧ Q≤L ∧ (Q:ℝ)≤(N:ℝ)^(1/100:ℝ) ∧
      2*(N:ℝ)^(1/1000:ℝ)≤Q ∧
      (∀ A₂ : ℕ, (A₂:ℝ)≤(N:ℝ)^(2/3:ℝ) → 2*A₂≤L) := by
  have grow {x : ℝ} (hx : 0<x) (C : ℝ) :
      ∀ᶠ N : ℕ in atTop, C≤(N:ℝ)^x :=
    ((tendsto_rpow_atTop hx).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C
  filter_upwards [grow (sub_pos.mpr hη) 5,grow (hh.trans hη) 20,
    grow (show (0:ℝ)<9/1000 by norm_num) 3,grow (show (0:ℝ)<1/3 by norm_num) 10,
    eventually_ge_atTop (20:ℕ)] with N hgap h20 hsmall hten hN A H hA hEnd hH
  let L := productLo N A H
  let R := productHi N A H
  let Q := ⌈2*(N:ℝ)^(1/1000:ℝ)⌉₊
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hn0 : 0<(N:ℝ) := by linarith
  have hp := product_endpoints hN hA hEnd
  have hf := fifth_width hEnd (by exact_mod_cast (h20.trans hH) : 20≤H)
  have hpow : 5*(N:ℝ)^h≤(N:ℝ)^η := by
    have hm := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hn0.le h)
    rwa [←Real.rpow_add hn0,sub_add_cancel] at hm
  have hW : (N:ℝ)^h≤((R-L:ℕ):ℝ) := by
    have h5 : (H:ℝ)≤5*((R-L:ℕ):ℝ) := by exact_mod_cast hf.2.1
    linarith only [hpow,hH,h5]
  have hx := Real.one_le_rpow hn (by norm_num : (0:ℝ)≤1/1000)
  have hQceil : 2*(N:ℝ)^(1/1000:ℝ)≤(Q:ℝ) := Nat.le_ceil _
  have hQ : (Q:ℝ)≤(N:ℝ)^(1/100:ℝ) := by
    have hround : (Q:ℝ)<2*(N:ℝ)^(1/1000:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    have hm := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hn0.le (1/1000:ℝ))
    rw [←Real.rpow_add hn0,show (9/1000:ℝ)+1/1000=1/100 by norm_num] at hm
    linarith
  have hM (M : ℕ) (hM : (M:ℝ)≤(N:ℝ)^(2/3:ℝ)) : 2*M≤L := by
    have hm := mul_le_mul_of_nonneg_right hten (Real.rpow_nonneg hn0.le (2/3:ℝ))
    rw [←Real.rpow_add hn0,show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one] at hm
    have hg : (N:ℝ)≤5*(L:ℝ) := by exact_mod_cast hp.1
    exact_mod_cast (show (2:ℝ)*M≤L by linarith only [hm,hM,hg])
  have hQL := hM Q (hQ.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)))
  have h2 : (2:ℝ)≤(Q:ℝ) := by linarith
  have hlo : N≤5*L := hp.1
  exact ⟨hf.1,hp.2.2.2,hW,hf.2.2,by omega,by exact_mod_cast h2,by omega,hQ,hQceil,hM⟩

end ChenActualQuarterScales
#print axioms ChenActualQuarterScales.scales
