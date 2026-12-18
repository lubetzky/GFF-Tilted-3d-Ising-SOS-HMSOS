-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarUVFinitePrefix
public import TiltedIsing.Impl.RG.ReferencePlanarDefectReadout
import TiltedIsing.Impl.RG.ReferencePlanarFiniteSizeMemory
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import Mathlib.Tactic

/-! # Removing the ultraviolet prefix from a matching-scale readout -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Geometric cutoff errors at the matching scale turn the actual
finite-prefix estimate into a stretched exponential bound for a
source-free coefficient. The cutoff window is selected at a scale
proportional to the square root of the square side. -/
theorem referencePlanar_p115_matchingCoefficient_le_of_cutoffLimits
    (w : ℝ) (hw : 0 < w) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ ε > 0, ∃ δ > 0, ∃ γ₀ > 0, ∃ C ≥ 0, ∃ C' > 0, ∃ d > 0,
    ∀ (R : ℝ) (hR : 0 < R) (_hR₁ : 1 ≤ R) (_hL₁ : 1 ≤ w*R) (_hstop : cstar ≤ w*R)
    (γ : ℝ) (_hγ : 0 < γ) (_hγ₀ : γ ≤ γ₀) (δ' : ℝ) (_hδ' : δ' ≤ δ)
    (r f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool)
    (Tlim Plim : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (A : ℝ) (_hA : 0 ≤ A),
    let L := w*R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    letI : Fact (0 < 1*L) := ⟨mul_pos zero_lt_one hL⟩
    let v := referencePlanar_widthTorusPotential R w hR hw
    let χ : Fin 0 → Bool := Fin.elim0
    let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by have := hf.1; omega⟩
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let T (N : ℕ) := referenceUV_torusCoefficient (r := r) L hL v χ α N 0 N j
    let P (N : ℕ) := referencePlanar_widthCoefficient (r := r) w χ α 0 N j
    let mass (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight (1*L) δ' (fun i => (1 : ℝ) • x i) ∂μ.variation
    (∀ N : ℕ, mass (Tlim - T N) + mass (wrap (P N - Plim)) ≤ ENNReal.ofReal (A * (3/4 : ℝ)^N)) →
    mass (Tlim - wrap Plim) ≤
      ENNReal.ofReal (C' * (A + C/(γ^r * ε⁻¹^f)) * Real.exp (-d * √L)) := by
  obtain ⟨ε,hε,δ,hδ,γ₀,hγ₀,C,hC,c,hc,H⟩ := referencePlanar_p115_sourceFree_uvFinitePrefix_le w hw cstar hcstar
  obtain ⟨C',d,hC',hd,Hlim⟩ := referencePlanar_p115_finiteSizeLimit_of_cutoffBounds 10 (3/4) c
    (by norm_num) (by norm_num) (by norm_num) hc
  refine ⟨ε,hε,δ,hδ,γ₀,hγ₀,C,hC,C',hC',d,hd,?_⟩
  intro R hR hR₁ hL₁ hstop γ hγ hγ₀' δ' hδ' r f hf α Tlim Plim A hA L hL v χ j wrap T P mass hCut
  letI : Fact (0 < L) := ⟨hL⟩
  letI : Fact (0 < 1*L) := ⟨mul_pos zero_lt_one hL⟩
  let p := γ^r * ε⁻¹^f
  have hp : 0 < p := by dsimp [p]; positivity
  have hp₀ : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  let W : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ≥0∞ :=
    fun x => referenceUV_torusSteinerWeight (1*L) δ' (fun i => (1 : ℝ) • x i)
  have hpref (N : ℕ) : mass (T N - wrap (P N)) ≤
      ENNReal.ofReal ((C/p)*10^N*Real.exp (-c*√L)) := by
    have hN : (0 : ℤ) + (N : ℤ) ≤ N := by simp
    have hpart := referencePlanar_p115_defectVariation_mul_le_jointNorm w L hL v N 0 N
      1 δ ε (ENNReal.ofReal γ) r f hf α
    dsimp only at hpart
    have hτ : referenceUV_uvNormScale 0 = 1 := by simp [referenceUV_uvNormScale]
    have ha : referenceUV_fermionFugacity ε 0 = ε⁻¹ := by simp [referenceUV_fermionFugacity, one_div]
    rw [hτ, ha, one_mul, ← ENNReal.ofReal_pow hγ.le,
      ← ENNReal.ofReal_mul (pow_nonneg hγ.le _)] at hpart
    let X := referencePlanar_p115_defectVariation w L hL v N 0 N 1 δ r 0 f χ α j
    change ENNReal.ofReal p * X ≤ _ at hpart
    have hlower : mass (T N - wrap (P N)) ≤ X := by
      let : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
      exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (1*L) hδ'
        (fun i => (1 : ℝ) • x i)
    have hpart' := (mul_le_mul' le_rfl hlower).trans hpart
    have H' := hpart'.trans (H R hR hR₁ hL₁ N N 0 le_rfl hN hstop γ hγ.le hγ₀')
    have hB : (10 : ℝ≥0∞)^N * ENNReal.ofReal (C * Real.exp (-c*√L)) =
        ENNReal.ofReal p * ENNReal.ofReal ((C/p)*10^N*Real.exp (-c*√L)) := by
      have h10 : ENNReal.ofReal (10 : ℝ)^N = (10 : ℝ≥0∞)^N := by norm_num [ENNReal.ofReal_ofNat]
      rw [← h10, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 10),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp.le]
      congr 1
      field_simp [hp.ne']
      <;> ring
    have hbound := H'.trans_eq hB
    have cancel (x : ℝ≥0∞) : (ENNReal.ofReal p)⁻¹ * (ENNReal.ofReal p * x) = x := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hp₀ ENNReal.ofReal_ne_top, one_mul]
    simpa only [cancel] using mul_le_mul' (show (ENNReal.ofReal p)⁻¹ ≤ _ from le_rfl) hbound
  have hm (μ ν : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
      mass (μ+ν) ≤ mass μ + mass ν := by
    change (∫⁻ x, W x ∂(μ+ν).variation) ≤ (∫⁻ x, W x ∂μ.variation) + ∫⁻ x, W x ∂ν.variation
    rw [← lintegral_add_measure]
    exact lintegral_mono' VectorMeasure.variation_add_le le_rfl
  have hD (N : ℕ) : mass (Tlim - wrap Plim) ≤
      ENNReal.ofReal (A*(3/4 : ℝ)^N + (C/p)*10^N*Real.exp (-c*√L)) := by
    have he : Tlim - wrap Plim = (Tlim - T N) + wrap (P N - Plim) + (T N - wrap (P N)) := by
      rw [map_sub]
      abel
    rw [he, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (hm _ _).trans (add_le_add ((hm _ _).trans (hCut N)) (hpref N))
  have hfin : mass (Tlim - wrap Plim) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hD 0)
  have Hreal (N : ℕ) : (mass (Tlim - wrap Plim)).toReal ≤
      A*(3/4 : ℝ)^N + (C/p)*10^N*Real.exp (-c*√L) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hD N)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (Hlim L A (C/p) _ hL.le hA (div_nonneg hC hp.le) Hreal)

end TiltedIsing.Impl.RG
