-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUVRepin
public import TiltedIsing.Impl.RG.RouteBReferenceEndpoint
import TiltedIsing.Impl.RG.RouteBReferenceBareOneSourceMass

/-! # Zero-mode coefficients of the compact Route B marked seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The compact UV-first variation bounds also control the cutoff
diagonal, where the physical period and ultraviolet cutoff grow together. -/
private theorem coefficient_diagonal_of_geometric
    {X : Type*} [MeasurableSpace X] (U : ℕ → ℕ → VectorMeasure X ℂ)
    (C : ℕ → ℕ → VectorMeasure X ℂ) (V : VectorMeasure X ℂ)
    (r : ℕ) {δ A : ℝ≥0∞} (hδ : 0 < δ) (hA : A ≠ ⊤)
    (hCut : ∀ k, (∑' n, δ^n * VectorMeasure.etvDist (U k n) (C k n)) ≤
      A * (3/4 : ℝ≥0∞)^k)
    (hVol : Tendsto (fun k => VectorMeasure.etvDist (U k r) V) atTop (𝓝 0)) :
    Tendsto (fun k => VectorMeasure.etvDist (C k r) V) atTop (𝓝 0) := by
  let d := (min δ 1)^r
  have hd : d ≠ 0 := pow_ne_zero _ (lt_min hδ zero_lt_one).ne'
  have hdt : d ≠ ⊤ :=
    ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1))
  have hθ : (3/4 : ℝ≥0∞) < 1 := by norm_num [ENNReal.div_lt_iff]
  have hRate := ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ)
    (Or.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hd) hA))
  rw [mul_zero] at hRate
  have hUV : Tendsto (fun k => VectorMeasure.etvDist (C k r) (U k r)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRate
      (fun _ => zero_le) (fun k => ?_)
    have hTerm : d * VectorMeasure.etvDist (U k r) (C k r) ≤ A * (3/4 : ℝ≥0∞)^k :=
      (mul_le_mul' (pow_le_pow_left' (min_le_left δ 1) r) le_rfl).trans
        ((ENNReal.le_tsum r).trans (hCut k))
    have hBound := mul_le_mul' (le_refl (a := d⁻¹)) hTerm
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hd hdt, one_mul, ← mul_assoc,
      VectorMeasure.etvDist_comm (U k r) (C k r)] at hBound
  have hsum := hUV.add hVol
  rw [zero_add] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun _ => VectorMeasure.etvDist_triangle _ _ _)

/-- The field-pinned coefficient family selected on compact widths has
the total masses in both orders of the quadratic word, with the
bare term given by its finite-cutoff value. -/
theorem routeB_fieldPinnedOrders_mass_of_compactLimits
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders) (w : ℤˣ)
    (β : Fin 2 → Bool × Bool) :
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    let s := packet7InitialRadius D / 2
    let L (k : ℕ) := referencePlanar_side k
    let C (k r : ℕ) :=
      letI : Fact (0 < L k) := ⟨referencePlanar_side_pos k⟩
      nativeUVC3TopCoefficient (L k) s (referencePlanar_side_pos k)
        (packet7C3PositionScale_pos D) ⟨1, by norm_num⟩ 0 k r χ β (.inl 0)
    ∀ (U : ℕ → ℕ → VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) (A δ : ℝ≥0∞),
      A ≠ ⊤ → 0 < δ →
      (∀ k, (∑' r, δ^r * VectorMeasure.etvDist (U k r) (C k r)) ≤ A * (3/4 : ℝ≥0∞)^k) →
      (∀ r, Tendsto (fun k => VectorMeasure.etvDist (U k r) (V 2 1 (by decide) χ β r))
        atTop (𝓝 0)) →
      (V 2 1 (by decide) χ β 0 univ =
        if β = ![(χ 0, true), (χ 0, false)] then (1/2 : ℂ)
        else if β = ![(χ 0, false), (χ 0, true)] then -(1/2 : ℂ) else 0) ∧
      (∀ r, V 2 1 (by decide) χ β (r+1) univ = markedUVOrders D w 2 (by decide) β (r+1) univ) := by
  classical
  intro χ s L C U A δ hA hδ hCut hVol
  have hMass (r : ℕ) : Tendsto (fun k => C k r univ) atTop
      (𝓝 (V 2 1 (by decide) χ β r univ)) := by
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (coefficient_diagonal_of_geometric U C _ r hδ hA hCut (hVol r)) (fun _ => zero_le) ?_
    intro k
    exact (C k r - V 2 1 (by decide) χ β r).enorm_measure_le_variation univ
  constructor
  · refine tendsto_nhds_unique (hMass 0) (tendsto_const_nhds.congr fun k => ?_)
    have : Fact (0 < L k) := ⟨referencePlanar_side_pos k⟩
    exact (nativeUVC3TopCoefficient_freeOneSource_mass (L k) s (referencePlanar_side_pos k)
      (packet7C3PositionScale_pos D) ⟨1, by norm_num⟩ 0 k χ β (.inl 0)).symm
  · intro r
    exact tendsto_nhds_unique (hMass (r+1))
      (routeB_fieldPinnedUV_mass_tendsto_markedUVOrders D w 2 (by decide) β r (.inl 0))

end TiltedIsing.Impl.RG.Packet3
