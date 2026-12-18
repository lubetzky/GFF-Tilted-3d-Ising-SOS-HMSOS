-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalAffinityUniqueness
public import TiltedIsing.Impl.RG.CoefficientRgSectorFiniteSizeStatements
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! # Equal-density identification from canonical local convergence -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer MeasureTheory Filter Topology
open scoped Classical

/-- Finite orientation cylinders determine the law on plane matchings.
The observations are the exact coordinates of the matching subtype. -/
theorem coefficientRgLozengeLaw_eq_of_orientationCylinder
    (L R : StationaryErgodicLozengeLaw)
    (h : ∀ (S : Finset HexVertex) (η : S → Fin 3),
      L.measure.real {M | ∀ v : S, M.val v.1 = η v} =
        R.measure.real {M | ∀ v : S, M.val v.1 = η v}) :
    L = R := by
  letI : IsProbabilityMeasure L.measure := L.probability
  letI : IsProbabilityMeasure R.measure := R.probability
  let o (M : PlaneHoneycombMatching) : HexVertex → Fin 3 := M.val
  have hraw := hmsosRawMatchingObservation_isClosedEmbedding
  letI : CompactSpace PlaneHoneycombMatching := ⟨hraw.isEmbedding.isCompact_iff.mpr (by
    rw [Set.image_univ]
    exact hraw.isClosed_range.isCompact)⟩
  have ho := (show Continuous o from continuous_subtype_val).isClosedEmbedding
    (show Function.Injective o from Subtype.val_injective)
  have hm : L.measure.map o = R.measure.map o := by
    apply ext_of_generate_finite
      (measurableCylinders (fun _ : HexVertex => Fin 3))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · intro E hE
      obtain ⟨S, B, hB, rfl⟩ := (mem_measurableCylinders E).mp hE
      let r (M : PlaneHoneycombMatching) := S.restrict M.val
      change (L.measure.map o) (S.restrict ⁻¹' B) = (R.measure.map o) (S.restrict ⁻¹' B)
      rw [Measure.map_apply ho.continuous.measurable ((Finset.measurable_restrict S) hB),
        Measure.map_apply ho.continuous.measurable ((Finset.measurable_restrict S) hB)]
      change L.measure (r ⁻¹' B) = R.measure (r ⁻¹' B)
      have hr : Measurable r := (Finset.measurable_restrict S).comp measurable_subtype_coe
      let D := Finset.univ.filter (fun η : S → Fin 3 => η ∈ B)
      have hD : (D : Set (S → Fin 3)) = B := by ext η; simp [D]
      rw [← hD, ← sum_measure_preimage_singleton D (fun η _ => hr (measurableSet_singleton η)),
        ← sum_measure_preimage_singleton D (fun η _ => hr (measurableSet_singleton η))]
      apply Finset.sum_congr rfl
      intro η _
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      have he : r ⁻¹' {η} = {M | ∀ v : S, M.val v.1 = η v} := by
        ext M
        simp [r, Finset.restrict, funext_iff]
      simpa only [he, ← measureReal_def] using h S η
    · simp
  have hmeasure := ho.measurableEmbedding.map_injective hm
  cases L
  cases R
  cases hmeasure
  rfl

/-- Once the compact-uniform canonical limit is available, the actual
pressure chart gives the same mixing law at any two equal-density
weights (Lemma 5.43 [`lem:pressure-equal-density`]). The threshold for both weights is selected
once on the common compact set. -/
theorem coefficientRgCanonicalEqualDensity_of_localLimit
    {F : TemperatureIndexedFamily (ℝ × ℝ)}
    (hlocal : CoefficientRgCanonicalLawAtRate F (1 / 2))
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ (hξ : ξ ∈ F.parameterRange) (U : Set (ℝ × ℝ)) {NP : ℕ}
        (data : CoefficientRgCanonicalPressureTailData (F.slice β) hβ
          (coefficientRgMemSliceParameterRange F hξ β) U NP)
        (u v : ℝ × ℝ) (hu : u ∈ U) (hv : v ∈ U),
        data.weights u hu ∈ W.weights → data.weights v hv ∈ W.weights →
        (∀ i : Fin 3, lozengeOrientationDensity (data.law u hu) i =
          lozengeOrientationDensity (data.law v hv) i) →
        data.law u hu = data.law v hv := by
  obtain ⟨_, _, _, _, _, _, _, _, β₀, hβ₀, hβW⟩ := hlocal W
  refine ⟨β₀, hβ₀, fun β hβle hβ ξ hξ U NP data u v hu hv hwu hwv hd => ?_⟩
  obtain ⟨_, hβW⟩ := hβW β hβle hβ
  have hpoint (r : ℝ × ℝ) (hr : r ∈ U) (hw : data.weights r hr ∈ W.weights) :
      HmsosMixingLozengeLaw (data.law r hr) ∧
      ∀ (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ (F.slice β).tori),
        Tendsto (fun k : ℕ+ => ((T k).scale : ℕ)) atTop atTop →
        ∀ (hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)))
          (S : Finset HexVertex) (η : S → Fin 3),
          Tendsto (fun k => coefficientRgCanonicalCylinderMass
            (coefficientRgCanonicalLaw (F.slice β) hβ
              (coefficientRgMemSliceParameterRange F hξ β)
              (T k) (hT k) (data.weights r hr) (hne k)) S η) atTop
            (𝓝 ((data.law r hr).measure.real {M | ∀ x : S, M.val x.1 = η x})) := by
    obtain ⟨ν, hmix, _, response, _, _, hresp⟩ :=
      hβW ξ hξ (data.weights r hr) hw
    have hall := (hresp ∅).2
    obtain ⟨T, hT, ht, hne, href⟩ := data.canonical_limit r hr
    obtain ⟨_, hcanon, _⟩ := hall T hT ht
    have heq : data.law r hr = ν :=
      coefficientRgLozengeLaw_eq_of_orientationCylinder _ _ fun S η =>
        tendsto_nhds_unique (href S η) (hcanon S η)
    refine ⟨heq ▸ hmix, fun T' hT' ht' hne' S η => ?_⟩
    obtain ⟨_, hcanon', _⟩ := hall T' hT' ht'
    rw [heq]
    exact hcanon' S η
  have hpu := hpoint u hu hwu
  have hpv := hpoint v hv hwv
  obtain ⟨T, hT, ht, hne, _⟩ := data.canonical_limit u hu
  apply coefficientRgCanonicalMixingLaw_eq_of_windowAffinity _ _ hpu.1 hpv.1
    (Real.exp_pos (-2 * data.pressure_error_constant))
  intro S
  apply coefficientRgCanonicalLimitWindowAffinity_lower_of_convergence
    data T hT ht hne hu hv hd S
  intro r hr he
  rcases he with rfl | rfl
  · exact hpu.2 T hT ht hne S
  · exact hpv.2 T hT ht hne S

/-! ## Statement

```lean
theorem coefficientRgCanonicalEqualDensity_of_localLimit
    {F : TemperatureIndexedFamily (ℝ × ℝ)}
    (hlocal : CoefficientRgCanonicalLawAtRate F (1 / 2))
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ (hξ : ξ ∈ F.parameterRange) (U : Set (ℝ × ℝ)) {NP : ℕ}
        (data : CoefficientRgCanonicalPressureTailData (F.slice β) hβ
          (coefficientRgMemSliceParameterRange F hξ β) U NP)
        (u v : ℝ × ℝ) (hu : u ∈ U) (hv : v ∈ U),
        data.weights u hu ∈ W.weights → data.weights v hv ∈ W.weights →
        (∀ i : Fin 3, lozengeOrientationDensity (data.law u hu) i =
          lozengeOrientationDensity (data.law v hv) i) →
        data.law u hu = data.law v hv
```

In the conditional equal-density helper, the pressure chart supplies the
actual partition function and its pressure error. The canonical limit on a
compact set identifies the recorded laws against the chart's own cofinal
sequence at each weight. The same convergence theorem then gives a common
sequence at both weights. Finite-window affinity and mixing turn equal
orientation densities into equality of the plane laws. The pressure chart
and canonical local-limit theorem remain prerequisites of the full node.
-/

end TiltedIsing.Impl.RG
