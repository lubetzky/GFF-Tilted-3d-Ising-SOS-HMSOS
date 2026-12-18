-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalEqualDensity
public import TiltedIsing.Impl.RG.CoefficientRgCanonicalLawAtRateScopedOn
public import TiltedIsing.Impl.RG.CoefficientRgSectorFiniteSizeStatements
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! # Equal-density identification from canonical local convergence -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer MeasureTheory Filter Topology
open scoped Classical

/-- Once the compact-uniform canonical limit is available, the actual
pressure chart gives the same mixing law at any two equal-density
weights (Lemma 5.43 [`lem:pressure-equal-density`]). The threshold for both weights is selected
once on the common compact set. -/
theorem coefficientRgCanonicalEqualDensity_of_localLimitOn
    {F : TemperatureIndexedFamily (ℝ × ℝ)}
    {K : Set (ℝ × ℝ)} {hK : K ⊆ F.parameterRange}
    (hlocal : CoefficientRgCanonicalLawAtRateScopedOn F K hK (1 / 2))
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.slice β).tori) ∧
        Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
      ∀ ξ (hξ : ξ ∈ K) (U : Set (ℝ × ℝ)) {NP : ℕ}
        (data : CoefficientRgCanonicalPressureTailData (F.slice β) hβ
          (coefficientRgMemSliceParameterRange F (hK hξ) β) U NP)
        (u v : ℝ × ℝ) (hu : u ∈ U) (hv : v ∈ U),
        data.weights u hu ∈ W.weights → data.weights v hv ∈ W.weights →
        (∀ i : Fin 3, lozengeOrientationDensity (data.law u hu) i =
          lozengeOrientationDensity (data.law v hv) i) →
        data.law u hu = data.law v hv := by
  obtain ⟨_, _, _, _, _, _, _, _, β₀, hβ₀, hβW⟩ := hlocal W
  refine ⟨β₀, hβ₀, fun β hβle hβ hcofinal ξ hξ U NP data u v hu hv hwu hwv hd => ?_⟩
  obtain ⟨_, hβW⟩ := hβW β hβle hβ
  have hpoint (r : ℝ × ℝ) (hr : r ∈ U) (hw : data.weights r hr ∈ W.weights) :
      HmsosMixingLozengeLaw (data.law r hr) ∧
      ∀ (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ (F.slice β).tori),
        Tendsto (fun k : ℕ+ => ((T k).scale : ℕ)) atTop atTop →
        ∀ (hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)))
          (S : Finset HexVertex) (η : S → Fin 3),
          Tendsto (fun k => coefficientRgCanonicalCylinderMass
            (coefficientRgCanonicalLaw (F.slice β) hβ
              (coefficientRgMemSliceParameterRange F (hK hξ) β)
              (T k) (hT k) (data.weights r hr) (hne k)) S η) atTop
            (𝓝 ((data.law r hr).measure.real {M | ∀ x : S, M.val x.1 = η x})) := by
    obtain ⟨ν, hmix, _, response, _, _, hresp⟩ :=
      hβW hcofinal ξ hξ (data.weights r hr) hw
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

end TiltedIsing.Impl.RG
