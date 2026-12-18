-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteSelection
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedExceptionalDisc
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedEnvelopeTail
import Mathlib.Tactic

/-! # The exceptional ultraviolet estimate in the finite consumer -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Grassmann Lozenge RG Filter
open scoped Classical ENNReal FirstSourceGaussianBanach

/-- The compact data for the exceptional torus tail. The amplitude cap
is common over supports. The size bound embeds the individual support. -/
structure HmsosSampledFiniteExceptionalUVData where
  rate : {b : ℝ // 0 < b}
  size : ℝ → Finset CoefficientRgEdge → ℕ

/-- The tail and absolute orders on the literal selected frame. The
degree condition spends the product of the exterior factors. -/
@[expose] def HmsosSampledFiniteExceptionalUVAt
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {U : Set NormalizedLiquidWeight} {d e m : ℝ}
    (F : HmsosSampledNormalizationFirstStep U d e m) (v : U)
    (M : LastModeSampledNormalizationMember (F.exactZero v))
    (c : ℝ) (r : Finset CoefficientRgEdge → {x : ℝ // 0 < x})
    (data : HmsosSampledFiniteExceptionalUVData) : Prop :=
  ∀ (E : Finset CoefficientRgEdge) (T : RGTorusShape) (hT : T ∈ D.tori),
    data.size β E ≤ T.scale →
    ∀ y, IsUnitTwist y → ∀ (S : LastModeMovingCoordinates T y),
    (⟨S.family, S.member⟩ : Σ f : DressedDispersionSourceFastFamily,
      DressedSourceParameter f.s₀.val f.bStar) = ⟨(F.exactZero v).toFast, M.param⟩ →
    ∀ {n : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
      (A : CoefficientRgFiniteSource E), ‖A‖ ≤ (r E).val →
    let cut := F.cut v
    let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let Aₜ := torusFirstStepProjectSources T E A
    let V := lastModeSampledSourceSpatialInput D β ξ hT cut y c out marks Aₜ
    let cov := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let log := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional cov) V)
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U (log j)‖)) ∧
    (∀ U, Summable (fun i : HmsosSampledUVTorusTuple T E =>
      ‖(hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVProjectedTorusTupleCoefficient D β ξ hT cut.cutoff.weights cut
          S.family S.member y out U (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) i‖)) ∧
    ∀ (outputs : Finset (Finset (Fin (2 * n)))) (q rB rW cD : ℝ),
      0 ≤ q → q * Real.sqrt |rB * rW| ≤ c → 0 ≤ cD →
      cD * Real.sqrt (2 * D.shapeConstant) ≤ 2 * data.rate.val →
    let cutoff := min D.cstar (18 * D.shapeConstant)⁻¹
    let exceptional := (hmsosSampledUVRegularTorusSet T E cutoff)ᶜ
    let row (i : HmsosSampledUVTorusTuple T E) U :=
      (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVProjectedTorusTupleCoefficient D β ξ hT cut.cutoff.weights cut
          S.family S.member y out U rB rW i
    (∑ U ∈ outputs, ENNReal.ofReal (hmsosSampledUVSourceOutputWeight out q cD U) *
      ∑' i : exceptional, ENNReal.ofReal ‖row i.val U‖) ≤
        ENNReal.ofReal (Real.exp (-data.rate.val * Real.sqrt (T.scale : ℝ)))

set_option backward.isDefEq.respectTransparency false in
/-- Install the physical exceptional chart on the compact first step.
The only added scale constraints are upper cutoff caps. The uniform
amplitude cap is evaluated after the common first step and before β.
Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] noncomputable def hmsosSampledFiniteExceptionalUVConsumer_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet) :
    HmsosSampledBulkConsumer K hK W where
  Data := HmsosSampledFiniteExceptionalUVData
  common _ _ _ _ := True
  P := fun {_ _ _} F {β} {_} {ξ} {_} {MP} {_} hw _ M r data =>
    HmsosSampledFiniteExceptionalUVAt (D := (FH K hK).slice β) (β := β) (ξ := ξ)
      F ⟨_, ⟨_, hw, rfl⟩⟩ M MP.c.val r data
  prepare := by
    intro ord A
    let D := (FH K hK).slice 0
    let U := pressureWeightCoordinates '' W.weights
    obtain ⟨p, cap, mass, rate, hp, hcap, hmass, hrate, hExterior, hPressure, hMargins⟩ :=
      lastMode_commonF54Cutoff_withExceptionalReserve_of_exteriorBounds D
        (hmsosCoefficientRgMarkedEnvelopeFamily (expandedSlopes K hK) (expandedSlopes_positive K hK))
        hexistence hparity U (hmsosCanonicalSampledWeights_compact W)
        1 1 A.extExponent A.extBound.val one_pos one_pos A.extBound.property
    let one : {x : ℝ // 0 < x} := ⟨1, one_pos⟩
    let dUV : {x : ℝ // 0 < x} := ⟨cap, hcap⟩
    let caps : HmsosSampledBulkConsumerCaps := ⟨one, 0, one, one, dUV, dUV, one, 0⟩
    refine ⟨caps, fun F hF => ⟨1, one_pos, fun MP hMP => ?_⟩⟩
    obtain ⟨_, _, _, hMargin, _⟩ :=
      hMargins F.constants F.externalExponent_le F.externalMass_le hF.outer_le
    let cutoff := min D.cstar (18 * D.shapeConstant)⁻¹
    have hcutoff : 0 < cutoff := lt_min D.cstar_pos (inv_pos.mpr (by positivity [D.shapeConstant_pos]))
    obtain ⟨ρ, b, hρ, hb, hTail⟩ := hmsosSampledUVExceptionalTorus_weightedMass_le_of_compactFirstStep D
      hexistence hparity (hmsosCanonicalSampledWeights_compact W) F p mass rate MP.c.val cutoff
      hp hmass hrate MP.c.property.le hcutoff hPressure hExterior (by rwa [hMP.activity_eq])
    obtain ⟨βUV, hTail⟩ := eventually_atTop.mp hTail
    let size (β : ℝ) (E : Finset CoefficientRgEdge) : ℕ :=
      if h : βUV ≤ β ∧ β ∈ D.betaRange then (hTail β h.1 h.2 E).choose else 0
    refine ⟨⟨⟨b, hb⟩, size⟩, fun _ => ⟨ρ, hρ⟩, trivial, βUV, ?_⟩
    intro r hr β hβUV hβ ξ hξ w hw Q hOrd hFrame
    let v : U := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
    let M := hFrame.choose
    intro E T hT hSize y hy S hSame n out a hA
    have hβ' : βUV ≤ β := (le_max_right _ _).trans hβUV
    let tail := hTail β hβ' hβ E
    have hN : tail.choose ≤ (T.scale : ℕ) := by
      have he : size β E = tail.choose := by
        unfold size
        split
        · rfl
        · rename_i hn
          exact (hn ⟨hβ', hβ⟩).elim
      exact he ▸ hSize
    have hFamily : S.family = (F.exactZero v).toFast := congrArg Sigma.fst hSame
    have hMu : (sourceFastSetup S.family S.member).mu = kasteleynSymbol (F.cut v).cutoff.weights := by
      rw [(F.cut_eq v).1]
      have hChart : S.family.source.chart = kasteleynFamilyChart v.val.toLiquidHoneycombWeights :=
        (congrArg (fun f : DressedDispersionSourceFastFamily => f.source.chart) hFamily).trans (F.chart_eq v)
      funext q
      change S.family.source.chart.D.μ (physicalPlaneToComplex q) = _
      simpa only [hChart, kasteleynFamilyChart] using
        kasteleynBareDispersion_plane v.val.toLiquidHoneycombWeights q
    exact tail.choose_spec ξ hξ v T hT hN y hy S hFamily hMu out a (hA.trans (hr E))

end TiltedIsing.Impl.Transfer
