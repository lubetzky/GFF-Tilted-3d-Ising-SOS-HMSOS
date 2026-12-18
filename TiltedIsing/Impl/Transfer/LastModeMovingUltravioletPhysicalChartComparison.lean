-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalExceptionalChart
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedChartComparison
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalRegularChart
import Mathlib.Tactic

/-! # Comparison of the actual moving logarithm with the regular bulk projection -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The actual moving ultraviolet logarithm and the regular planar
projection differ by the sum of the regular comparison error and the
exceptional torus error at a common radius (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_physicalChartError_to_regularBulk_of_matchedMember
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    (hRegularCost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤
      freeDimerPressure D.weights / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) *
      Real.sqrt C₁.scale ≤ freeDimerPressure D.weights / 32) :
    ∃ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (a cD C c dmax : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧ 0 < dmax ∧
      witnessMovingFatCutoffCap (freeDimerPressure D.weights) r ≤ dmax ∧
    ∀ (cut : TorusFirstStepCutoff), cut.profile = firstParametersProfile →
      D.weights = cut.cutoff.weights → cut.cutoff.d.1 ≤ dmax →
    ∃ (B b η sE : ℝ), 0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (member : ι), S.family = F →
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    C₁.scale = cut.cutoff.d.1 →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y r out →
    let Γ := torusFirstStepModePeriodLattice T
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ v, (rgTorusPatternSize (P v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (v : Fin (m + 1)) : RGPlanarPattern :=
      A.planarLift T hT (P.val v).val (P.val v).property
    let hInj {m : ℕ} (P : Regular m) (v : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val v)
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    let bulk {m : ℕ} (P : Regular m) := lastMode_regularBulkFibreCoordinate
      Q L M (p P) (hInj P) y D member r out sites
    let actual U := (monomialBasis d).coord U (∑' k, log k)
    let bulkCoeff U := ∑' m : ℕ, ∑' P : Regular m, bulk P U / ((m + 1).factorial : ℂ)
    let colours j := (out j).2
    let v : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let weight j := if colours j then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let balanced (U : Finset (Fin (2 * d))) :=
      (U.filter (fun j => colours j = true)).card = (U.filter (fun j => colours j = false)).card
    let bulkBalanced U := if balanced U then bulkCoeff U else 0
    ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (_hτ : ∀ w x, ‖τ w x‖ = 1)
      (κ ρ s : ℝ), 0 < ρ → 0 < s → 2 * ρ * Real.sqrt s ≤ r → κ * Real.sqrt s ≤ min cD (sE / 2) →
    let rows f := lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows colours x
        (fun U => f U * ∏ i, weight (U.orderEmbOfFin rfl i))))
    finiteVolumeJetRowNorm Γ (fun n α z =>
      finiteVolumeBBFAlternatingRow Γ τ (rows actual n) α z -
      finiteVolumeBBFAlternatingRow Γ τ (rows bulkBalanced n) α z) κ ρ s ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))))) := by
  obtain ⟨L, M, a, cD, C, c, ha, hcD, hC, hc, hregular⟩ :=
    lastMode_movingUltraviolet_physicalRegularChartError_of_matchedMember
      A hexistence hparity F D sites r hr hRegularCost hPlanarCost
  obtain ⟨dmax, hdmax, hcap, hexceptional⟩ :=
    lastMode_movingUltraviolet_physicalExceptionalChartError_of_externalInputs
      A hexistence hparity D.weights r hr
  refine ⟨L, M, a, cD, C, c, dmax, ha, hcD, hC, hc, hdmax, hcap, ?_⟩
  intro cut hprofile hw hcut
  obtain ⟨B, b, η, sE, hB, hb, hη, hsE, hexceptional⟩ :=
    hexceptional cut hw.symm hprofile hcut F
  refine ⟨B, b, η, sE, hB, hb, hη, hsE, ?_⟩
  filter_upwards [hregular, hexceptional] with β hregular hexceptional
  intro hβ
  obtain ⟨N, hexceptional⟩ := hexceptional hβ
  refine ⟨N, ?_⟩
  intro ξ hξ Q T hT hN y hy₀ hy₁ hy₂ S member hF hbare hf hd hm d out log hlog htuple
    Γ x Regular p hInj decay bulk actual bulkCoeff colours v nsite fourier rB rW weight
    balanced bulkBalanced τ hτ κ ρ s hρ hs hradius
    hweight rows
  have hex := hexceptional ξ hξ T hT hN y hy₀ hy₁ hy₂ S hF hbare out hlog htuple
    τ hτ κ ρ s hρ hs hradius (hweight.trans (min_le_right _ _))
  have hreg := hregular hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ S hF member
    hbare hw hf hd hm out htuple τ hτ κ ρ s hρ hs hradius (hweight.trans (min_le_left _ _))
  simp only [← hw] at hreg
  exact (lastMode_reflectedChart_triangle Γ _ _ _ κ ρ s hs).trans (add_le_add hreg hex)

end TiltedIsing.Impl.Transfer
