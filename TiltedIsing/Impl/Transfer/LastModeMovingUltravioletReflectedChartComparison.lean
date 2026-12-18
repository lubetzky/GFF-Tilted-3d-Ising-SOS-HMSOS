-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedExceptionalChart
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedRegularChart
import Mathlib.Tactic

/-! # Comparison of the actual moving logarithm with the regular bulk projection -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

/-- Triangle inequality for differences in the weighted quotient row norm. -/
theorem lastMode_reflectedChart_triangle
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (f g h : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → HexCoord ⧸ Γ) → ℂ)
    (κ ρ s : ℝ) (hs : 0 < s) :
    finiteVolumeJetRowNorm Γ (fun n α z => f n α z - h n α z) κ ρ s ≤
      finiteVolumeJetRowNorm Γ (fun n α z => g n α z - h n α z) κ ρ s +
      finiteVolumeJetRowNorm Γ (fun n α z => f n α z - g n α z) κ ρ s := by
  unfold finiteVolumeJetRowNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← mul_add, ← mul_add, ← ENNReal.tsum_add]
  gcongr with α
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← Finset.sum_add_distrib]
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by
      change ‖f n α z - h n α z‖ ≤ ‖g n α z - h n α z‖ + ‖f n α z - g n α z‖
      rw [← sub_add_sub_cancel (f n α z) (g n α z) (h n α z)]
      exact (norm_add_le _ _).trans_eq (add_comm _ _))
    (by positivity)

set_option backward.isDefEq.respectTransparency false in
/-- The actual moving ultraviolet logarithm and the regular planar
projection differ by the sum of the regular comparison error and the
exceptional torus error at a common radius (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_reflectedChartError_to_regularBulk_of_matchedMember
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (sites : ℕ ≃ HexCoord) (rmax : ℝ) (hrmax : 0 < rmax) :
    ∃ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (r a cD C c dmax : ℝ),
      0 < r ∧ r ≤ rmax ∧
        firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) * Real.sqrt C₁.scale ≤
          freeDimerPressure D.weights / 32 ∧
        0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧ 0 < dmax ∧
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
    let colours j := !(out j).2
    let signed (U : Finset (Fin (2 * d))) :=
      ∏ j ∈ U, if colours j then (1 : ℂ) else -torusFirstStepModeGauge y
    let scale (f : Finset (Fin (2 * d)) → ℂ) U :=
      signed U * ((r : ℂ)⁻¹ ^ U.card * f U)
    ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (_hτ : ∀ w x, ‖τ w x‖ = 1)
      (κ ρ s : ℝ), 0 < ρ → 0 < s → 2 * ρ * Real.sqrt s ≤ r → κ * Real.sqrt s ≤ min cD (sE / 2) →
    let rows f := lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows colours x (scale f)))
    finiteVolumeJetRowNorm Γ (fun n α z =>
      finiteVolumeBBFAlternatingRow Γ τ (rows actual n) α z -
      finiteVolumeBBFAlternatingRow Γ τ (rows bulkCoeff n) α z) κ ρ s ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))))) := by
  obtain ⟨L, M, r, a, cD, C, c, hr, hrmax, hcost, ha, hcD, hC, hc, hregular⟩ :=
    lastMode_movingUltraviolet_reflectedRegularChartError_of_matchedMember
      A hexistence hparity F D sites rmax hrmax
  obtain ⟨dmax, hdmax, hexceptional⟩ :=
    lastMode_movingUltraviolet_reflectedExceptionalChartError_of_externalInputs
      A hexistence hparity D.weights r hr
  refine ⟨L, M, r, a, cD, C, c, dmax, hr, hrmax, hcost, ha, hcD, hC, hc, hdmax, ?_⟩
  intro cut hprofile hw hcut
  obtain ⟨B, b, η, sE, hB, hb, hη, hsE, hexceptional⟩ :=
    hexceptional cut hw.symm hprofile hcut F
  refine ⟨B, b, η, sE, hB, hb, hη, hsE, ?_⟩
  filter_upwards [hregular, hexceptional] with β hregular hexceptional
  intro hβ
  obtain ⟨N, hexceptional⟩ := hexceptional hβ
  refine ⟨N, ?_⟩
  intro ξ hξ Q T hT hN y hy₀ hy₁ hy₂ S member hF hbare hf hd hm d out log hlog htuple
    Γ x Regular p hInj decay bulk actual bulkCoeff colours signed scale τ hτ κ ρ s hρ hs hradius
    hweight rows
  have hex := hexceptional ξ hξ T hT hN y hy₀ hy₁ hy₂ S hF hbare out hlog htuple
    τ hτ κ ρ s hρ hs hradius (hweight.trans (min_le_right _ _))
  rcases S with ⟨family, z, discarded, order, J, q, scaleValue, hscaleValue⟩
  change family = F at hF
  subst family
  have hreg := hregular hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member
    hbare hw hf hd hm out htuple τ hτ κ ρ s hρ hs hradius (hweight.trans (min_le_left _ _))
  simp only [← hw] at hreg
  exact (lastMode_reflectedChart_triangle Γ _ _ _ κ ρ s hs).trans (add_le_add hreg hex)

end TiltedIsing.Impl.Transfer
