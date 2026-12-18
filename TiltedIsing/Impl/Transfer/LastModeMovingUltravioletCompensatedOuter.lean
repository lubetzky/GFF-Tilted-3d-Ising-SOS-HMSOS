-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletExteriorReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompensatedNorm
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSameGridReadout
public import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegrationFixedWeight
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalFullChart
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalCompensation
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteRadius
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkPacking
public import TiltedIsing.Impl.Transfer.LastModeMovingBareInputBudget

/-! # Incoming compensated ultraviolet estimate at the outer shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ComplexConjugate ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The incoming compensated chart has the ultraviolet comparison rate
at the physical outer scale. The planar packing may be the one that
defines the matched endpoint. The common compensation drops out of
the error (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingUltraviolet_compensatedOuterError_of_firstIntegrationBound
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds A)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    (hRegularCost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤
      freeDimerPressure D.weights / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) *
      Real.sqrt C₁.scale ≤ freeDimerPressure D.weights / 32) :
    ∃ (a cD C c dmax aB cB BB bB : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧ 0 < dmax ∧
      witnessMovingFatCutoffCap (freeDimerPressure D.weights) r ≤ dmax ∧
      0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
    ∀ (cut : TorusFirstStepCutoff), cut.profile = firstParametersProfile →
      D.weights = cut.cutoff.weights → cut.cutoff.d.1 ≤ dmax →
    ∀ (aFirst t : ℝ), t ≠ 0 → WitnessMovingFirstIntegrationBound A marked F cut aFirst t →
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
    ∀ {δ : ℝ} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β cut.cutoff.weights Dk δ)
      (P : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
      (a₁ c₁ radius : {x : ℝ // 0 < x})
      (hp : ∀ ω ω', ω ≠ ω' → 2 * radius.val <
        momentumTorusDistance (M.infrared.shell.p ω) (M.infrared.shell.p ω'))
      (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D P packing 1 sites member) a₁ c₁ ≠ ⊤),
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let p := M.infrared.shell.p
    let τ := finiteVolumeBBFFlavorTwist p θ
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    let s := infraredScale M.infrared.shell 0
    let hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
    ∀ (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ), 2 * ρ * Real.sqrt s ≤ r →
      ∀ (ε : ConditionalRGDegreeParameter) (μ : ℝ) (hμ : 0 < μ) (hs₁ : s ≤ 1)
      (hρε : ρ ≤ ε.val⁻¹) (hreserve : 4 / ε.val ≤ c₁.val)
      (hmargin : 2 * κ * Real.sqrt s + μ ≤ a₁.val),
      κ * Real.sqrt s ≤ min (min cD (sE / 2)) aB →
    let V := (movingFirstStepPhysicalInteraction Q P packing D member sites a₁ c₁ radius p hp hK).toJetKernel
    let coeff : JetLocalCoefficients :=
      { nu := fun ω => if ω = 0 then M.physical.y.1 else star M.physical.y.1
        slope := fun ω a =>
          let v := if a = 0 then M.physical.y.2.1 else M.physical.y.2.2
          if ω = 0 then v else -star v
        quartic := 0 }
    ∀ htied : M.bulk.initialInteraction = V.add (JetKernel.localize p s coeff),
    let budget := M.bareInputBudget_of_anchored Q D member sites P packing a₁ c₁ radius hp hK
      ε ⟨κ, hκ⟩ ρ μ hρ.le hρε hμ hreserve hs₁ hmargin htied
    let hBulk := budget.2.1
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
      (if (α j.succ).1.val % 2 = 0 then
        (τ (infraredLabelFlavor (α j.succ).1))⁻¹
        else τ (infraredLabelFlavor (α j.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    ∀ (hτ : ∀ w z, ‖τ w z‖ = 1) (hphase : ∀ n α j z, ‖phase n α j z‖ = 1),
    let U := S.ultravioletSignedSameGridChart β ξ hT cut r out p κ ρ s hρ hs
    let bulk := M.bulk.initialInteraction.periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs hBulk
    let proj := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
    let comp := lastMode_compensatingChart Γ τ κ ρ s M.physical
    ENNReal.ofReal ‖proj (U + comp) - bulk‖ ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
        + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
          Real.exp (-(2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
  obtain ⟨L, packing₀, a, cD, C, c, dmax, aB, cB, BB, bB, ha, hcD, hC,
    hc, hdmax, hcap, haB, hcB, hBB, hbB, hcompare⟩ :=
    lastMode_movingUltraviolet_physicalChartError_of_matchedMember
      A hexistence hparity F D sites r hr hRegularCost hPlanarCost
  refine ⟨a, cD, C, c, dmax, aB, cB, BB, bB, ha, hcD, hC,
    hc, hdmax, hcap, haB, hcB, hBB, hbB, ?_⟩
  intro cut hprofile hw hcut aFirst t ht hfirst
  obtain ⟨B, b, η, sE, hB, hb, hη, hsE, hcompare⟩ := hcompare cut hprofile hw hcut
  obtain ⟨_, _, _, _, hfirst⟩ := hfirst
  refine ⟨B, b, η, sE, hB, hb, hη, hsE, ?_⟩
  filter_upwards [hcompare, hfirst] with β hcompare hfirst
  intro hβ
  obtain ⟨Ncompare, hcompare⟩ := hcompare hβ
  obtain ⟨Nfirst, hfirst⟩ := hfirst hβ
  refine ⟨max Ncompare Nfirst, ?_⟩
  intro ξ hξ Q T hT hN y hy₀ hy₁ hy₂ S member hF hbare hf hd hm δ Dk M P packing
    a₁ c₁ radius hp hK d out
  have hfirst' := hfirst ξ hξ T hT ((le_max_right _ _).trans hN)
  subst F
  obtain ⟨_, hlog, htuple, _⟩ := hfirst' S.member y ⟨hy₀, hy₁, hy₂⟩ d out
  obtain ⟨hlog, htuple⟩ := S.ultravioletSeries_summable_of_radius β ξ hT cut r t ht out hlog htuple
  intro Γ θ p τ decay s hs
    κ ρ hκ hρ hrad ε μ hμ hs₁ hρε hreserve hmargin hweight V coeff htied budget hBulk
    phase hτ hphase U bulk proj comp
  have herror := hcompare ξ hξ Q T hT ((le_max_left _ _).trans hN) y hy₀ hy₁ hy₂ S member
    rfl hbare hf hd hm out hlog htuple p κ ρ s hρ hs hrad hweight
  dsimp only at herror
  rw [lastMode_movingSignedKernel_eq_of_patchChoice Q L P packing₀ packing D member r sites] at herror
  have hV : V.FiniteAt κ ρ s := budget.1
  have h := S.compensatedOuterChartNorm_eq_physicalError_of_matchedEndpoint Q P packing D member sites
    M a₁ c₁ radius hp hK hT cut ⟨r, hr⟩ out κ ρ hκ.le hρ hlog htied hτ hphase hV hBulk
  dsimp only at h
  simp only [neg_neg] at h
  rw [show ENNReal.ofReal ‖proj (U + comp) - bulk‖ = _ from h]
  exact herror

end TiltedIsing.Impl.Transfer
