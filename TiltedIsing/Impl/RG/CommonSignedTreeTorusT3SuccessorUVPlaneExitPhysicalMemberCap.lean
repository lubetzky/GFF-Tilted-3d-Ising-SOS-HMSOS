-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalRateUniform
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalConstants
import Mathlib.Tactic

/-! # The plane-exit cap on a packet member, as a closed statement

`UVPlaneExitCapAt` is the conclusion of `uvPlaneExit_canonicalCell_coeffMass_le_of_rate_uniform`
with the constants `Cr, cr, Wu` as parameters: a bound on the exit coefficient mass that holds for
every nonzero gauge `unit`, every tag type `ι : Type` and every `Y, Cd, cd`, for all large `β`.
`uvPlaneExit_capAt_on_member` derives it from the scale-proportional lower bounds on the exponents
of a member (the output of `generalFamilyVacuumPacketOneMemberWithExponents_of_externalInputs`), and
`uvPlaneExit_rate_le_movingScale` converts the rate `Cr * exp (-cr * β^(2/5))` into the consumer's
`δ = coefficientRgMovingScale Cd cd β` when `cd ≤ cr`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Grassmann Lozenge Weak51
open scoped ENNReal Topology

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The plane-exit cap at the constants `(Cr, cr, Wu)`: the conclusion of
`uvPlaneExit_canonicalCell_coeffMass_le_of_rate_uniform` after its constants. -/
@[expose] def UVPlaneExitCapAt [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {Wset : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {sm : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember Wset support sm b)
    (κ s c Ci Cg Cp t Cr cr Wu : ℝ) : Prop :=
  ∀ (unit : ℂ), unit ≠ 0 → ∀ {ι : Type} [DecidableEq ι] (Y Cd cd : ℝ),
    0 ≤ Y → 0 ≤ Cd → 0 < cd → ∀ᶠ β : ℝ in atTop,
    let D := F.slice β
    ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : Wset.weights) (z : DressedSourceParameter sm.val b)
      {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
      (O D' : AdaptedInfraredCutoffData) (E : Finset CoefficientRgEdge)
      {n nb : ℕ} (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord)
      (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ) (root : HexCoord)
      (hroot : ∀ P ∈ inputs, ∀ x ∈ P.support,
        momentumNorm (rgIntegerDisplacement (x.1 - root)) < vacuumTreeSystole T / 4)
      (hs : ∀ q : X[T], ∀ b' : Bool,
        site (loc (physicalT3UVMatchedSiteLift T root q, b')) =
          torusFirstStepModeCoordinates (physicalT3UVMatchedSiteLift T root q))
      {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter) (g : JetKernelOneStepPairingData p)
      (G' : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2 * c) s Ci Cg Cp)
      (hy : ‖y‖ ≤ Y * coefficientRgMovingScale Cd cd β)
      (tag : TorusFirstTreesPlanarInput → ι)
      (A₀ : AdaptedInfraredCutoffData) (V₀ : JetKernel A₀.shell.p)
      (l₀ : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (j : ℕ)
      (u' : Fin 4 → JetLeg × (Pt ⧸ torusFirstStepModePeriodLattice T)),
    ∀ {m : ℕ} (F' : PhysicalT3PlanePrefixCutoff)
      (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (pin : Fin 4) (I : Finset (Fin (2 * 2))),
      let exit := uvPlaneTaggedSectionMaskComplement F'.correction
        (uvPlaneCellWindow F'.correction
          (uvPlaneCanonicalCell T (torusFirstStepModeCoordinates root))) g
        (physicalT3TaggedPlaneFastRaw (fun a a' => (P.K i).covariance.kernel z (site a - site a')) loc
          (firstStepGaussianLinearGeneratorMap
            (fun (a : Fin n) (k : Fin nb) =>
              unit * (P.K i).externalKernel z (site a - -firstTreeWindowSite sites nb k))
            (fun (a : Fin n) (k : Fin nb) =>
              unit⁻¹ * (P.K i).externalKernel z (-firstTreeWindowSite sites nb k - site a)))
          inputs (physicalTorusOuterPlanarAmplitude D β ξ T (P.cut i)
            (torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E)))
          tag orders sites (JetKernel.localize p s (coefficientRgCompensatingJet y))) V ix
        ((PhysicalT3Successor.uvQuarticSiteReadoutMap G u').comp
          ((G.projection D' j).comp (vacuumPlanarSpatial_gridEmit G O V ix))) I
      (∑ ν ∈ exit.support.filter uvPlaneFastDegreePos, ‖exit.coeff ν‖) ≤
        Wu * ((19 + 48 * (F.shapeConstant / (2 * s)) ^ 2 *
            (2 / ((c / 2) * Real.sqrt (1 / (24 * F.shapeConstant)))) ^ 4) *
          (∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
            Real.sqrt (firstIntegrationLatticeLength z))) *
          (1179792 * P.C.externalMass / (t ^ 4 * (min 1 s) ^ 8))) *
        (Cr * Real.exp (-cr * Real.rpow β (2 / 5))) *
          Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * F.shapeConstant))) / 2) / 2) *
            Real.sqrt ((T.scale : ℝ) * s))

/-- **The plane-exit cap on a member with exponent lower bounds.** Let `P` be a member
whose external mass is at most `extBound`, whose external and row exponents are at least
`rate * sqrt sm`, and whose scale is at most `uvPlaneExitScaleCap pr Cg extBound`. If
`κ * sqrt 2 + c ≤ rate * sqrt 2`, then at the jet scale `sm / 2` and the radius
`uvPlaneExitRadius pr P.C.externalMass` the cap `UVPlaneExitCapAt` holds with some constants
`Cr, cr, Wu`. -/
theorem uvPlaneExit_capAt_on_member [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {Wset : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {sm : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember Wset support sm b) {pr : ℝ} (hpr : 0 < pr)
    (hpressure : ∀ i : Wset.weights, pr ≤ freeDimerPressure i.val)
    {κ c Ci Cg Cp rate extBound : ℝ} (hκ : 0 ≤ κ) (hc : 0 < c) (hCg : 0 < Cg)
    (hHF : 0 < F.shapeConstant) (hMass : P.C.externalMass ≤ extBound)
    (hExp : ∀ i : Wset.weights, rate * Real.sqrt sm.val ≤ P.C.externalExponent ∧
      rate * Real.sqrt sm.val ≤ P.C.rowExponent)
    (hrate : κ * Real.sqrt 2 + c ≤ rate * Real.sqrt 2)
    (hcap : sm.val ≤ uvPlaneExitScaleCap pr Cg extBound) :
    ∃ Cr cr Wu : ℝ, 0 < Cr ∧ 0 < cr ∧ 0 ≤ Wu ∧
      UVPlaneExitCapAt F P κ (sm.val / 2) c Ci Cg Cp (uvPlaneExitRadius pr P.C.externalMass)
        Cr cr Wu := by
  rcases isEmpty_or_nonempty Wset.weights with hE | ⟨⟨i₀⟩⟩
  · refine ⟨1, 1, 0, one_pos, one_pos, le_rfl, ?_⟩
    intro unit hunit ι _ Y Cd cd _ _ _
    refine Filter.Eventually.of_forall fun β => ?_
    intro D hβ ξ hξ Q i
    exact (hE.false i).elim
  · obtain ⟨u, L, M, Cr, cr, Wu, hCr, hcr, hWu, hcapAt⟩ :=
      uvPlaneExit_canonicalCell_coeffMass_le_of_rate_uniform (κ := κ) (s := sm.val / 2) (c := c)
        (Ci := Ci) (Cg := Cg) (Cp := Cp) (t := uvPlaneExitRadius pr P.C.externalMass)
        F hexistence hparity P hpr hpressure hκ hc (uvPlaneExitRadius_pos hpr)
        (half_pos sm.property) hHF (uvPlaneExitRadius_hrad hpr)
        (uvPlaneExit_exponent_of_rate sm.property.le hrate (hExp i₀).1)
        (uvPlaneExit_exponent_of_rate sm.property.le hrate (hExp i₀).2)
        (uvPlaneExit_hgcold_of_scaleCap hpr hMass hCg sm.property hcap)
    exact ⟨Cr, cr, Wu, hCr, hcr, hWu, hcapAt⟩

/-- The rate `Cr * exp (-cr * β^(2/5))` is at most `(Cr / Bmark) * δ` with
`δ = coefficientRgMovingScale Cd cd β`, once `Bmark ≤ Cd` and `cd ≤ cr`. -/
theorem uvPlaneExit_rate_le_movingScale {Cr cr Bmark Cd cd β : ℝ} (hCr : 0 ≤ Cr) (hB : 0 < Bmark)
    (hCd : Bmark ≤ Cd) (hcd : cd ≤ cr) (hβ : 0 ≤ β) :
    Cr * Real.exp (-cr * Real.rpow β (2 / 5)) ≤ (Cr / Bmark) * coefficientRgMovingScale Cd cd β := by
  unfold coefficientRgMovingScale
  have hP : 0 ≤ Real.rpow β (2 / 5) := Real.rpow_nonneg hβ _
  have hexp : Real.exp (-cr * Real.rpow β (2 / 5)) ≤ Real.exp (-cd * Real.rpow β (2 / 5)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hcd hP])
  have h1 : 1 ≤ Cd / Bmark := (one_le_div hB).mpr hCd
  calc Cr * Real.exp (-cr * Real.rpow β (2 / 5))
      ≤ Cr * Real.exp (-cd * Real.rpow β (2 / 5)) := mul_le_mul_of_nonneg_left hexp hCr
    _ ≤ Cr * ((Cd / Bmark) * Real.exp (-cd * Real.rpow β (2 / 5))) := by
        refine mul_le_mul_of_nonneg_left ?_ hCr
        nlinarith [Real.exp_pos (-cd * Real.rpow β (2 / 5))]
    _ = (Cr / Bmark) * (Cd * Real.exp (-cd * Real.rpow β (2 / 5))) := by
        field_simp

end TiltedIsing.Impl.RG.Packet3
