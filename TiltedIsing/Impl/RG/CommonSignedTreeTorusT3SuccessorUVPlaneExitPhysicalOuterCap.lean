-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalMemberCap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOuterRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeRows
import Mathlib.Tactic

/-! # The plane-exit cap at the outer scale, in the shape of the unary parent split

The jet `JetKernel.localize O.shell.p setup.s0.val (coefficientRgCompensatingJet setup.y)` of the
unary parent split sits at the member scale `s` (not `s / 2`), and its pairing is
`sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)`, which is definitionally the pairing of
`movingNativeCorrectionSymbol O`. This file states the cap at the jet scale `s` for tags of every
universe (`UVPlaneExitCapAtU`), derives it on a member from the scale-proportional exponent lower
bounds, and reads it at the exit of the parent split for tags of positive fast degree.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Grassmann Lozenge Weak51
open scoped ENNReal Topology

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The right-hand side of the plane-exit cap: shape constant `H`, external mass `M`, jet scale
`s`, exponent `c`, radius `t`, constants `Cr, cr, Wu`, temperature `β` and torus scale `τ`. -/
@[expose] noncomputable def uvPlaneExitCapBound (H M s c t Cr cr Wu β τ : ℝ) : ℝ :=
  Wu * ((19 + 48 * (H / (2 * s)) ^ 2 *
        (2 / ((c / 2) * Real.sqrt (1 / (24 * H)))) ^ 4) *
      (∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
        Real.sqrt (firstIntegrationLatticeLength z))) *
      (1179792 * M / (t ^ 4 * (min 1 s) ^ 8))) *
    (Cr * Real.exp (-cr * Real.rpow β (2 / 5))) *
      Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * H))) / 2) / 2) * Real.sqrt (τ * s))

/-- The plane-exit cap at the constants `(Cr, cr, Wu)` and the jet scale `s`, for tags of any
universe: `UVPlaneExitCapAt` with `ι : Type u`. -/
@[expose] def UVPlaneExitCapAtU [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {Wset : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {sm : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember Wset support sm b)
    (κ s c Ci Cg Cp t Cr cr Wu : ℝ) : Prop :=
  ∀ (unit : ℂ), unit ≠ 0 → ∀ {ι : Type*} [DecidableEq ι] (Y Cd cd : ℝ),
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
        uvPlaneExitCapBound F.shapeConstant P.C.externalMass s c t Cr cr Wu β (T.scale : ℝ)

/-- **The plane-exit cap at the outer scale on a member.** Let `P` be a member whose
external mass is at most `extBound`, whose external and row exponents are at least
`rate * sqrt sm`, and whose scale satisfies `2 * sm ≤ uvPlaneExitScaleCap pr Cg extBound`. If
`κ * sqrt 2 + c ≤ rate`, then at the jet scale `sm` and the radius
`uvPlaneExitRadius pr P.C.externalMass` the cap `UVPlaneExitCapAtU` holds with some constants
`Cr, cr, Wu`. -/
theorem uvPlaneExit_capAtU_on_member_outer [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {Wset : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {sm : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember Wset support sm b) {pr : ℝ} (hpr : 0 < pr)
    (hpressure : ∀ i : Wset.weights, pr ≤ freeDimerPressure i.val)
    {κ c Ci Cg Cp rate extBound : ℝ} (hκ : 0 ≤ κ) (hc : 0 < c) (hCg : 0 < Cg)
    (hHF : 0 < F.shapeConstant) (hMass : P.C.externalMass ≤ extBound)
    (hExp : ∀ i : Wset.weights, rate * Real.sqrt sm.val ≤ P.C.externalExponent ∧
      rate * Real.sqrt sm.val ≤ P.C.rowExponent)
    (hrate : κ * Real.sqrt 2 + c ≤ rate)
    (hcap : 2 * sm.val ≤ uvPlaneExitScaleCap pr Cg extBound) :
    ∃ Cr cr Wu : ℝ, 0 < Cr ∧ 0 < cr ∧ 0 ≤ Wu ∧
      UVPlaneExitCapAtU F P κ sm.val c Ci Cg Cp (uvPlaneExitRadius pr P.C.externalMass)
        Cr cr Wu := by
  have hext : ∀ E : ℝ, rate * Real.sqrt sm.val ≤ E →
      (κ * Real.sqrt 2 + c) * Real.sqrt sm.val ≤ E := fun E hE =>
    (mul_le_mul_of_nonneg_right hrate (Real.sqrt_nonneg _)).trans hE
  have hgcold : 1024 * Cg * sm.val ≤ uvPlaneExitRadius pr P.C.externalMass ^ 2 / 2 := by
    have h := uvPlaneExit_hgcold_of_scaleCap (s := 2 * sm.val) hpr hMass hCg
      (by have := sm.property; positivity) hcap
    rwa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  rcases isEmpty_or_nonempty Wset.weights with hE | ⟨⟨i₀⟩⟩
  · refine ⟨1, 1, 0, one_pos, one_pos, le_rfl, ?_⟩
    intro unit hunit ι _ Y Cd cd _ _ _
    refine Filter.Eventually.of_forall fun β => ?_
    intro D hβ ξ hξ Q i
    exact (hE.false i).elim
  · obtain ⟨u, L, M, Cr, cr, Wu, hCr, hcr, hWu, hcapAt⟩ :=
      uvPlaneExit_canonicalCell_coeffMass_le_of_rate_uniform (κ := κ) (s := sm.val) (c := c)
        (Ci := Ci) (Cg := Cg) (Cp := Cp) (t := uvPlaneExitRadius pr P.C.externalMass)
        F hexistence hparity P hpr hpressure hκ hc (uvPlaneExitRadius_pos hpr)
        sm.property hHF (uvPlaneExitRadius_hrad hpr)
        (hext _ (hExp i₀).1) (hext _ (hExp i₀).2) hgcold
    exact ⟨Cr, cr, Wu, hCr, hcr, hWu, hcapAt⟩

end TiltedIsing.Impl.RG.Packet3
