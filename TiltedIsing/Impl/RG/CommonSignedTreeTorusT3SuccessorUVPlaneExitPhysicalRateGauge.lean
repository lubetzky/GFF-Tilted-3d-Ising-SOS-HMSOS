-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalRate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalGauge
import Mathlib.Tactic

/-! # The plane-exit cap with a gauge-free radius condition

The tagged plane raw polynomial is unchanged under the gauge `(u, u⁻¹)` on the black and white
emission coefficients (`physicalT3TaggedPlaneFastRaw_gauge`). Hence the cap of
`uvPlaneExit_canonicalCell_coeffMass_le_of_rate`, proved there at the gauge `1`, holds for every
nonzero `unit`, and the radius condition `hrad` loses the factor `max ‖unit‖ ‖unit⁻¹‖`. In
particular, with `unit = sqrt C₀.scale` (which has `max ‖unit‖ ‖unit⁻¹‖ = (C₀.scale)^(-1/2)`), the
two constants conditions `hrad` and `hgcold` become the single smallness
`2048 * Cg * s * (128 * e * max 1 M)^2 <= pr^2` of the jet scale `s`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Grassmann Lozenge Weak51
open scoped ENNReal Topology

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

theorem uvPlaneExit_canonicalCell_coeffMass_le_of_rate_gauged
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {Wset : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {sm : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember Wset support sm b) {pr : ℝ} (hpr : 0 < pr)
    (hpressure : ∀ i : Wset.weights, pr ≤ freeDimerPressure i.val)
    {κ s c Ci Cg Cp t : ℝ} (hκ : 0 ≤ κ) (hc : 0 < c) (ht : 0 < t) (hs0 : 0 < s)
    (hrad : pr / 16 + 2 * (((2 * t) * max 1 P.C.externalMass) * 2 * Real.exp 1) ≤ pr / 8)
    (hext : (κ * Real.sqrt 2 + c) * Real.sqrt s ≤ P.C.externalExponent)
    (hrowexp : (κ * Real.sqrt 2 + c) * Real.sqrt s ≤ P.C.rowExponent)
    (hgcold : 1024 * Cg * s ≤ t ^ 2 / 2) :
    ∃ (u : ℝ) (L : ℕ+) (M : Wset.weights → Dimers.PlaneHoneycombMatching) (Cr cr : ℝ),
    0 < Cr ∧ 0 < cr ∧ ∀ (unit : ℂ), unit ≠ 0 → ∀ {ι : Type*} [DecidableEq ι] (Y Cd cd : ℝ),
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
    ∃ W' : ℝ, 0 ≤ W' ∧ W' ≤ uvPlaneWedgeConstant G ∧ ∀ {m : ℕ} (F' : PhysicalT3PlanePrefixCutoff) (V : Finset Pt)
      (ix : Fin m ≃ JetLeg × V) (pin : Fin 4) (I : Finset (Fin (2 * 2))),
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
        W' * ((19 + 48 * (F.shapeConstant / (2 * s)) ^ 2 *
            (2 / ((c / 2) * Real.sqrt (1 / (24 * F.shapeConstant)))) ^ 4) *
          (∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
            Real.sqrt (firstIntegrationLatticeLength z))) *
          (1179792 * P.C.externalMass / (t ^ 4 * (min 1 s) ^ 8))) *
        (Cr * Real.exp (-cr * Real.rpow β (2 / 5))) *
          Real.exp (-(((c / 2) * Real.sqrt (1 / (24 * F.shapeConstant))) / 2) *
            Real.sqrt ((T.scale : ℝ) * s))   := by
  classical
  obtain ⟨u, L, M, Cr, cr, hCr, hcr, hev⟩ :=
    uvPlaneExit_canonicalCell_coeffMass_le_of_rate F hexistence hparity P hpr hpressure hκ hc ht hs0
      (1 : ℂ) (by simpa using hrad) hext hrowexp hgcold
  refine ⟨u, L, M, Cr, cr, hCr, hcr, ?_⟩
  intro unit hunit ι _ Y Cd cd hY hCd hcd
  filter_upwards [hev (ι := ι) Y Cd cd hY hCd hcd] with β hβ
  intro D hβ' ξ hξ Q i z T hT G O D' E n nb site loc sites inputs orders root hroot hs p y g G' hy
    tag A₀ V₀ l₀ j u'
  obtain ⟨W', hW', hWc, hW⟩ := hβ hβ' ξ hξ Q i z hT G O D' E site loc sites inputs orders root hroot hs y
    g G' hy tag A₀ V₀ l₀ j u'
  refine ⟨W', hW', hWc, ?_⟩
  intro m F' V ix pin I
  have h := hW F' V ix pin I
  simp only [] at h ⊢
  rw [physicalT3TaggedPlaneFastRaw_gauge
    (fun a a' => (P.K i).covariance.kernel z (site a - site a')) loc
    (fun (a : Fin n) (k : Fin nb) => (P.K i).externalKernel z (site a - -firstTreeWindowSite sites nb k))
    (fun (a : Fin n) (k : Fin nb) => (P.K i).externalKernel z (-firstTreeWindowSite sites nb k - site a))
    hunit]
  rw [physicalT3TaggedPlaneFastRaw_gauge
    (fun a a' => (P.K i).covariance.kernel z (site a - site a')) loc
    (fun (a : Fin n) (k : Fin nb) => (P.K i).externalKernel z (site a - -firstTreeWindowSite sites nb k))
    (fun (a : Fin n) (k : Fin nb) => (P.K i).externalKernel z (-firstTreeWindowSite sites nb k - site a))
    one_ne_zero] at h
  exact h

/-- The activity radius of the plane-exit cap: the largest `t` compatible with `hrad` at the gauge
`unit = 1`. -/
@[expose] noncomputable def uvPlaneExitRadius (pr M : ℝ) : ℝ :=
  pr / (128 * Real.exp 1 * max 1 M)

theorem uvPlaneExitRadius_pos {pr M : ℝ} (hpr : 0 < pr) : 0 < uvPlaneExitRadius pr M := by
  unfold uvPlaneExitRadius
  have : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
  positivity

/-- The radius condition `hrad` holds at `uvPlaneExitRadius`, with equality. -/
theorem uvPlaneExitRadius_hrad {pr M : ℝ} (hpr : 0 < pr) :
    pr / 16 + 2 * (((2 * uvPlaneExitRadius pr M) * max 1 M) * 2 * Real.exp 1) ≤ pr / 8 := by
  unfold uvPlaneExitRadius
  have hm : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  apply le_of_eq
  field_simp
  ring

/-- **The constants inequality as a smallness of the jet scale.** If
`2048 * Cg * s * (128 * e * max 1 Mb)^2 <= pr^2` for an upper bound `Mb` of the external mass `M`,
then the Gram smallness `hgcold` holds at `uvPlaneExitRadius pr M`. -/
theorem uvPlaneExitRadius_hgcold {pr M Mb Cg s : ℝ} (hpr : 0 < pr) (hM : M ≤ Mb) (hCg : 0 < Cg)
    (hs : 0 < s)
    (hsmall : 2048 * Cg * s * (128 * Real.exp 1 * max 1 Mb) ^ 2 ≤ pr ^ 2) :
    1024 * Cg * s ≤ uvPlaneExitRadius pr M ^ 2 / 2 := by
  unfold uvPlaneExitRadius
  have hm : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hmb : max 1 M ≤ max 1 Mb := max_le_max le_rfl hM
  have hX : 0 < 128 * Real.exp 1 * max 1 M := by positivity
  have hXb : 128 * Real.exp 1 * max 1 M ≤ 128 * Real.exp 1 * max 1 Mb := by gcongr
  have h1 : 2048 * Cg * s * (128 * Real.exp 1 * max 1 M) ^ 2 ≤ pr ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hXb 2) (by positivity)) hsmall
  rw [div_pow, ← sub_nonneg]
  have : (pr / (128 * Real.exp 1 * max 1 M)) ^ 2 / 2 - 1024 * Cg * s =
      (pr ^ 2 - 2048 * Cg * s * (128 * Real.exp 1 * max 1 M) ^ 2) /
        (2 * (128 * Real.exp 1 * max 1 M) ^ 2) := by
    field_simp
    ring
  rw [div_pow] at this
  rw [this]
  apply div_nonneg (by linarith) (by positivity)

end TiltedIsing.Impl.RG.Packet3
