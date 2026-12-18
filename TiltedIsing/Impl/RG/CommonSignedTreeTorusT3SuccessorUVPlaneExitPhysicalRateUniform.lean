-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalRateGauge
import Mathlib.Tactic

/-! # The plane-exit cap with a constant uniform in the torus and the grid

`uvPlaneExit_canonicalCell_coeffMass_le_of_rate_gauged` has a wedge constant `W'` bounded by
`uvPlaneWedgeConstant G <= uvPlaneWedgeBound H * scale^16` (`uvPlaneWedgeConstant_le`). The power of
the torus scale is absorbed by half of the decay rate in `exp (-rate * sqrt (scale * s))`, as for the
number of anchors. The result has a single constant `Wu`, depending on neither the torus, the
grid, the window, the temperature nor the parameter.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Grassmann Lozenge Weak51
open scoped ENNReal Topology

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- A power of the torus scale is absorbed by half of the decay rate. -/
theorem uvPlane_wedge_absorb {Wc Wb s sc rr : ℝ} (hs : 0 < s) (hrr : 0 < rr) (hsc : 0 ≤ sc)
    (hWb : 0 ≤ Wb) (hW : Wc ≤ Wb * sc ^ 16) :
    Wc * Real.exp (-(rr / 2) * Real.sqrt (sc * s)) ≤
      (Wb / s ^ 16 * ((Nat.factorial 32 : ℝ) / (rr / 4) ^ 32)) *
        Real.exp (-(rr / 4) * Real.sqrt (sc * s)) := by
  set y : ℝ := Real.sqrt (sc * s) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = sc * s := Real.sq_sqrt (by positivity)
  have hb : 0 < rr / 4 := by positivity
  have hsc16 : sc ^ 16 = y ^ 32 / s ^ 16 := by
    rw [eq_div_iff (by positivity), show y ^ 32 = (y ^ 2) ^ 16 by ring, hy2, mul_pow]
  have hfac := Real.pow_div_factorial_le_exp ((rr / 4) * y) (by positivity) 32
  have hexp : 0 < Real.exp (-(rr / 2) * y) := Real.exp_pos _
  have hexp2 : Real.exp (-(rr / 2) * y) * Real.exp ((rr / 4) * y) = Real.exp (-(rr / 4) * y) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Wc * Real.exp (-(rr / 2) * y) ≤ (Wb * sc ^ 16) * Real.exp (-(rr / 2) * y) :=
        mul_le_mul_of_nonneg_right hW hexp.le
    _ = Wb / s ^ 16 * (y ^ 32 * Real.exp (-(rr / 2) * y)) := by
        rw [hsc16]; ring
    _ ≤ Wb / s ^ 16 * (((Nat.factorial 32 : ℝ) / (rr / 4) ^ 32) * Real.exp (-(rr / 4) * y)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hy32 : y ^ 32 ≤ ((Nat.factorial 32 : ℝ) / (rr / 4) ^ 32) * Real.exp ((rr / 4) * y) := by
          have h1 := hfac
          rw [mul_pow, div_le_iff₀ (by positivity)] at h1
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [h1]
        calc y ^ 32 * Real.exp (-(rr / 2) * y)
            ≤ (((Nat.factorial 32 : ℝ) / (rr / 4) ^ 32) * Real.exp ((rr / 4) * y)) *
              Real.exp (-(rr / 2) * y) := mul_le_mul_of_nonneg_right hy32 hexp.le
          _ = ((Nat.factorial 32 : ℝ) / (rr / 4) ^ 32) *
              (Real.exp (-(rr / 2) * y) * Real.exp ((rr / 4) * y)) := by ring
          _ = _ := by rw [hexp2]
    _ = _ := by ring

theorem uvPlaneExit_canonicalCell_coeffMass_le_of_rate_uniform
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {Wset : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {sm : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember Wset support sm b) {pr : ℝ} (hpr : 0 < pr)
    (hpressure : ∀ i : Wset.weights, pr ≤ freeDimerPressure i.val)
    {κ s c Ci Cg Cp t : ℝ} (hκ : 0 ≤ κ) (hc : 0 < c) (ht : 0 < t) (hs0 : 0 < s)
    (hHF : 0 < F.shapeConstant)
    (hrad : pr / 16 + 2 * (((2 * t) * max 1 P.C.externalMass) * 2 * Real.exp 1) ≤ pr / 8)
    (hext : (κ * Real.sqrt 2 + c) * Real.sqrt s ≤ P.C.externalExponent)
    (hrowexp : (κ * Real.sqrt 2 + c) * Real.sqrt s ≤ P.C.rowExponent)
    (hgcold : 1024 * Cg * s ≤ t ^ 2 / 2) :
    ∃ (u : ℝ) (L : ℕ+) (M : Wset.weights → Dimers.PlaneHoneycombMatching) (Cr cr Wu : ℝ),
    0 < Cr ∧ 0 < cr ∧ 0 ≤ Wu ∧ ∀ (unit : ℂ), unit ≠ 0 → ∀ {ι : Type*} [DecidableEq ι]
    (Y Cd cd : ℝ), 0 ≤ Y → 0 ≤ Cd → 0 < cd → ∀ᶠ β : ℝ in atTop,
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
    ∀ {m : ℕ} (F' : PhysicalT3PlanePrefixCutoff) (V : Finset Pt)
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
        Wu * ((19 + 48 * (F.shapeConstant / (2 * s)) ^ 2 *
            (2 / ((c / 2) * Real.sqrt (1 / (24 * F.shapeConstant)))) ^ 4) *
          (∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
            Real.sqrt (firstIntegrationLatticeLength z))) *
          (1179792 * P.C.externalMass / (t ^ 4 * (min 1 s) ^ 8))) *
        (Cr * Real.exp (-cr * Real.rpow β (2 / 5))) *
          Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * F.shapeConstant))) / 2) / 2) *
            Real.sqrt ((T.scale : ℝ) * s))    := by
  classical
  obtain ⟨u, L, M, Cr, cr, hCr, hcr, hev⟩ :=
    uvPlaneExit_canonicalCell_coeffMass_le_of_rate_gauged F hexistence hparity P hpr
      hpressure hκ hc ht hs0 hrad hext hrowexp hgcold
  set rr : ℝ := (c / 2) * Real.sqrt (1 / (24 * F.shapeConstant)) with hrr
  have hrrpos : 0 < rr := by positivity
  set Wu : ℝ := uvPlaneWedgeBound F.shapeConstant / s ^ 16 *
    ((Nat.factorial 32 : ℝ) / (rr / 4) ^ 32) with hWu
  have hWb : 0 ≤ uvPlaneWedgeBound F.shapeConstant := by unfold uvPlaneWedgeBound; positivity
  have hWu0 : 0 ≤ Wu := by positivity
  refine ⟨u, L, M, Cr, cr, Wu, hCr, hcr, hWu0, ?_⟩
  intro unit hunit ι _ Y Cd cd hY hCd hcd
  filter_upwards [hev unit hunit (ι := ι) Y Cd cd hY hCd hcd] with β hβ
  intro D hβ' ξ hξ Q i z T hT G O D' E n nb site loc sites inputs orders root hroot hs p y g G' hy
    tag A₀ V₀ l₀ j u'
  obtain ⟨W', hW', hWc, hW⟩ := hβ hβ' ξ hξ Q i z hT G O D' E site loc sites inputs orders root hroot
    hs y g G' hy tag A₀ V₀ l₀ j u'
  intro m F' V ix pin I
  have h := hW F' V ix pin I
  have hnorm : rgTorusShapeNorm T ≤ F.shapeConstant :=
    (D.bounded_shape T hT).trans (F.shapeConstant_bound β hβ')
  have hWle : W' ≤ uvPlaneWedgeBound F.shapeConstant * (T.scale : ℝ) ^ 16 :=
    hWc.trans (uvPlaneWedgeConstant_le G hnorm)
  have habs := uvPlane_wedge_absorb (Wc := W') hs0 hrrpos (Nat.cast_nonneg (T.scale : ℕ)) hWb hWle
  have key : ∀ (X Y E2 E4 : ℝ), 0 ≤ X → 0 ≤ Y → W' * E2 ≤ Wu * E4 →
      W' * X * Y * E2 ≤ Wu * X * Y * E4 := by
    intro X Y E2 E4 hX hY h
    have := mul_le_mul_of_nonneg_right h (mul_nonneg hX hY)
    nlinarith [this]
  have hΛ : 0 ≤ ∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
      Real.sqrt (firstIntegrationLatticeLength z)) := tsum_nonneg fun _ => Real.exp_nonneg _
  have hmin : 0 < (min 1 s) ^ 8 := pow_pos (lt_min one_pos hs0) 8
  have hM0 : 0 ≤ P.C.externalMass := P.C.externalMass_pos.le
  refine h.trans ?_
  have habs' : W' * Real.exp (-(rr / 2) * Real.sqrt ((T.scale : ℝ) * s)) ≤
      Wu * Real.exp (-(rr / 2 / 2) * Real.sqrt ((T.scale : ℝ) * s)) := by
    have e4 : rr / 2 / 2 = rr / 4 := by ring
    rw [e4]
    exact habs
  exact key _ _ _ _ (by positivity) (by positivity) habs'

/-- The shape constant of an admissible family is positive (some temperature has an admitted
slice, whose shape constant is positive and bounded by that of the family). -/
theorem uvPlane_shapeConstant_pos_of_admissible (F : Weak51.Family) (hF : Weak51.Admissible F) :
    0 < F.D.shapeConstant := by
  obtain ⟨β, hβ⟩ := hF.2.2.1.exists
  exact lt_of_lt_of_le (F.D.slice β).shapeConstant_pos (F.D.shapeConstant_bound β hβ)

end TiltedIsing.Impl.RG.Packet3
