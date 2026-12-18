-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalColdCap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import Mathlib.Tactic

/-! # The plane-exit cap from the patch-Gram envelope, with the consumer's rate

`uvPlaneExit_canonicalCell_coeffMass_le_of_patchGram` discharges the caps `hCap`, `hcapTop` and the
two reserve inequalities of `uvPlaneExit_canonicalCell_coeffMass_le_of_smallness`. What remains is
exactly: the patch-Gram inputs, the rooted primitive activity budget `d`
(`uvPlaneExitActivity`), and the explicit smallness `hbcold`, `hgcold`, `hθ`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The primitive planar activity at the radius of the all-slots patch-Gram cap, with the size
reserve of the exponential weight. Its rooted sum over the inputs through a vertex is the
primitive activity budget `d`. -/
@[expose] noncomputable def uvPlaneExitActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ) (weights : LiquidHoneycombWeights)
    (L : ℕ+) (matching : Dimers.PlaneHoneycombMatching) (B : CorrectGramBlackForm → CorrectGramSpace)
    (u m t κ s c η M : ℝ) (p : TorusFirstTreesPlanarInput) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * η)) *
      Real.exp (η * (p.edges.card : ℝ))) *
    (ENNReal.ofReal (Real.exp ((2 * (((t * max 1 M) * 2) * Real.exp 1)) *
      (p.edges.card : ℝ))) *
      ∑ tag, vacuumPlanarSplitActivity Q weights L matching B u m 0 tag p)

/-- Transfer of the exponential decay to the consumer's rate: the systole of a torus of bounded
shape is at least `4 T.scale / (24 H)`. -/
theorem uvPlaneExit_exp_le_rate {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {H : ℝ} (hH : D.shapeConstant ≤ H) {s c : ℝ}
    (hs : 0 ≤ s) (hc : 0 ≤ c) :
    Real.exp (-(c / 2) * Real.sqrt (s * (vacuumTreeSystole T / 4))) ≤
      Real.exp (-((c / 2) * Real.sqrt (1 / (24 * H))) * Real.sqrt ((T.scale : ℝ) * s)) := by
  have hHpos : 0 < H := lt_of_lt_of_le D.shapeConstant_pos hH
  have hq := vacuumTreeSystole_quarter_ge D hT hH
  have hN : (0 : ℝ) ≤ (T.scale : ℝ) := by positivity
  have h1 : Real.sqrt (1 / (24 * H)) * Real.sqrt ((T.scale : ℝ) * s) ≤
      Real.sqrt (s * (vacuumTreeSystole T / 4)) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc 1 / (24 * H) * ((T.scale : ℝ) * s) = s * ((T.scale : ℝ) / (24 * H)) := by
          field_simp
      _ ≤ s * (vacuumTreeSystole T / 4) := mul_le_mul_of_nonneg_left hq hs
  apply Real.exp_le_exp.mpr
  have : (c / 2) * (Real.sqrt (1 / (24 * H)) * Real.sqrt ((T.scale : ℝ) * s)) ≤
      (c / 2) * Real.sqrt (s * (vacuumTreeSystole T / 4)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

/-- The plane-exit cap with the consumer's rate, from the patch-Gram envelope.

The caps `hCap`, `hcapTop` of `uvPlaneExit_canonicalCell_coeffMass_le_of_smallness` are discharged by
`physicalT3_uvPlaneAssignedTuple_allSlotsMass_le_of_patchGram` with the family constants
`externalMass`, `rowMass`; the budget `Bres` is `O(d)`. The remaining hypotheses are the patch-Gram
inputs `hGram`, `hdet`, the primitive activity budget `hsite` (rooted sum of `uvPlaneExitActivity`
at most `d`), and the explicit smallness `hθ`, `hbcold`, `hgcold`. -/
theorem uvPlaneExit_canonicalCell_coeffMass_le_of_patchGram
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hβ : β ∈ D.betaRange) (hξ : ξ ∈ D.parameterRange)
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {H : ℝ} (hH : D.shapeConstant ≤ H)
    (G : CoefficientRgSampledPhysicalGrid T)
    (O D' : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (E : Finset CoefficientRgEdge)
    {C₀ : FirstStepFamilyConstants} (Fam : DressedDispersionSourceFastFamily)
    (zm : DressedSourceParameter Fam.s₀.val Fam.bStar)
    (A : FirstStepFamilyData (DressedSourceParameter Fam.s₀.val Fam.bStar) C₀)
    (hKA : ∀ x, A.covariance.kernel zm x = dressedSourceFastSpatialMatrixElement Fam zm x)
    (hw : A.weights = cut.cutoff.weights)
    {n b : ℕ} (site : Fin n → Pt) (loc : HexVertex → Fin n)
    (sites : ℕ ≃ HexCoord) (unit : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ) (root : HexCoord)
    (hroot : ∀ P ∈ inputs, ∀ x ∈ P.support,
      momentumNorm (rgIntegerDisplacement (x.1 - root)) < vacuumTreeSystole T / 4)
    (hs : ∀ q : X[T], ∀ b' : Bool,
      site (loc (physicalT3UVMatchedSiteLift T root q, b')) =
        torusFirstStepModeCoordinates (physicalT3UVMatchedSiteLift T root q))
    {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter) (g : JetKernelOneStepPairingData p)
    {κ s c Ci Cg Cp t : ℝ}
    (G' : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 < c) (ht : 0 < t)
    (uG mg : ℝ) (Wg : HexCoord → CorrectGramSpace) (Bg : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation A.covariance A.weights zm
      (3 * C₀.ordinaryMass) uG Wg Bg)
    (L : ℕ+) (matching : Dimers.PlaneHoneycombMatching) (hm : 0 ≤ mg)
    (hdet : ∀ p tag, vacuumPlanarSplitCoefficient Q A.weights tag p ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L matching tag p).2.2 A.weights).det ≠ 0)
    {η v d : ℝ} (hη : 0 < η) (hv : 0 < v) (hd : 0 ≤ d)
    (hext : (κ * Real.sqrt 2 + c) * Real.sqrt s ≤ C₀.externalExponent)
    (hrowexp : (κ * Real.sqrt 2 + c) * Real.sqrt s ≤ C₀.rowExponent)
    (hsite : ∀ x, (∑' P : TorusFirstTreesPlanarInput, if x ∈ P.support then
      uvPlaneExitActivity Q A.weights L matching Bg uG mg (2 * (t * max ‖unit‖ ‖unit⁻¹‖)) κ s c η
        C₀.externalMass P *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) P.support else 0) ≤
        ENNReal.ofReal d)
    (hθ : 4 * (8 * Real.exp 2 * C₀.rowMass * d / v) ≤ 1 / 4)
    (hbcold : 512 * (Fintype.card JetLeg : ℝ) * (Ci / s) *
      (6 * C₀.externalMass * d + 7 * t ^ 2 * s *
        ((coefficientRgCompensatingJet y).magnitude : ℝ)) ≤ t ^ 2 / 2)
    (hgcold : 1024 * Cg * s ≤ t ^ 2 / 2)
    (tag : TorusFirstTreesPlanarInput → ι)
    (A₀ : AdaptedInfraredCutoffData) (V₀ : JetKernel A₀.shell.p)
    (l₀ : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (j : ℕ)
    (u : Fin 4 → JetLeg × (Pt ⧸ torusFirstStepModePeriodLattice T)) :
    ∃ W : ℝ, 0 ≤ W ∧ W ≤ uvPlaneWedgeConstant G ∧ ∀ {m : ℕ} (F : PhysicalT3PlanePrefixCutoff) (V : Finset Pt)
      (ix : Fin m ≃ JetLeg × V) (pin : Fin 4) (I : Finset (Fin (2 * 2))),
      let exit := uvPlaneTaggedSectionMaskComplement F.correction
        (uvPlaneCellWindow F.correction
          (uvPlaneCanonicalCell T (torusFirstStepModeCoordinates root))) g
        (physicalT3TaggedPlaneFastRaw (fun i j => A.covariance.kernel zm (site i - site j)) loc
          (firstStepGaussianLinearGeneratorMap
            (fun (i : Fin n) (k : Fin b) =>
              unit * A.externalKernel zm (site i - -firstTreeWindowSite sites b k))
            (fun (i : Fin n) (k : Fin b) =>
              unit⁻¹ * A.externalKernel zm (-firstTreeWindowSite sites b k - site i)))
          inputs (physicalTorusOuterPlanarAmplitude D β ξ T cut
            (torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E)))
          tag orders sites (JetKernel.localize p s (coefficientRgCompensatingJet y))) V ix
        ((PhysicalT3Successor.uvQuarticSiteReadoutMap G u).comp
          ((G.projection D' j).comp (vacuumPlanarSpatial_gridEmit G O V ix))) I
      (∑ ν ∈ exit.support.filter uvPlaneFastDegreePos, ‖exit.coeff ν‖) ≤
        (W * ((uvPlaneRootAnchors root inputs).card * ∑' z : Pt,
            Real.exp (-((c / 2) * Real.sqrt s) * Real.sqrt (firstIntegrationLatticeLength z))) *
          (1179792 * C₀.externalMass / (t ^ 4 * (min 1 s) ^ 8))) * d *
          Real.exp (-((c / 2) * Real.sqrt (1 / (24 * H))) * Real.sqrt ((T.scale : ℝ) * s)) := by
  classical
  have hs0 : 0 < s := G'.scale_pos
  have hM0 : 0 ≤ C₀.externalMass := C₀.externalMass_pos.le
  have hR0 : 0 ≤ 8 * Real.exp 2 * C₀.rowMass := by
    have := C₀.rowMass_pos
    positivity
  have hf : A.covariance.kernel zm = dressedSourceFastSpatialMatrixElement Fam zm := funext hKA
  have hmag0 : 0 ≤ ((coefficientRgCompensatingJet y).magnitude : ℝ) := NNReal.coe_nonneg _
  have hcapOK := uvPlaneExit_cap_le (S := ∑' x : Pt, ENNReal.ofReal
      (firstIntegrationSpatialWeight ((κ * Real.sqrt 2 + c) * Real.sqrt s) x *
        ‖A.externalKernel zm x‖)) hd hR0 hv hM0 hθ (uvPlaneExit_external_tsum_le A zm hext)
  have hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ r : Fin h.2.2.val.degree,
      ∑' x : h.Outgoing, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord r pin x)))) * h.assignedMass D β ξ cut.cutoff.weights
          (A.covariance.kernel zm) (A.externalKernel zm)
          (2 * (t * max ‖unit‖ ‖unit⁻¹‖)) κ s pin r x ≤ ENNReal.ofReal (6 * C₀.externalMass * d) := by
    intro pin
    have hline := uvPlaneExit_select_tsum_le A zm hrowexp
    simp only [hKA] at hline
    have h := physicalT3_uvPlaneAssignedTuple_allSlotsMass_le_of_patchGram Q Fam zm A hKA uG Wg Bg
      hGram L matching hm hdet pin (A.externalKernel zm)
      (t := 2 * (t * max ‖unit‖ ‖unit⁻¹‖)) (κ := κ) (s := s) (sMax := s) (c := c) (η := η)
      (M := C₀.externalMass) (v := v) (by positivity) hκ hs0.le le_rfl hc.le hη hv
      (ENNReal.ofReal (8 * Real.exp 2 * C₀.rowMass)) (ENNReal.ofReal d) ENNReal.ofReal_ne_top
      hcapOK.1 (uvPlaneExit_external_tsum_le A zm hext) hline hsite
    rw [hw, ← hf] at h
    exact h.1.trans hcapOK.2
  have hct : (ENNReal.ofReal (6 * C₀.externalMass * d)).toReal = 6 * C₀.externalMass * d :=
    ENNReal.toReal_ofReal (by positivity)
  have hb' := hbcold
  have ht2 : 0 < t ^ 2 := pow_pos ht 2
  obtain ⟨W, hW0, hWc, hW⟩ := uvPlaneExit_canonicalCell_coeffMass_le_of_smallness D β ξ G O D' cut E
    (A.covariance.kernel zm) (A.externalKernel zm) site loc sites unit inputs orders root hroot hs y g
    G' hκ hc ht (ENNReal.ofReal (6 * C₀.externalMass * d)) hCap ENNReal.ofReal_ne_top
    (by rw [hct]; linarith) (by linarith) tag A₀ V₀ l₀ j u
  refine ⟨W, hW0, hWc, ?_⟩
  intro m F V ix pin I
  have h := hW F V ix pin I
  have hBres := uvPlanePhysicalReserveBudget_toReal_le (t := t) (s := s) (Ci := Ci) (Cg := Cg)
    (mag := ((coefficientRgCompensatingJet y).magnitude : ℝ)) (c₀ := 6 * C₀.externalMass * d) ht hs0
    G'.int_pos.le G'.gram_pos.le hmag0 (by positivity) hb' hgcold
  have hrate := uvPlaneExit_exp_le_rate D hT hH (s := s) (c := c) hs0.le hc.le
  have hΛ : 0 ≤ ∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
      Real.sqrt (firstIntegrationLatticeLength z)) := tsum_nonneg fun _ => Real.exp_nonneg _
  have hmin : 0 < (min 1 s) ^ 8 := pow_pos (lt_min one_pos hs0) 8
  refine h.trans ?_
  have hY : 0 ≤ ((uvPlaneRootAnchors root inputs).card : ℝ) * ∑' z : Pt,
      Real.exp (-((c / 2) * Real.sqrt s) * Real.sqrt (firstIntegrationLatticeLength z)) :=
    mul_nonneg (Nat.cast_nonneg _) hΛ
  have hBres' : (uvPlanePhysicalReserveBudget (ENNReal.ofReal (6 * C₀.externalMass * d)) t s Ci Cg
      ((coefficientRgCompensatingJet y).magnitude : ℝ)).toReal ≤
      196632 * (6 * C₀.externalMass * d) / t ^ 4 := hBres
  calc _ ≤ W * Real.exp (-((c / 2) * Real.sqrt (1 / (24 * H))) * Real.sqrt ((T.scale : ℝ) * s)) *
        (((uvPlaneRootAnchors root inputs).card : ℝ) * ∑' z : Pt,
          Real.exp (-((c / 2) * Real.sqrt s) * Real.sqrt (firstIntegrationLatticeLength z))) *
        (196632 * (6 * C₀.externalMass * d) / t ^ 4) / (min 1 s) ^ 8 := by
        refine div_le_div_of_nonneg_right ?_ hmin.le
        refine mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate hW0) hY) hBres' ENNReal.toReal_nonneg
          (mul_nonneg (mul_nonneg hW0 (Real.exp_nonneg _)) hY)
    _ = _ := by
        field_simp
        ring

end TiltedIsing.Impl.RG.Packet3
