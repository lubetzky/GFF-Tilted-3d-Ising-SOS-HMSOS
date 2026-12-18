-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalCapCell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalCanonicalCell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalWedgePhysical
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalWedgeUniform
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalAmplitude
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalLiftChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalSiteRoot
import Mathlib.Tactic

/-! # The plane-exit cap on the canonical cell, in the variables of the independent plane parent

`uvPlaneExit_cellWindow_coeffMass_le` for the retained window `uvPlaneCellWindow complete Ω` with
`Ω` the canonical cell of the matched root, with the geometric input `hΩ`, the wedge bound `hW`,
the site assignment `hsite`, the section lift and the amplitude identified with those of
`uvQuarticParent_sectionReadbacks_of_projection`. What remains as hypotheses are the
physical caps (`G'`, `hCap`) and the smallness `hcapTop`, `hb`, `hg` making the reserve budget
finite.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The plane-exit cap in the variables of the independent plane parent. The window `complete` of
that theorem is `F.correction` here, and its independent correction window is
`uvPlaneCellWindow F.correction (uvPlaneCanonicalCell T (torusFirstStepModeCoordinates root))`. -/
theorem uvPlaneExit_canonicalCell_coeffMass_le_of_smallness
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O D' : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (E : Finset CoefficientRgEdge)
    {n b : ℕ} (fastK emitK : Pt → ℂ) (site : Fin n → Pt) (loc : HexVertex → Fin n)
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
    (hκ : 0 ≤ κ) (hc : 0 < c) (ht : 0 < t) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ r : Fin h.2.2.val.degree,
      ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord r pin x)))) * h.assignedMass D β ξ cut.cutoff.weights fastK emitK
          (2*(t * max ‖unit‖ ‖unit⁻¹‖)) κ s pin r x ≤ cap)
    (hcapTop : cap ≠ ⊤)
    (hb : 512 * (Fintype.card JetLeg : ℝ) * (Ci / s) *
      (cap.toReal + 7 * t ^ 2 * s * ((coefficientRgCompensatingJet y).magnitude : ℝ)) < t ^ 2)
    (hg : 1024 * Cg * s < t ^ 2)
    (tag : TorusFirstTreesPlanarInput → ι)
    (A₀ : AdaptedInfraredCutoffData) (V₀ : JetKernel A₀.shell.p)
    (l₀ : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (j : ℕ)
    (u : Fin 4 → JetLeg × (Pt ⧸ torusFirstStepModePeriodLattice T)) :
    ∃ W : ℝ, 0 ≤ W ∧ W ≤ uvPlaneWedgeConstant G ∧ ∀ {m : ℕ} (F : PhysicalT3PlanePrefixCutoff) (V : Finset Pt)
      (ix : Fin m ≃ JetLeg × V) (pin : Fin 4) (I : Finset (Fin (2 * 2))),
      let exit := uvPlaneTaggedSectionMaskComplement F.correction
        (uvPlaneCellWindow F.correction
          (uvPlaneCanonicalCell T (torusFirstStepModeCoordinates root))) g
        (physicalT3TaggedPlaneFastRaw (fun i j => fastK (site i - site j)) loc
          (firstStepGaussianLinearGeneratorMap
            (fun (i : Fin n) (k : Fin b) => unit * emitK (site i - -firstTreeWindowSite sites b k))
            (fun (i : Fin n) (k : Fin b) =>
              unit⁻¹ * emitK (-firstTreeWindowSite sites b k - site i)))
          inputs (physicalTorusOuterPlanarAmplitude D β ξ T cut
            (torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E)))
          tag orders sites (JetKernel.localize p s (coefficientRgCompensatingJet y))) V ix
        ((PhysicalT3Successor.uvQuarticSiteReadoutMap G u).comp
          ((G.projection D' j).comp (vacuumPlanarSpatial_gridEmit G O V ix))) I
      (∑ ν ∈ exit.support.filter uvPlaneFastDegreePos, ‖exit.coeff ν‖) ≤
        W * Real.exp (-(c / 2) * Real.sqrt (s * (vacuumTreeSystole T / 4))) *
          ((uvPlaneRootAnchors root inputs).card * ∑' z : Pt,
            Real.exp (-((c / 2) * Real.sqrt s) *
              Real.sqrt (firstIntegrationLatticeLength z))) *
          (uvPlanePhysicalReserveBudget cap t s Ci Cg
            ((coefficientRgCompensatingJet y).magnitude : ℝ)).toReal / (min 1 s) ^ 8 := by
  classical
  have hW0 := uvPlaneWedgeConstant_nonneg G
  have hW := fun {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (I : Finset (Fin (2 * 2)))
    (α : Fin 4 → JetLeg) (x : Fin 4 → V) => uvPlaneSectionWedge_physicalEmit_le_const G O D' j u V ix I α x
  refine ⟨uvPlaneWedgeConstant G, hW0, le_rfl, ?_⟩
  intro m F V ix pin I
  have hsite := uvPlane_hsite_of_matchedSiteLift T root inputs site loc hs hroot
  have hBres : uvPlanePhysicalReserveBudget cap t s Ci Cg
      ((coefficientRgCompensatingJet y).magnitude : ℝ) ≠ ⊤ := by
    have h := uvPlanePhysicalReserveBudget_ne_top_of_real (t := t) (s := s) (Ci := Ci) (Cg := Cg)
      (mag := ((coefficientRgCompensatingJet y).magnitude : ℝ)) (c₀ := cap.toReal) ht
      G'.scale_pos G'.int_pos.le G'.gram_pos.le (NNReal.coe_nonneg _) ENNReal.toReal_nonneg hb hg
    rwa [ENNReal.ofReal_toReal hcapTop] at h
  have h := uvPlaneExit_cellWindow_coeffMass_le (b := b) D β ξ cut.cutoff.weights fastK emitK site loc
    (uvPlaneChartInv sites) unit inputs orders hsite y g G' hκ hc ht hW0 cap hCap F tag V ix
    ((PhysicalT3Successor.uvQuarticSiteReadoutMap G u).comp
      ((G.projection D' j).comp (vacuumPlanarSpatial_gridEmit G O V ix))) I pin A₀ V₀ l₀
    (uvPlaneRootAnchors root inputs) (uvPlaneRootAnchors_nonempty root inputs)
    (uvPlaneAnchorSites_subset_rootAnchors root inputs)
    (uvPlaneCanonicalCell T (torusFirstStepModeCoordinates root))
    (uvPlaneCanonicalCell_hΩ T root inputs hroot) (hW V ix I) hBres
  have hamp : (fun P => vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights P []) =
      physicalTorusOuterPlanarAmplitude D β ξ T cut
        (torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E)) :=
    funext fun P => (physicalTorusOuterPlanarAmplitude_zero D β ξ T cut E P).symm
  rw [hamp, uvUnaryPlaneWindowEmit_chartInv_eq, uvPlaneSupportSites_uvPlaneChartInv] at h
  exact h

end TiltedIsing.Impl.RG.Packet3
