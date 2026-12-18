-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalCapAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalCellWindow
import Mathlib.Tactic

/-! # The plane-exit cap on the cell window

The cap of `…CapAssembly` with the retained window `uvPlaneCellWindow F.correction Ω`, the tagged
monomials restricted to positive fast degree, and the two length inequalities `hlong` and `hdist`
proved from `uvPlaneNested_length_of_not_inWindow`. The remaining geometric hypothesis is
`hΩ`: a position outside `Ω` is at distance at least `R` from the anchor set `Y`, which contains
the primitive sites of the planar inputs.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

/-- The absolute coefficient mass of the plane exit on its tagged support of positive fast
degree, for the retained window cut by `Ω`. The tagged monomials without fast tag are the
pure-compensator rows, which are translation invariant and are excluded. -/
theorem uvPlaneExit_cellWindow_coeffMass_le
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b d m : ℕ} (fastK emitK : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ)
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp t R W : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 < c) (ht : 0 < t) (hW0 : 0 ≤ W) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fastK emitK
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (F : PhysicalT3PlanePrefixCutoff)
    (tag : TorusFirstTreesPlanarInput → ι) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2*d))) (pin : Fin 4)
    (A₀ : AdaptedInfraredCutoffData) (V₀ : JetKernel A₀.shell.p)
    (l₀ : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (Y : Finset Pt) (hY : Y.Nonempty) (hYA : uvPlaneAnchorSites inputs ⊆ Y)
    (Ω : Pt → Prop) (hΩ : ∀ q, ¬ Ω q → R ≤ uvPlaneAnchorDist Y hY q)
    (hW : ∀ (α : Fin 4 → JetLeg) (x : Fin 4 → V), ‖uvPlaneSectionWedge ix emit I α x‖ ≤ W)
    (hBres : uvPlanePhysicalReserveBudget cap t s Ci Cg
      ((coefficientRgCompensatingJet y).magnitude : ℝ) ≠ ⊤) :
    (∑ ν ∈ (uvPlaneTaggedSectionMaskComplement F.correction (uvPlaneCellWindow F.correction Ω) g
        (physicalT3TaggedPlaneFastRaw (fun i j => fastK (site i - site j)) loc
          (uvUnaryPlaneWindowEmit (d := b) site sites u emitK) inputs
          (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) tag orders
          (uvPlaneSupportSites sites)
          (JetKernel.localize p s (coefficientRgCompensatingJet y))) V ix emit I).support.filter
          uvPlaneFastDegreePos,
      ‖(uvPlaneTaggedSectionMaskComplement F.correction (uvPlaneCellWindow F.correction Ω) g
        (physicalT3TaggedPlaneFastRaw (fun i j => fastK (site i - site j)) loc
          (uvUnaryPlaneWindowEmit (d := b) site sites u emitK) inputs
          (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) tag orders
          (uvPlaneSupportSites sites)
          (JetKernel.localize p s (coefficientRgCompensatingJet y))) V ix emit I).coeff ν‖) ≤
      W * Real.exp (-(c / 2) * Real.sqrt (s * R)) *
        (Y.card * ∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
          Real.sqrt (firstIntegrationLatticeLength z))) *
        (uvPlanePhysicalReserveBudget cap t s Ci Cg
          ((coefficientRgCompensatingJet y).magnitude : ℝ)).toReal / (min 1 s) ^ 8 := by
  classical
  let row := uvPlanePhysicalFastRow (b := b) D β ξ weights fastK emitK site loc sites u inputs
    orders p s y V
  have hrow : ∀ (c' : UVPlaneFastRawAddress inputs orders b) w m α x, row c' w m α x ≠ 0 →
      UVPlaneFastRawAddress.weight (fun i j => fastK (site i - site j)) loc
        (uvUnaryPlaneWindowEmit (d := b) site sites u emitK)
        (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) (uvPlaneSupportSites sites)
        (JetKernel.localize p s (coefficientRgCompensatingJet y)) w m α x c' ≠ 0 := by
    intro c' w m α x hr
    by_cases hV : ∀ i, x i ∈ V
    · simpa only [row, uvPlanePhysicalFastRow, if_pos hV] using hr
    · exfalso
      apply hr
      simp only [row, uvPlanePhysicalFastRow, if_neg hV]
  have hinl : ∀ (u' : Unit) w m α x, row (Sum.inl u') w m α x ≠ 0 → ∀ i j, x i = x j :=
    fun u' w m α x hr =>
      uvPlaneFastRawAddress_inl_coincident _ _ _ _ _ _ w m α x (hrow _ w m α x hr) s
        (coefficientRgCompensatingJet y) rfl
  have hinr : ∀ c' w m α x, row (Sum.inr c') w m α x ≠ 0 → ∀ t',
      uvPlaneAnchorDist Y hY (x t') ≤
        UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b)
          (uvPlaneSupportSites sites) (Sum.inr c') :=
    fun c' w m α x hr t' =>
      uvPlaneFastRawAddress_inr_slot_anchor _ _ _ _ _ _ w m α x c' (hrow _ w m α x hr) Y hY hYA t'
  refine uvPlaneExit_support_coeffMass_le_of_physicalReserve D β ξ weights fastK emitK site loc
    sites u inputs orders hsite y g G hκ hc ht hW0 cap hCap F (uvPlaneCellWindow F.correction Ω)
    (uvPlaneCellWindow_self_subset _ _) (uvPlaneCellWindow_branch_subset _ _)
    (fun d _ => uvPlaneCellWindow_internal_subset _ _ _)
    (fun d _ => uvPlaneCellWindow_internal_subset _ _ _) tag V ix emit I uvPlaneFastDegreePos pin
    A₀ V₀ l₀ Y hY ?_ ?_ hW hBres
  · intro α x h hn hP hw
    exact (uvPlaneNested_length_of_not_inWindow g tag row (uvPlaneSupportSites sites) Y hY hinl hinr
      Ω R hΩ (fun i => (α i, (x i).val)) h hn hP hw).1
  · intro α x h hn hP hw
    exact (uvPlaneNested_length_of_not_inWindow g tag row (uvPlaneSupportSites sites) Y hY hinl hinr
      Ω R hΩ (fun i => (α i, (x i).val)) h hn hP hw).2 pin

end TiltedIsing.Impl.RG.Packet3
