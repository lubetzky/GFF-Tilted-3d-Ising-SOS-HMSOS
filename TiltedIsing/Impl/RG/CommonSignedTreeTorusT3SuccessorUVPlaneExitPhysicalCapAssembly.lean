-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalDecayCap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalAddressReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalLatticeDecay
import Mathlib.Tactic

/-! # The plane-exit cap from the physical pinned reserve

The pinned decay cap (`…DecayCap`) with its address reserve discharged by the physical child cap
(`…AddressReserve`) and its pinned sum bounded by the lattice sum (`…LatticeDecay`). What remains
as hypotheses are the two geometric length inequalities `hlong` and `hdist` on the omitted rows,
the wedge bound `hW`, the nested windows, and the physical caps `hCap`, `G`, `hsite`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

/-- The geometric budget of the physical prepared quartet: carry cap plus twice the layout series. -/
@[expose] noncomputable def uvPlanePhysicalReserveBudget (cap : ℝ≥0∞) (t s Ci Cg mag : ℝ) : ℝ≥0∞ :=
  let T := (ENNReal.ofReal t)⁻¹
  let Q := ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*mag)
  let b₀ := 512*T^2*((Fintype.card JetLeg : ℝ≥0∞)*ENNReal.ofReal (Ci/s))*(cap + Q/2)
  let g₀ := 1024*T^2*ENNReal.ofReal (Cg*s)
  (24 : ℝ≥0∞) * cap / ENNReal.ofReal (t^4) + (24576*T^4*cap) / ((1-b₀)*(1-g₀)) +
    (24576*T^4*cap) / ((1-b₀)*(1-g₀))

/-- The section-masked fast address rows of the physical independent plane. -/
@[expose] noncomputable def uvPlanePhysicalFastRow
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b : ℕ} (fastK emitK : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ)
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (y : PhysicalChartParameter) (V : Finset Pt) :
    UVPlaneFastRawAddress inputs orders b → SourceWord → (k : ℕ) → (Fin k → JetLeg) →
      (Fin k → Pt) → ℂ :=
  fun j w k a x => if ∀ i, x i ∈ V then
    j.weight (fun i j => fastK (site i - site j)) loc (uvUnaryPlaneWindowEmit (d := b) site sites u emitK)
      (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) (uvPlaneSupportSites sites)
      (JetKernel.localize p s (coefficientRgCompensatingJet y)) w k a x else 0

/-- The absolute coefficient mass of the independent plane exit on its tagged support is at most
`W exp (-(c/2) sqrt (s R)) (#Y Λ₀) Bres / (min 1 s)^8`, where `Λ₀` is the lattice sum of
`exp (-(c/2) sqrt s sqrt |z|)` and `Bres` is the physical reserve budget.

Conditional on: the nested windows `kept ⊆ F.correction`; the length inequalities `hlong` (every
omitted row has length at least `R`) and `hdist` (every nonzero omitted row has length at least the
distance of its pinned output from the anchor set `Y`); the wedge bound `hW`; the physical caps
`G`, `hCap`, `hsite`; and finiteness `hBres` of the budget. No reserve and no length bound is
proved here. -/
theorem uvPlaneExit_support_coeffMass_le_of_physicalReserve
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
    (F : PhysicalT3PlanePrefixCutoff) (kept : PhysicalT3PlaneShellCutoff)
    (hS : kept.self ⊆ F.correction.self) (hB : kept.branch ⊆ F.correction.branch)
    (hIS : ∀ d ∈ kept.self, kept.internal d.datum.pairs ⊆ F.correction.internal d.datum.pairs)
    (hIB : ∀ d ∈ kept.branch, kept.internal d.2.pairs ⊆ F.correction.internal d.2.pairs)
    (tag : TorusFirstTreesPlanarInput → ι) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2*d))) (Pν : (Option ι →₀ ℕ) → Prop) (pin : Fin 4)
    (A₀ : AdaptedInfraredCutoffData) (V₀ : JetKernel A₀.shell.p)
    (l₀ : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (Y : Finset Pt) (hY : Y.Nonempty)
    (hlong : ∀ (α : Fin 4 → JetLeg) (x : Fin 4 → V)
      (h : UVPlaneQuartetNestedAddress F.correction (UVPlaneFastRawAddress inputs orders b)),
      ¬ h.inWindow kept →
      Pν (h.multidegree (UVPlaneFastRawAddress.multidegree tag)) →
      h.weight g (uvPlanePhysicalFastRow D β ξ weights fastK emitK site loc sites u inputs orders p s y V)
        (fun i => (α i, (x i).val)) (fun _ _ => 1) ≠ 0 →
      R ≤ h.length
        (UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b) (uvPlaneSupportSites sites)))
    (hdist : ∀ (α : Fin 4 → JetLeg) (x : Fin 4 → V)
      (h : UVPlaneQuartetNestedAddress F.correction (UVPlaneFastRawAddress inputs orders b)),
      ¬ h.inWindow kept →
      Pν (h.multidegree (UVPlaneFastRawAddress.multidegree tag)) →
      h.weight g (uvPlanePhysicalFastRow D β ξ weights fastK emitK site loc sites u inputs orders p s y V)
        (fun i => (α i, (x i).val)) (fun _ _ => 1) ≠ 0 →
      uvPlaneAnchorDist Y hY (x pin).val ≤ h.length
        (UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b) (uvPlaneSupportSites sites)))
    (hW : ∀ (α : Fin 4 → JetLeg) (x : Fin 4 → V), ‖uvPlaneSectionWedge ix emit I α x‖ ≤ W)
    (hBres : uvPlanePhysicalReserveBudget cap t s Ci Cg
      ((coefficientRgCompensatingJet y).magnitude : ℝ) ≠ ⊤) :
    (∑ ν ∈ (uvPlaneTaggedSectionMaskComplement F.correction kept g
        (physicalT3TaggedPlaneFastRaw (fun i j => fastK (site i - site j)) loc
          (uvUnaryPlaneWindowEmit (d := b) site sites u emitK) inputs
          (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) tag orders
          (uvPlaneSupportSites sites)
          (JetKernel.localize p s (coefficientRgCompensatingJet y))) V ix emit I).support.filter Pν,
      ‖(uvPlaneTaggedSectionMaskComplement F.correction kept g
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
  have hs : 0 < s := G.scale_pos
  have hΛ := sum_exp_neg_anchorDist_le (c := c) (s := s) hc hs Y hY V
  refine uvPlaneTaggedSectionMaskComplement_support_coeffMass_le_of_pinDecay
    (full := F.correction) (kept := kept) g hS hB hIS hIB
    (fun i j => fastK (site i - site j)) loc (uvUnaryPlaneWindowEmit (d := b) site sites u emitK)
    inputs (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) tag orders
    (uvPlaneSupportSites sites) (JetKernel.localize p s (coefficientRgCompensatingJet y)) V ix emit I Pν
    (UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b) (uvPlaneSupportSites sites))
    hκ hs hc.le hW0 (uvPlaneAnchorDist Y hY) pin hlong hdist hW hΛ hBres ?_
  intro x₀ _
  exact uvOriginalPlaneQuartet_pinnedAddressReservedMass_le_of_allMarks D β ξ weights (b := b)
    fastK emitK site loc sites u inputs orders hsite y g G hκ hc.le ht cap hCap V A₀ V₀ F l₀ pin x₀

end TiltedIsing.Impl.RG.Packet3
