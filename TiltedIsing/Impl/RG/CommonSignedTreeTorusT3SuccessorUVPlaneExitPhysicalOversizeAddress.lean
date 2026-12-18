-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalBadMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeConnectingLengthLower
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import Mathlib.Tactic

/-! # An oversize primitive forces a long original fast address (M2, size part)

The internal connecting length of an input dominates its number of edges minus one
(`vacuumInputConnectingLength_edges_sub_one_le`), and the length of a fast history contains the
internal connecting length of every primitive. Hence a primitive with at least `N` edges forces
`N - 1 ≤ length`, and the oversize mask carries the reserve of `physicalT3_uvOriginalPlaneChild_badMass_le`
with `R = N - 1`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

/-- A primitive of a fast history with `N` edges forces `N - 1 ≤ h.outgoingLength y`. -/
theorem UVPlaneFastTupleHistory.edges_sub_one_le_outgoingLength {r : ℕ}
    {P : Fin (r+1) → TorusFirstTreesPlanarInput} (h : UVPlaneFastTupleHistory P)
    (y : Fin h.degree → Pt) (v : Fin (r+1)) :
    ((P v).edges.card : ℝ) - 1 ≤ h.outgoingLength y := by
  have h1 := vacuumInputConnectingLength_edges_sub_one_le (P v)
  have h2 : vacuumInputConnectingLength (P v) ≤ ∑ i, vacuumInputConnectingLength (P i) :=
    Finset.single_le_sum (fun i _ => vacuumInputConnectingLength_nonneg (P i)) (Finset.mem_univ v)
  have h3 : 0 ≤ h.selectedLength :=
    vacuumPlanarContractionLength_nonneg _ _ (fun _ _ => momentumNorm_nonneg _)
  have h4 : 0 ≤ ∑ i, firstIntegrationLatticeLength (h.outgoingDisplacement y i) :=
    Finset.sum_nonneg fun i _ => momentumNorm_nonneg _
  have h5 : h.length = (∑ i, vacuumInputConnectingLength (P i)) + h.selectedLength := rfl
  have h6 : h.outgoingLength y =
      h.length + ∑ i, firstIntegrationLatticeLength (h.outgoingDisplacement y i) := rfl
  linarith

/-- An original fast address is oversize at `N` when some primitive of its tuple has at least `N`
edges. The compensator address has no primitive. -/
@[expose] def UVPlaneFastRawAddress.Oversize {A : Finset TorusFirstTreesPlanarInput}
    {O : Finset ℕ} {d : ℕ} (N : ℝ) : UVPlaneFastRawAddress A O d → Prop
  | .inl _ => False
  | .inr ⟨_, _, P, _⟩ => ∃ v, N ≤ ((P v).val.edges.card : ℝ)

/-- An oversize fast address is long. -/
theorem uvPlaneFastRawAddress_oversize_length
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ} {d : ℕ} (sites : ℕ ≃ HexCoord)
    (N : ℝ) (a : UVPlaneFastRawAddress A O d) (ha : a.Oversize N) :
    N - 1 ≤ UVPlaneFastRawAddress.length (uvPlaneSupportSites sites) a := by
  rcases a with a | ⟨k, I, P, h⟩
  · exact absurd ha (by simp [UVPlaneFastRawAddress.Oversize])
  · obtain ⟨v, hv⟩ := ha
    rw [UVPlaneFastRawAddress.length_eq_assignedChildLength]
    have := UVPlaneFastTupleHistory.edges_sub_one_le_outgoingLength
      (UVPlaneFastTupleHistory.ofProduction h)
      (fun j => torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (h.2.2.2 j)).2) v
    simp only [Function.comp_apply] at this
    unfold uvPlaneAssignedChildLength
    linarith

/-- **Oversize mask.** The addresses of the original plane child with a primitive of at least `N`
edges carry at most `exp (-c sqrt (s (N - 1)))` times the reserved mass, with no condition on the
legs. All binders are those of `physicalT3_uvOriginalPlaneChild_badMass_le`. -/
theorem physicalT3_uvOriginalPlaneChild_oversizeMass_le
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d m : ℕ} (hm : 0 < m) (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (hsite : ∀ P ∈ A, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (pivot : Fin m) (pin : Pt) {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    {t : ℝ} (ht : 0 < t) (κ s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (cap : ℝ≥0∞)
    (hCap : ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (N : ℝ) :
    let S := uvPlaneSupportSites sites
    let l := coefficientRgCompensatingJet y
    let J := JetKernel.localize p s l
    let compCap := if m = 2 then ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*(l.magnitude : ℝ)) else 0
    let C := fun i j => fast (site i - site j)
    let wave := uvUnaryPlaneWindowEmit (d := d) site sites u emit
    let amp P := vacuumPlanarAllocatedAmplitude D β ξ weights P []
    (∑' v : {v : Fin m → JetLeg × Pt // (v pivot).2 = pin},
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) * jetPositionWeight κ s (Prod.snd ∘ v.val)) *
        ∑ h : UVPlaneFastRawAddress A O d,
          if h.Oversize N then
            ‖h.weight C loc wave amp S J [] m (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ₑ
          else 0) ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * (N - 1)))) *
        (((m.factorial : ℝ≥0∞) * cap + compCap) / ENNReal.ofReal (t^m)) := by
  intro S l J compCap C wave amp
  have h := physicalT3_uvOriginalPlaneChild_badMass_le D β ξ weights (d := d) (p := p) hm fast emit site loc sites u
    A O hsite pivot pin y ht κ s c hs hc cap hCap (N - 1) (fun _ => True) (fun h => h.Oversize N)
    (fun v _ h hb _ => uvPlaneFastRawAddress_oversize_length sites N h hb)
  simpa only [true_and] using h

end TiltedIsing.Impl.RG.Packet3
