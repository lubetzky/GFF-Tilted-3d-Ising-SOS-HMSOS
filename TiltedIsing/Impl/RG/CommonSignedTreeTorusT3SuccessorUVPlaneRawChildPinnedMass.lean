-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneRawChildReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneChildDegreeGuard
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleOutgoingReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCompensatorDegreeMass
import Mathlib.Tactic

/-! # Pinned weighted mass on the complete raw plane child fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- Length of an ordinary child read from its original primitive tuple,
selected fast tree and every labelled outgoing assignment in the window. -/
@[expose] noncomputable def uvPlaneAssignedChildLength
    {r d : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput}
    (sites : ℕ ≃ HexCoord) (z : PhysicalFieldBarePlanarHistory P d) : ℝ :=
  (UVPlaneFastTupleHistory.ofProduction z).outgoingLength
    (fun j => torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (z.2.2.2 j)).2)

theorem uvPlaneAssignedChildLength_nonneg
    {r d : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput}
    (sites : ℕ ≃ HexCoord) (z : PhysicalFieldBarePlanarHistory P d) :
    0 ≤ uvPlaneAssignedChildLength sites z := by
  let h := UVPlaneFastTupleHistory.ofProduction z
  change 0 ≤ h.length + ∑ i, firstIntegrationLatticeLength (h.outgoingDisplacement _ i)
  exact add_nonneg h.length_nonneg (Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _)

/-- The literal child query for a plane correction has a common bound
for its bare and compensating addresses. The degree radius multiplies
both parts. The compensated part has length zero before the correction
adds its selected lengths. -/
theorem physicalT3_uvPlaneChild_rawReservedMass_le_of_allMarks
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d m : ℕ} (hm : 0 < m) (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ)
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (pivot : Fin m) (pin : Pt) {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    {t : ℝ} (ht : 0 ≤ t) (κ s c : ℝ) (hs : 0 < s) (cap : ℝ≥0∞)
    (hCap : ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap) :
    let l := coefficientRgCompensatingJet y
    let J := JetKernel.localize p s l
    let compCap := if m = 2 then ENNReal.ofReal (t^2) * ENNReal.ofReal (14 * s * (l.magnitude : ℝ)) else 0
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (fun a b => fast (site a - site b))
      loc (uvUnaryPlaneWindowEmit site sites u emit) inputs
    let L (k : orders) (U : Finset (Fin (2*d))) (h : (R k.val [] U).Index) :=
      uvPlaneAssignedChildLength sites h.2.2
    (∑' v : {v : Fin m → JetLeg × Pt // (v pivot).2 = pin},
      let a := Prod.fst ∘ v.val
      let x := Prod.snd ∘ v.val
      let row := physicalT3PlaneOuterRawRows J (uvPlaneSupportSites sites) orders R [] m a x
      ENNReal.ofReal (t^m) * (ENNReal.ofReal (s ^ jetWordOrder a) *
        ENNReal.ofReal (jetPositionWeight κ s x) *
          row.reservedMass (uvPlaneOuterRawRowLength J (uvPlaneSupportSites sites) orders R L a x) s c)) ≤
      (m.factorial : ℝ≥0∞) * cap + compCap := by
  classical
  intro l J compCap R L
  have hComp := physicalT3_uvPlaneCompensator_degreeRadiusMass_le p y pivot pin κ hs t
  let Q := {v : Fin m → JetLeg × Pt // (v pivot).2 = pin}
  let w (v : Q) := ENNReal.ofReal (t^m) *
    ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val)) *
    ENNReal.ofReal (jetPositionWeight κ s (Prod.snd ∘ v.val))
  let comp (v : Q) := ‖J.value m (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ₑ
  let A (k : orders) (P : Fin (k.val+1) → ↥inputs)
      (z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d)
      (U : Finset (Fin (2*d))) (v : Q) :=
    let a := Prod.fst ∘ v.val
    let x := Prod.snd ∘ v.val
    let q := initialEndpoint_originalTuple (Prod.fst ∘ a) (fun j => -x j)
    let amp :=
      if ∀ j, (a j).2 = JetMultiIndex.zero then
        if Finset.univ.image q = U.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) then
          (initialEndpoint_orderingSign q * infraredFermiPhase p (Prod.fst ∘ a) x) *
            ((R k.val [] U).amplitude ⟨P,Fin.elim0,z⟩ *
              initialEndpoint_orderingSign (initialEndpoint_windowTuple (uvPlaneSupportSites sites) d U))
        else 0
      else 0
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s * uvPlaneAssignedChildLength sites z))) * ‖amp‖ₑ
  have hOrdinary : (∑' v : Q, ∑' (k : orders) (P : Fin (k.val+1) → ↥inputs)
      (z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d) (U : Finset (Fin (2*d))),
      w v * A k P z U v) ≤ (m.factorial : ℝ≥0∞) * cap := by
    let H (v : Q) (k : orders) (P : Fin (k.val+1) → ↥inputs)
        (z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d) (U : Finset (Fin (2*d))) :=
      w v * A k P z U v
    change (∑' v, ∑' k, ∑' P, ∑' z, ∑' U, H v k P z U) ≤ _
    rw [ENNReal.tsum_comm]
    apply le_trans _ (physicalT3_uvPlaneChild_bareFibreMass_le_of_allMarks D β ξ weights (d := d) hm
      fast emit site loc sites u inputs orders hsite pivot pin p ht κ s c cap hCap)
    apply ENNReal.tsum_le_tsum
    intro k
    rw [ENNReal.tsum_comm]
    apply ENNReal.tsum_le_tsum
    intro P
    rw [ENNReal.tsum_comm]
    apply ENNReal.tsum_le_tsum
    intro z
    rw [ENNReal.tsum_comm, tsum_fintype]
    apply Finset.sum_le_sum
    intro U _
    apply ENNReal.tsum_le_tsum
    intro v
    simp only [H, w, A, uvPlaneAssignedChildLength, mul_assoc]
    exact le_of_eq (by ac_rfl)
  let seen (v : Q) :=
    (physicalT3PlaneOuterRawRows J (uvPlaneSupportSites sites) orders R [] m
      (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)).reservedMass
      (uvPlaneOuterRawRowLength J (uvPlaneSupportSites sites) orders R L
        (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)) s c
  have hSeen (v : Q) : seen v ≤
      (∑' (k : orders) (P : Fin (k.val+1) → ↥inputs)
        (z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d) (U : Finset (Fin (2*d))),
        A k P z U v) + comp v := by
    dsimp only [seen]
    rw [uvPlaneOuterRawRows_reservedMass_eq]
    by_cases hg : 2 ≤ m ∧ ∀ j, ((Prod.fst ∘ v.val) j).2 = JetMultiIndex.zero
    · rw [ite_eq_left hg]
      apply add_le_add_left
      rw [tsum_fintype]
      apply Finset.sum_le_sum
      intro k _
      let T (P : Fin (k.val+1) → ↥inputs) := PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d
      let V := {U : Finset (Fin (2*d)) // U.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) =
        Finset.univ.image (initialEndpoint_originalTuple (fun i => ((Prod.fst ∘ v.val) i).1)
          (fun i => -(Prod.snd ∘ v.val) i))}
      have hOrder : (∑' (P : Fin (k.val+1) → ↥inputs) (z : T P) (U : Finset (Fin (2*d))),
          A k P z U v) = ∑' (U : Finset (Fin (2*d))) (P : Fin (k.val+1) → ↥inputs) (z : T P),
            A k P z U v :=
        (tsum_congr fun _ => ENNReal.tsum_comm).trans ENNReal.tsum_comm
      rw [hOrder]
      let W (U : V) (j : (R k.val [] U.val).Index) :=
        ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L k U.val j))) *
          ‖(initialEndpoint_orderingSign (initialEndpoint_originalTuple
            (fun i => ((Prod.fst ∘ v.val) i).1) (fun i => -(Prod.snd ∘ v.val) i)) *
            infraredFermiPhase p (fun i => ((Prod.fst ∘ v.val) i).1) (Prod.snd ∘ v.val)) *
            ((R k.val [] U.val).amplitude j *
              initialEndpoint_orderingSign (initialEndpoint_windowTuple (uvPlaneSupportSites sites) d U.val))‖ₑ
      change (∑ U : V, ∑ j ∈ @Finset.univ (R k.val [] U.val).Index (R k.val [] U.val).finite, W U j) ≤ _
      rw [← tsum_fintype (L := SummationFilter.unconditional V)]
      refine le_trans (ENNReal.tsum_le_tsum ?_)
        (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _)
      intro U
      simp only [tsum_fintype]
      change (∑ j : Σ P : Fin (k.val+1) → ↥inputs,
        Σ _ : Fin ([] : SourceWord).length → Fin (k.val+1), T P, W U j) ≤ _
      rw [Fintype.sum_sigma]
      apply Finset.sum_le_sum
      intro P _
      letI ownerUnique : Unique (Fin ([] : SourceWord).length → Fin (k.val+1)) :=
        ⟨⟨Fin.elim0⟩, fun f => funext fun j => Fin.elim0 j⟩
      rw [Fintype.sum_sigma, Fintype.sum_unique]
      change (∑ z : T P, W U ⟨P, Fin.elim0, z⟩) ≤ _
      apply Finset.sum_le_sum
      intro z _
      have hzero : ∀ j, (v.val j).1.2 = JetMultiIndex.zero := hg.2
      have hSupport : Finset.univ.image (initialEndpoint_originalTuple (fun i => (v.val i).1.1)
          (fun j => -(v.val j).2)) =
          U.val.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) := U.property.symm
      change W U ⟨P, Fin.elim0, z⟩ ≤ A k P z U.val v
      have hPoint : A k P z U.val v = W U ⟨P, Fin.elim0, z⟩ := by
        simp only [A, W, L, Function.comp_def, ite_eq_left hzero, ite_eq_left hSupport]
      exact hPoint.ge
    · rw [ite_eq_right hg, zero_add]
      exact le_add_self
  simp only [← mul_assoc]
  change (∑' v, w v * seen v) ≤ _
  refine (ENNReal.tsum_le_tsum (fun v => mul_le_mul' le_rfl (hSeen v))).trans ?_
  simp only [mul_add, ENNReal.tsum_add]
  simp_rw [ENNReal.tsum_mul_left] at hOrdinary
  exact add_le_add hOrdinary (by simpa only [w, comp, compCap, mul_assoc] using hComp)

end TiltedIsing.Impl.RG.Packet3
