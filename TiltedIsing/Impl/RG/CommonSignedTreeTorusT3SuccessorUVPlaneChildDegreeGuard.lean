-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneChildLiteralMass
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesOrderedSupport

/-! # Degree selection on literal bare child queries -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

/-- A nonzero ordinary summand of the literal raw child query has the
same emitted degree as the child's full query. The assertion uses the
original ordered support sign, which vanishes on repeated physical
occurrences even when they have different labels in the query. -/
theorem uvPlaneChild_outputDegree_of_nonzeroRawAddress
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {r n d m : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (I : Finset (Fin (2*d)))
    (P : Fin (r+1) → ↥inputs) (z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d)
    (p : Fin 2 → ℝ × ℝ) (α : Fin m → Fin 4) (x : Fin m → Pt) :
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (fun a b => fast (site a - site b))
      loc (uvUnaryPlaneWindowEmit site sites u emit) inputs r [] I
    let v := initialEndpoint_originalTuple α (fun j => -x j)
    I.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) = Finset.univ.image v →
      (initialEndpoint_orderingSign v * infraredFermiPhase p α x) *
        (R.amplitude ⟨P, Fin.elim0, z⟩ *
          initialEndpoint_orderingSign (initialEndpoint_windowTuple (uvPlaneSupportSites sites) d I))
        ≠ 0 → (UVPlaneFastTupleHistory.ofProduction z).degree = m := by
  intro R v hI h
  have hs : initialEndpoint_orderingSign v ≠ 0 := by
    intro hz
    exact h (by rw [hz, zero_mul, zero_mul])
  have ha : R.amplitude ⟨P, Fin.elim0, z⟩ ≠ 0 := by
    intro hz
    exact h (by rw [hz, zero_mul, mul_zero])
  have hv : Function.Injective v := by
    by_contra hnv
    exact hs (by simpa only [initialEndpoint_orderedSupport, mul_one] using
      initialEndpoint_orderedSupport_repeated (fun _ => 1) v hnv)
  have hcard : I.card = m := by
    rw [← Finset.card_image_of_injective I (firstTreeWindowOutput_injective (uvPlaneSupportSites sites) d),
      hI, Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have hdeg := (uvPlaneTuple_windowRow_output_of_ne_zero D β ξ weights fast emit site loc sites u
    inputs I P z ha).1.2
  exact hdeg.symm.trans hcard

/-- Reindex the degree-matched bare addresses into the complete lower
history and its original assigned output labels. Coincident positions
and amplitudes retain their separate addresses. -/
def uvPlaneChildDegreeAddressEquiv
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ) (m d : ℕ) :
    (Σ i : UVPlaneChildDegreeWindow inputs orders m,
      Fin i.2.2.val.degree → Fin (2*d)) ≃
    (Σ k : orders, Σ P : Fin (k.val+1) → ↥inputs,
      {z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d //
        (UVPlaneFastTupleHistory.ofProduction z).degree = m}) where
  toFun := fun ⟨⟨k,P,h,hd⟩, f⟩ => ⟨k,P,⟨h.1,h.2.1,h.2.2,f⟩,hd⟩
  invFun := fun ⟨k,P,z,hd⟩ =>
    ⟨⟨k,P,⟨UVPlaneFastTupleHistory.ofProduction z,hd⟩⟩,z.2.2.2⟩
  left_inv := by rintro ⟨⟨k,P,⟨⟨b,t,h⟩,hd⟩⟩,f⟩; rfl
  right_inv := by rintro ⟨k,P,⟨⟨b,t,h,f⟩,hd⟩⟩; rfl

open scoped ENNReal in
/-- Erasing the degree-mismatched zero terms in a literal child query
leaves exactly the degree-window sum used for the complete all-marks
bound. The property can also be used after applying a length reserve
to each address. -/
theorem uvPlaneChild_degreeMass_eq_degreeWindow
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ) (m d : ℕ)
    (W : ∀ (k : orders) (P : Fin (k.val+1) → ↥inputs),
      PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d → ℝ≥0∞)
    (hW : ∀ k P z, (UVPlaneFastTupleHistory.ofProduction z).degree ≠ m → W k P z = 0) :
    (∑' (k : orders) (P : Fin (k.val+1) → ↥inputs) (z :
      PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d), W k P z) =
    ∑' (i : UVPlaneChildDegreeWindow inputs orders m) (f : Fin i.2.2.val.degree → Fin (2*d)),
      let h := i.2.2.val
      W i.1 i.2.1 ⟨h.1,h.2.1,h.2.2,f⟩ := by
  classical
  let E := uvPlaneChildDegreeAddressEquiv inputs orders m d
  let Z (k : orders) (P : Fin (k.val+1) → ↥inputs) :=
    {z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d //
      (UVPlaneFastTupleHistory.ofProduction z).degree = m}
  let V (j : Σ k : orders, Σ P : Fin (k.val+1) → ↥inputs, Z k P) :=
    W j.1 j.2.1 j.2.2.val
  have hPrune (k : orders) (P : Fin (k.val+1) → ↥inputs) :
      (∑' z, W k P z) = ∑' z : Z k P, W k P z.val := by
    let S : Set (PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d) :=
      {z | (UVPlaneFastTupleHistory.ofProduction z).degree = m}
    calc
      _ = ∑' z, S.indicator (W k P) z := by
        apply tsum_congr
        intro z
        by_cases hz : z ∈ S
        · exact (Set.indicator_of_mem hz _).symm
        · rw [Set.indicator_of_notMem hz, hW k P z hz]
      _ = _ := (tsum_subtype S (W k P)).symm
  calc
    _ = ∑' (k : orders) (P : Fin (k.val+1) → ↥inputs) (z : Z k P), W k P z.val :=
      tsum_congr fun k => tsum_congr (hPrune k)
    _ = ∑' j, V j :=
      (tsum_congr fun k =>
        (ENNReal.tsum_sigma' (fun j : Σ P, Z k P => W k j.1 j.2.val)).symm).trans
        (ENNReal.tsum_sigma' V).symm
    _ = ∑' j, V (E j) := (E.tsum_eq V).symm
    _ = _ := ENNReal.tsum_sigma' (fun j => V (E j))

open scoped ENNReal in
/-- The complete bare part of a literal raw child query has the all-marks
bound on its original addresses, with its own independent windows. The
length reserve is attached to the individual assigned emission before
summing. The amplitude is the signed empty-source readback. -/
theorem physicalT3_uvPlaneChild_bareFibreMass_le_of_allMarks
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d m : ℕ} (hm : 0 < m) (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ)
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (pivot : Fin m) (pin : Pt) (p : Fin 2 → ℝ × ℝ)
    {t : ℝ} (ht : 0 ≤ t) (κ s c : ℝ) (cap : ℝ≥0∞)
    (hCap : ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap) :
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (fun a b => fast (site a - site b))
      loc (uvUnaryPlaneWindowEmit site sites u emit) inputs
    let Q := {v : Fin m → JetLeg × Pt // (v pivot).2 = pin}
    let weight (k : orders) (P : Fin (k.val+1) → ↥inputs)
        (z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d)
        (U : Finset (Fin (2*d))) (v : Q) :=
      let a := Prod.fst ∘ v.val
      let x := Prod.snd ∘ v.val
      let q := initialEndpoint_originalTuple (Prod.fst ∘ a) (fun j => -x j)
      let h := UVPlaneFastTupleHistory.ofProduction z
      let y j := torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (z.2.2.2 j)).2
      let amp :=
        if ∀ j, (a j).2 = JetMultiIndex.zero then
          if Finset.univ.image q = U.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) then
            (initialEndpoint_orderingSign q * infraredFermiPhase p (Prod.fst ∘ a) x) *
              ((R k.val [] U).amplitude ⟨P,Fin.elim0,z⟩ *
                initialEndpoint_orderingSign (initialEndpoint_windowTuple (uvPlaneSupportSites sites) d U))
          else 0
        else 0
      ENNReal.ofReal (t^m) *
        ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.outgoingLength y))) *
        (ENNReal.ofReal (s ^ jetWordOrder a) *
          ENNReal.ofReal (jetPositionWeight κ s x) * ‖amp‖ₑ)
    (∑' (k : orders) (P : Fin (k.val+1) → ↥inputs)
      (z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d),
      ∑ U, ∑' v, weight k P z U v) ≤ (m.factorial : ℝ≥0∞) * cap := by
  classical
  intro R Q weight
  let W k P z := ∑ U, ∑' v, weight k P z U v
  have hW (k : orders) (P : Fin (k.val+1) → ↥inputs)
      (z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d)
      (hz : (UVPlaneFastTupleHistory.ofProduction z).degree ≠ m) : W k P z = 0 := by
    apply Finset.sum_eq_zero
    intro U _
    refine (tsum_congr (g := fun _ => 0) (fun v => ?_)).trans tsum_zero
    let a := Prod.fst ∘ v.val
    let x := Prod.snd ∘ v.val
    let q := initialEndpoint_originalTuple (Prod.fst ∘ a) (fun j => -x j)
    let g := (initialEndpoint_orderingSign q * infraredFermiPhase p (Prod.fst ∘ a) x) *
      ((R k.val [] U).amplitude ⟨P,Fin.elim0,z⟩ *
        initialEndpoint_orderingSign (initialEndpoint_windowTuple (uvPlaneSupportSites sites) d U))
    let amp := if ∀ j, (a j).2 = JetMultiIndex.zero then
      if Finset.univ.image q = U.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) then g
      else 0 else 0
    have hAmp : amp = 0 := by
      unfold amp
      split
      · split
        · rename_i hI
          exact not_not.mp (mt
            (uvPlaneChild_outputDegree_of_nonzeroRawAddress D β ξ weights fast emit site loc
              sites u inputs U P z p (Prod.fst ∘ a) x hI.symm) hz)
        · rfl
      · rfl
    change ENNReal.ofReal (t^m) * _ *
      (ENNReal.ofReal (s ^ jetWordOrder a) * ENNReal.ofReal (jetPositionWeight κ s x) * ‖amp‖ₑ) = 0
    simp only [hAmp, enorm_zero, mul_zero]
  change (∑' (k : orders) (P : Fin (k.val+1) → ↥inputs)
    (z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d), W k P z) ≤ _
  rw [uvPlaneChild_degreeMass_eq_degreeWindow inputs orders m d W hW]
  have h := physicalT3_uvPlaneChild_literalMass_le_of_allMarks D β ξ weights (d := d) hm fast emit site loc
    sites u inputs orders hsite pivot pin p ht κ s c cap hCap
  dsimp only at h
  simp only [tsum_fintype, ← ENNReal.tsum_mul_left, mul_assoc] at h
  simp only [W, weight, R, Q, tsum_fintype, mul_assoc]
  refine le_trans ?_ h
  apply Finset.sum_le_sum
  rintro ⟨k,P,⟨⟨b,T,g⟩,hd⟩⟩ _
  exact le_rfl

end TiltedIsing.Impl.RG.Packet3
