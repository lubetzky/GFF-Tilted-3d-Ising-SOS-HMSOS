-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVOriginalPlaneDatumMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneRawChildPinnedMass

/-! # Pinned reserve on the original tagged plane fast addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- At a fast-child address the support enumeration stores the negative
mode coordinate. In this enumeration the length in the signed parent
partition is the one paid by the physical outgoing reserve. -/
theorem UVPlaneFastRawAddress.length_eq_assignedChildLength
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ} {d : ℕ}
    (sites : ℕ ≃ HexCoord) (k : O) (I : Finset (Fin (2*d)))
    (P : Fin (k.val+1) → A) (h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d) :
    UVPlaneFastRawAddress.length (uvPlaneSupportSites sites)
      (Sum.inr ⟨k,I,P,h⟩ : UVPlaneFastRawAddress A O d) =
      uvPlaneAssignedChildLength sites h := by
  simp only [UVPlaneFastRawAddress.length, uvPlaneAssignedChildLength, UVPlaneFastTupleHistory.outgoingLength]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [uvPlaneFastPatchDisplacement, uvPlaneSupportSites_windowOutput, neg_neg,
    UVPlaneFastTupleHistory.outgoingDisplacement, UVPlaneFastTupleHistory.emitterSite,
    UVPlaneFastTupleHistory.emitter, UVPlaneFastTupleHistory.ofProduction,
    uvPlaneEmissionDisplacement]
  rfl

private theorem fastHistoryWeight_eq_orderAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    {A : Finset TorusFirstTreesPlanarInput} {k : ℕ} (I : Finset (Fin (2*d)))
    (P : Fin (k+1) → A) (h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d) :
    physicalT3PlaneFastHistoryWeight C loc emit
      (fun a => vacuumPlanarAllocatedAmplitude D β ξ weights a []) (Subtype.val ∘ P) I h =
      (physicalT3PlaneOuterOrderRows D β ξ weights C loc emit A k [] I).amplitude
        ⟨P,Fin.elim0,h⟩ := by
  simp only [physicalT3PlaneFastHistoryWeight, physicalT3PlaneOuterOrderRows, PhysicalT3PlaneRows.bind,
    List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    sourceAllocatedDirections, List.ofFn_zero, List.filterMap_nil, Function.comp_apply]

private theorem sum_fast_rows_by_support
    {O I : Type} [Fintype O] [Fintype I] (K : O → Type) [∀ k, Fintype (K k)]
    (guard : Prop) [Decidable guard] (keep : I → Prop) [DecidablePred keep]
    (f : ∀ (k : O), I → K k → ℝ≥0∞) :
    (∑ j : Σ k : O, I × K k, if guard ∧ keep j.2.1 then f j.1 j.2.1 j.2.2 else 0) =
      if guard then ∑ k : O, ∑ i : {i // keep i}, ∑ j : K k, f k i.val j else 0 := by
  by_cases hg : guard
  · simp only [hg, true_and, ite_true, Fintype.sum_sigma, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    let term (i : I) := ∑ j : K k, f k i j
    rw [← Finset.sum_subtype (Finset.univ.filter keep) (by simp) term, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : keep i <;> simp [hi, term]
  · simp [hg]

private theorem sum_outer_order
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (k : ℕ) (I : Finset (Fin (2*d)))
    (f : (physicalT3PlaneOuterOrderRows D β ξ weights C loc emit A k [] I).Index → ℝ≥0∞) :
    (∑ j ∈ @Finset.univ _ (physicalT3PlaneOuterOrderRows D β ξ weights C loc emit A k [] I).finite,
      f j) = ∑ P : Fin (k+1) → A,
        ∑ h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d, f ⟨P,Fin.elim0,h⟩ := by
  classical
  let index := Σ P : Fin (k+1) → A, Σ _ : Fin ([] : SourceWord).length → Fin (k+1),
    PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d
  let term (j : index) := f j
  change (∑ j : index, term j) = ∑ P : Fin (k+1) → A,
    ∑ h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d, term ⟨P,Fin.elim0,h⟩
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P _
  let ownerUnique : Unique (Fin ([] : SourceWord).length → Fin (k+1)) :=
    ⟨⟨Fin.elim0⟩, fun f => funext fun j => Fin.elim0 j⟩
  exact (Fintype.sum_sigma (fun j : Σ _ : Fin ([] : SourceWord).length → Fin (k+1),
    PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d => term ⟨P,j⟩)).trans
    (Fintype.sum_unique (fun owner : Fin ([] : SourceWord).length → Fin (k+1) =>
      ∑ h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d, term ⟨P,owner,h⟩))

/-- For the empty word, the original tagged child addresses have the
same absolute length reserve as the physical raw query. The original
support test keeps the same exterior coordinate, including in the
compensator branch. -/
theorem uvPlaneFastRawAddress_reservedMass_eq
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d m : ℕ} {p : Fin 2 → ℝ × ℝ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p) (a : Fin m → JetLeg) (x : Fin m → Pt)
    (s c : ℝ) :
    let S := uvPlaneSupportSites sites
    let R := physicalT3PlaneOuterOrderRows D β ξ weights C loc emit A
    let L (k : O) U (h : (R k.val [] U).Index) := uvPlaneAssignedChildLength sites h.2.2
    let rows := physicalT3PlaneOuterRawRows J S O R [] m a x
    (∑ h : UVPlaneFastRawAddress A O d,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * UVPlaneFastRawAddress.length S h))) *
        ‖h.weight C loc emit (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) S J [] m a x‖ₑ) =
      rows.reservedMass (uvPlaneOuterRawRowLength J S O R L a x) s c := by
  classical
  intro S R L rows
  rw [uvPlaneOuterRawRows_reservedMass_eq, Fintype.sum_sum_type, Fintype.sum_unique, add_comm]
  let v := initialEndpoint_originalTuple (fun i => (a i).1) (fun i => -x i)
  let K := Σ k : O, Σ _ : Finset (Fin (2*d)), Σ P : Fin (k.val+1) → A,
    PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d
  let fastTerm (j : K) :=
    let h : UVPlaneFastRawAddress A O d := .inr j
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s * UVPlaneFastRawAddress.length S h))) *
      ‖h.weight C loc emit (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) S J [] m a x‖ₑ
  have hComp : ENNReal.ofReal (Real.exp (c * Real.sqrt
      (s * UVPlaneFastRawAddress.length S (.inl () : UVPlaneFastRawAddress A O d)))) *
      ‖UVPlaneFastRawAddress.weight C loc emit (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P [])
        S J [] m a x (.inl () : UVPlaneFastRawAddress A O d)‖ₑ = ‖J.value m a x‖ₑ := by
    simp [UVPlaneFastRawAddress.length, UVPlaneFastRawAddress.weight]
  change (∑ j : K, fastTerm j) + _ = _
  rw [hComp]
  apply congrArg (· + ‖J.value m a x‖ₑ)
  let guard := 2 ≤ m ∧ ∀ i, (a i).2 = JetMultiIndex.zero
  let keep (I : Finset (Fin (2*d))) :=
    I.image (firstTreeWindowOutput S d) = Finset.univ.image v
  let H (k : O) := Σ P : Fin (k.val+1) → A, PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d
  let ordTerm (k : O) (I : Finset (Fin (2*d))) (j : (R k.val [] I).Index) :=
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L k I j))) *
      ‖(initialEndpoint_orderingSign v * infraredFermiPhase p (fun i => (a i).1) x) *
        ((R k.val [] I).amplitude j * initialEndpoint_orderingSign
          (initialEndpoint_windowTuple S d I))‖ₑ
  let term (k : O) (I : Finset (Fin (2*d))) (j : H k) := ordTerm k I ⟨j.1,Fin.elim0,j.2⟩
  have hfast (k : O) (I : Finset (Fin (2*d))) (j : H k) :
      fastTerm ⟨k,I,j⟩ = if guard ∧ keep I then term k I j else 0 := by
    obtain ⟨P,h⟩ := j
    by_cases hg : guard
    · by_cases hi : keep I
      · rw [ite_eq_left ⟨hg,hi⟩]
        dsimp only [fastTerm, term, ordTerm, L]
        rw [UVPlaneFastRawAddress.length_eq_assignedChildLength]
        simp only [UVPlaneFastRawAddress.weight, true_and]
        change 2 ≤ m ∧ ∀ i, (a i).2 = JetMultiIndex.zero at hg
        change I.image (firstTreeWindowOutput S d) = Finset.univ.image
          (initialEndpoint_originalTuple (fun i => (a i).1) (fun i => -x i)) at hi
        rw [ite_eq_left hg, ite_eq_left hi, fastHistoryWeight_eq_orderAmplitude,
          mul_comm (initialEndpoint_orderingSign (initialEndpoint_windowTuple S d I))]
      · rw [ite_eq_right (fun h => hi h.2)]
        change 2 ≤ m ∧ ∀ i, (a i).2 = JetMultiIndex.zero at hg
        change ¬ I.image (firstTreeWindowOutput S d) = Finset.univ.image
          (initialEndpoint_originalTuple (fun i => (a i).1) (fun i => -x i)) at hi
        simp only [fastTerm, UVPlaneFastRawAddress.weight, true_and,
          ite_eq_left hg, ite_eq_right hi, enorm_zero, mul_zero]
    · rw [ite_eq_right (fun h => hg h.1)]
      change ¬ (2 ≤ m ∧ ∀ i, (a i).2 = JetMultiIndex.zero) at hg
      simp only [fastTerm, UVPlaneFastRawAddress.weight, true_and, ite_eq_right hg, enorm_zero, mul_zero]
  change _ = if guard then ∑ k : O, ∑ I : {I // keep I},
    ∑ j ∈ @Finset.univ _ (R k.val [] I.val).finite, ordTerm k I.val j else 0
  have hord (k : O) (I : Finset (Fin (2*d))) :
      (∑ j ∈ @Finset.univ _ (R k.val [] I).finite, ordTerm k I j) =
        ∑ j : H k, term k I j :=
    (sum_outer_order D β ξ weights C loc emit A k.val I (ordTerm k I)).trans
      (Fintype.sum_sigma (term k I)).symm
  simp only [hord]
  let e : (Σ k : O, Finset (Fin (2*d)) × H k) ≃ K :=
    Equiv.sigmaCongrRight (fun _ => (Equiv.sigmaEquivProd _ _).symm)
  rw [← e.sum_comp]
  have hsum : (∑ j : Σ k : O, Finset (Fin (2*d)) × H k, fastTerm (e j)) =
      ∑ j : Σ k : O, Finset (Fin (2*d)) × H k,
        if guard ∧ keep j.2.1 then term j.1 j.2.1 j.2.2 else 0 :=
    Finset.sum_congr rfl fun j _ => hfast j.1 j.2.1 j.2.2
  rw [hsum, sum_fast_rows_by_support]

/-- The physical pinned child bound on the original fast and compensator
addresses. The pin stays at the queried raw slot. A section, tag or
other restriction can remove rows before taking their individual norms. -/
theorem physicalT3_uvOriginalPlaneChild_pinnedReservedMass_le_of_allMarks
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d m : ℕ} (hm : 0 < m) (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (hsite : ∀ P ∈ A, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (pivot : Fin m) (pin : Pt) {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    {t : ℝ} (ht : 0 < t) (κ s c : ℝ) (hs : 0 < s) (cap : ℝ≥0∞)
    (hCap : ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (keep : (Fin m → JetLeg × Pt) → UVPlaneFastRawAddress A O d → Prop) :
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
          if keep v.val h then
            ENNReal.ofReal (Real.exp (c * Real.sqrt (s * UVPlaneFastRawAddress.length S h))) *
              ‖h.weight C loc wave amp S J [] m (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ₑ
          else 0) ≤ ((m.factorial : ℝ≥0∞) * cap + compCap) / ENNReal.ofReal (t^m) := by
  classical
  intro S l J compCap C wave amp
  let Q := {v : Fin m → JetLeg × Pt // (v pivot).2 = pin}
  let a (v : Q) := Prod.fst ∘ v.val
  let x (v : Q) := Prod.snd ∘ v.val
  let term (v : Q) (h : UVPlaneFastRawAddress A O d) :=
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s * UVPlaneFastRawAddress.length S h))) *
      ‖h.weight C loc wave amp S J [] m (a v) (x v)‖ₑ
  let W (v : Q) := ENNReal.ofReal (s ^ jetWordOrder (a v) * jetPositionWeight κ s (x v))
  let W' (v : Q) := ENNReal.ofReal (s ^ jetWordOrder (a v)) *
    ENNReal.ofReal (jetPositionWeight κ s (x v))
  let R := physicalT3PlaneOuterOrderRows D β ξ weights C loc wave A
  let L (k : O) U (h : (R k.val [] U).Index) := uvPlaneAssignedChildLength sites h.2.2
  let raw (v : Q) := (physicalT3PlaneOuterRawRows J S O R [] m (a v) (x v)).reservedMass
    (uvPlaneOuterRawRowLength J S O R L (a v) (x v)) s c
  let T := ENNReal.ofReal (t^m)
  have hraw : (∑' v : Q, T * (W' v * raw v)) ≤ (m.factorial : ℝ≥0∞) * cap + compCap :=
    physicalT3_uvPlaneChild_rawReservedMass_le_of_allMarks D β ξ weights
      (d := d) (p := p) hm fast emit site loc sites u A O hsite pivot pin y ht.le κ s c hs cap hCap
  change (∑' v : Q, W v * ∑ h, if keep v.val h then term v h else 0) ≤ _ / T
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ht m))) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [← ENNReal.tsum_mul_right]
  refine (ENNReal.tsum_le_tsum (fun v => ?_)).trans hraw
  have hmask : (∑ h, if keep v.val h then term v h else 0) ≤ raw v := by
    have heq : (∑ h, term v h) = raw v :=
      uvPlaneFastRawAddress_reservedMass_eq D β ξ weights C loc wave A O sites J (a v) (x v) s c
    rw [← heq]
    exact Finset.sum_le_sum fun h _ => by split_ifs <;> simp
  have hW : W v = W' v := ENNReal.ofReal_mul (pow_nonneg hs.le _)
  rw [hW, mul_comm _ T]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hmask)

/-- The individual history reserve for a physical correction layout
uses the original tagged children at their own pins. The section guard
and the selector act at the same addresses as in the signed plane
parent. The lower determinant stays grouped in each history. -/
theorem physicalT3_uvOriginalPlaneDatum_pinnedReservedMass_le_of_allMarks
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b r : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (hsite : ∀ P ∈ A, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp t : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (ht : 0 < t) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (F : PhysicalT3PlaneShellCutoff) (d : JetKernelOneStepColorDatum (r+1))
    (he : d.external = 4) (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (π : Equiv.Perm (Fin d.external)) (pin : Fin d.external) (x₀ : Pt) (V : Finset Pt)
    (keep : (Fin d.external → JetLeg × Pt) → UVPlaneDatumAddress F d (UVPlaneFastRawAddress A O b) → Prop) :
    let S := uvPlaneSupportSites sites
    let l := coefficientRgCompensatingJet y
    let J := JetKernel.localize p s l
    let K := UVPlaneFastRawAddress A O b
    let row (j : K) (w : SourceWord) (m : ℕ) (a : Fin m → JetLeg) (x : Fin m → Pt) :=
      if ∀ i, x i ∈ V then j.weight (fun i j => fast (site i - site j)) loc
        (uvUnaryPlaneWindowEmit site sites u emit)
        (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) S J w m a x
      else 0
    let L := UVPlaneFastRawAddress.length (P := A) (O := O) (d := b) S
    let m (i : Fin (r+1)) := (d.family.words i).length
    let comp (i : Fin (r+1)) :=
      if m i = 2 then ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*(l.magnitude : ℝ)) else 0
    let N i := (((m i).factorial : ℝ≥0∞) * cap + comp i) / ENNReal.ofReal (t^(m i))
    let vertex (z : F.internal d.pairs) : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs) :=
      ⟨Fin.elim0,π,z,h⟩
    (∑' v : {v : Fin d.external → JetLeg × Pt // (v pin).2 = x₀},
      ∑ z : F.internal d.pairs, ∑ j : Fin (r+1) → K,
        if keep v.val ⟨vertex z,j⟩ then
          ENNReal.ofReal (Real.exp (c * Real.sqrt (s * UVPlaneDatumAddress.length (F := F) (d := d) L (vertex z,j))) *
            jetPositionWeight κ s (Prod.snd ∘ v.val) * s ^ jetWordOrder (Prod.fst ∘ v.val)) *
            ‖UVPlaneDatumAddress.weight (F := F) (d := d) g.value row (v.val ∘ Fin.cast he.symm) (vertex z,j)‖ₑ
        else 0) ≤
      ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))⁻¹) *
        (ENNReal.ofReal ((Cg*s)^(d.pairs-h.1.val.toList.length)) *
          ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N i) := by
  classical
  intro S l J K row L m comp N vertex
  have hL (j : K) : 0 ≤ L j := by
    rcases j with j | ⟨k,I,P,h⟩
    · cases j
      exact le_rfl
    · change 0 ≤ UVPlaneFastRawAddress.length (uvPlaneSupportSites sites)
        (.inr ⟨k,I,P,h⟩ : UVPlaneFastRawAddress A O b)
      rw [UVPlaneFastRawAddress.length_eq_assignedChildLength]
      exact uvPlaneAssignedChildLength_nonneg sites h
  refine UVPlaneDatumAddress.pinned_reservedMass_le_of_childCaps
    g G hκ hc F d he h π pin x₀ row L hL N keep ?_
  intro i j x
  have hm : 0 < m i := by
    change 0 < (d.family.words i).length
    rw [d.length]
    omega
  have hchild := physicalT3_uvOriginalPlaneChild_pinnedReservedMass_le_of_allMarks
    D β ξ weights (d := b) (p := p) hm fast emit site loc sites u A O hsite j x y ht κ s c
    G.scale_pos cap (hCap x) (fun v _ => ∀ k, (v k).2 ∈ V)
  refine le_trans (le_of_eq (tsum_congr fun v => ?_)) hchild
  apply congrArg (ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) *
    jetPositionWeight κ s (Prod.snd ∘ v.val)) * ·)
  apply Finset.sum_congr rfl
  intro a _
  by_cases hv : ∀ k, (v.val k).2 ∈ V
  · simp only [row, Function.comp_apply, ite_eq_left hv]
    rw [ite_eq_left (show ∀ k : Fin (m i), (v.val k).2 ∈ V from hv)]
  · simp only [row, Function.comp_apply, ite_eq_right hv, enorm_zero, mul_zero]
    rw [ite_eq_right (show ¬ ∀ k : Fin (m i), (v.val k).2 ∈ V from hv)]

end TiltedIsing.Impl.RG.Packet3
