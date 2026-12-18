-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVOriginalPlaneChildMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlanePreparedQuarticReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlanePreparedQuarticReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlanePreparedRowLength
import Mathlib.Tactic

/-! # Individual reserves for the original nested plane quartets -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

private theorem datumRow_eq_of_external {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (x : Fin m → Pt), (R [] m b x).Index → ℝ)
    (s c : ℝ) {r n : ℕ}
    (d : JetKernelOneStepColorDatum (r+1)) (he : d.external = n)
    (b : Fin n → JetLeg) (x : Fin n → Pt) :
    let α := b ∘ Fin.cast he
    let y := x ∘ Fin.cast he
    (F.fieldDatumRows g d R [] n b x).reservedMass
        (F.fieldDatumRowLength g R L d n b x) s c =
      (physicalT3PlaneVertexRows d.family [] (F.internal d.pairs) d.mask
        g.value (fun _ => R) α y).reservedMass
        (physicalT3PlaneCorrectionRowLength d.family (F.internal d.pairs) d.mask
          g.value R L α y) s c := by
  subst n
  exact PhysicalT3PlaneShellCutoff.fieldDatumRowLength_eq F g R L d b x s c

/-- Use one finite address type at each query of an original raw plane row. -/
@[expose] noncomputable def uvPlaneRawRowsOfAddress {H : Type} [Fintype H]
    (raw : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ) :
    PhysicalT3PlaneCoefficientRows :=
  fun w n b x => ⟨H, inferInstance, fun j => raw j w n b x⟩

/-- Read the length-weighted mass on an original correction datum before
exterior collection. A failed mask gives a zero contribution on the
full child tuple carrier. -/
theorem UVPlaneDatumAddress.sum_reservedNorm_eq_fieldDatumRows_on_original
    {H : Type} [Fintype H] {r : ℕ} {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlaneShellCutoff) (d : JetKernelOneStepColorDatum (r+1))
    (g : JetKernelOneStepPairingData p)
    (raw : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (len : H → ℝ) (q : Fin 4 → JetLeg × Pt) (s c : ℝ) :
    let R := uvPlaneRawRowsOfAddress raw
    (∑ h : UVPlaneDatumAddress F d H,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.length len))) * ‖h.weight g.value raw q‖ₑ) =
      (F.fieldDatumRows g d R [] 4 (Prod.fst ∘ q) (Prod.snd ∘ q)).reservedMass
        (F.fieldDatumRowLength g R (fun _ _ _ => len) d _ _ _) s c := by
  classical
  intro R
  by_cases he : d.external = 4
  · rw [datumRow_eq_of_external F g R (fun _ _ _ => len) s c d he]
    let b := Prod.fst ∘ q ∘ Fin.cast he
    let x := Prod.snd ∘ q ∘ Fin.cast he
    let word (v : @PhysicalT3ProductionVertex (r+1) d.pairs d.external
        d.family [] (F.internal d.pairs)) (i : Fin (r+1)) :=
      @physicalT3PlaneChildWord (r+1) d.pairs d.external d.family []
        (F.internal d.pairs) b x v i
    let fac (v : @PhysicalT3ProductionVertex (r+1) d.pairs d.external
        d.family [] (F.internal d.pairs)) :=
      @physicalT3PlaneVertexFactor r d.pairs d.external d.family [] (F.internal d.pairs) g.value v
    have hsplit := @physicalT3PlaneCorrectionRow_reservedMass_eq r d.pairs d.external
      d.family (F.internal d.pairs) d.mask g.value R (fun _ _ _ => len) b x s c
    refine Eq.trans ?_ hsplit.symm
    change (∑ h : (@PhysicalT3ProductionVertex (r+1) d.pairs d.external
      d.family [] (F.internal d.pairs)) × (Fin (r+1) → H), _) = _
    simp only [UVPlaneDatumAddress.weight, dite_eq_left he]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    change (∑ j : Fin (r+1) → H,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
        ((∑ i, len (j i)) + physicalT3PlaneVertexSelectedLength v)))) *
        ‖fac v * ∏ i, (if d.mask i (Prod.fst ∘ word v i) then
          raw (j i) [] _ (Prod.fst ∘ word v i) (Prod.snd ∘ word v i) else 0)‖ₑ) =
      if ∀ i, d.mask i (Prod.fst ∘ word v i) then
        ∑ j : Fin (r+1) → H,
          ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
            ((∑ i, len (j i)) + physicalT3PlaneVertexSelectedLength v)))) *
            ‖fac v * ∏ i, raw (j i) [] _ (Prod.fst ∘ word v i) (Prod.snd ∘ word v i)‖ₑ
      else 0
    by_cases hm : ∀ i, d.mask i (Prod.fst ∘ word v i)
    · simp only [ite_eq_left hm, ite_eq_left (hm _)]
    · rw [ite_eq_right hm]
      obtain ⟨i,hi⟩ := not_forall.mp hm
      apply Finset.sum_eq_zero
      intro j _
      have hz : (∏ l, if d.mask l (Prod.fst ∘ word v l) then
          raw (j l) [] _ (Prod.fst ∘ word v l) (Prod.snd ∘ word v l) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      rw [hz, mul_zero, enorm_zero, mul_zero]
  · have hEmpty : F.fieldDatumRows g d R [] 4 (Prod.fst ∘ q) (Prod.snd ∘ q) =
        PhysicalT3PlaneRows.empty := by
      unfold PhysicalT3PlaneShellCutoff.fieldDatumRows
      rw [dite_eq_right (Ne.symm he)]
    rw [reservedMass_eq_zero_of_eq_empty hEmpty]
    simp only [UVPlaneDatumAddress.weight, dite_eq_right he, enorm_zero, mul_zero, Finset.sum_const_zero]

/-- Use the original nested address at each ordered quartet query.
The upper test consumes degree four. Other query degrees are zero. -/
@[expose] noncomputable def uvOriginalPlaneQuartetRowsOfAddress
    {H : Type} [Fintype H] {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (raw : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ) :
    PhysicalT3PlaneCoefficientRows :=
  fun _ n b x =>
    ⟨UVPlaneQuartetNestedAddress F H, inferInstance,
      fun h => if hn : n = 4 then
        h.weight g raw ((fun i => (b i, x i)) ∘ Fin.cast hn.symm) (fun _ _ => 1) else 0⟩

private theorem originalQuartet_reservedMass_eq_branches
    {H : Type} [Fintype H] {p : Fin 2 → ℝ × ℝ}
    (C : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (raw : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (len : H → ℝ) (b : Fin 4 → JetLeg) (x : Fin 4 → Pt) (s c : ℝ) :
    let R := uvPlaneRawRowsOfAddress raw
    let L : ∀ m a y, (R [] m a y).Index → ℝ := fun _ _ _ => len
    (uvOriginalPlaneQuartetRowsOfAddress C g raw [] 4 b x).reservedMass
      (UVPlaneQuartetNestedAddress.length len) s c =
      (R [] 4 b x).reservedMass (L 4 b x) s c +
        (∑ d : C.self, (C.fieldDatumRows g d.val.datum R [] 4 b x).reservedMass
          (C.fieldDatumRowLength g R L d.val.datum 4 b x) s c) +
        ∑ d : C.branch, (C.fieldDatumRows g d.val.2 R [] 4 b x).reservedMass
          (C.fieldDatumRowLength g R L d.val.2 4 b x) s c := by
  classical
  intro R L
  let q (i : Fin 4) := (b i, x i)
  let term (h : UVPlaneQuartetNestedAddress C H) :=
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.length len))) * ‖h.weight g raw q (fun _ _ => 1)‖ₑ
  let rows := uvOriginalPlaneQuartetRowsOfAddress C g raw [] 4 b x
  have hRows :
      rows.reservedMass (UVPlaneQuartetNestedAddress.length len) s c =
        ∑ h : UVPlaneQuartetNestedAddress C H, term h := by
    change (∑ h ∈ @Finset.univ (UVPlaneQuartetNestedAddress C H) rows.finite, term h) = _
    exact congrArg (fun S => ∑ h ∈ S, term h)
      (congrArg (@Finset.univ (UVPlaneQuartetNestedAddress C H)) (Subsingleton.elim _ _))
  have hSplit :
      (∑ h : UVPlaneQuartetNestedAddress C H, term h) =
        (∑ h : H, term (.inl h)) +
        (∑ d : C.self, ∑ h : UVPlaneDatumAddress C d.val.datum H, term (.inr (.inl ⟨d,h⟩))) +
        (∑ d : C.branch, ∑ h : UVPlaneDatumAddress C d.val.2 H, term (.inr (.inr ⟨d,h⟩))) := by
    change (∑ h : H ⊕ ((Σ d : C.self, UVPlaneDatumAddress C d.val.datum H) ⊕
      (Σ d : C.branch, UVPlaneDatumAddress C d.val.2 H)), term h) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, add_assoc]
  have hCarry : (∑ h : H, term (.inl h)) = (R [] 4 b x).reservedMass (L 4 b x) s c := by
    change (∑ h : H, term (.inl h)) = ∑ h ∈ @Finset.univ H (R [] 4 b x).finite, _
    rw [show @Finset.univ H (R [] 4 b x).finite = (Finset.univ : Finset H) from
      congrArg (@Finset.univ H) (Subsingleton.elim _ _)]
    simp only [term, UVPlaneQuartetNestedAddress.weight, UVPlaneQuartetNestedAddress.length,
      Finset.prod_const_one, one_mul]
    rfl
  have hSelf (d : C.self) :
      (∑ h : UVPlaneDatumAddress C d.val.datum H, term (.inr (.inl ⟨d,h⟩))) =
        (C.fieldDatumRows g d.val.datum R [] 4 b x).reservedMass
          (C.fieldDatumRowLength g R L d.val.datum 4 b x) s c := by
    refine Eq.trans ?_ (UVPlaneDatumAddress.sum_reservedNorm_eq_fieldDatumRows_on_original
      C d.val.datum g raw len q s c)
    simp only [term, UVPlaneQuartetNestedAddress.weight, UVPlaneQuartetNestedAddress.length,
      Finset.prod_const_one, one_mul]
  have hBranch (d : C.branch) :
      (∑ h : UVPlaneDatumAddress C d.val.2 H, term (.inr (.inr ⟨d,h⟩))) =
        (C.fieldDatumRows g d.val.2 R [] 4 b x).reservedMass
          (C.fieldDatumRowLength g R L d.val.2 4 b x) s c := by
    refine Eq.trans ?_ (UVPlaneDatumAddress.sum_reservedNorm_eq_fieldDatumRows_on_original
      C d.val.2 g raw len q s c)
    simp only [term, UVPlaneQuartetNestedAddress.weight, UVPlaneQuartetNestedAddress.length,
      Finset.prod_const_one, one_mul]
  exact (hRows.trans hSplit).trans (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) hCarry (Finset.sum_congr rfl fun d _ => hSelf d))
    (Finset.sum_congr rfl fun d _ => hBranch d))

/-- The original carry, self and branching histories have the same individual
length-weighted mass as the independently prepared shell-zero rows. -/
theorem uvOriginalPlaneQuartet_addressReservedMass_eq_prepared
    {H : Type} [Fintype H] {p : Fin 2 → ℝ × ℝ}
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData p)
    (raw : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (len : H → ℝ) (b : Fin 4 → JetLeg) (x : Fin 4 → Pt) (s c : ℝ) :
    let D := physicalKernelChart A false
    let hist (k : ℕ) := (PhysicalT2BulkHistory.state A V k).1
    let R := uvPlaneRawRowsOfAddress raw
    let L : ∀ m a y, (R [] m a y).Index → ℝ := fun _ _ _ => len
    (uvOriginalPlaneQuartetRowsOfAddress F.correction g raw [] 4 b x).reservedMass
      (UVPlaneQuartetNestedAddress.length len) s c =
      (physicalT3PlanePreparedRows D F hist l g R 0 [] 4 b x).reservedMass
        (physicalT3PlanePreparedZeroRowLength D F hist l g R L 4 b x) s c := by
  intro D hist R L
  exact (originalQuartet_reservedMass_eq_branches F.correction g raw len b x s c).trans
    (physicalT3_planePreparedZero_reservedMass_eq_branches A V F l g R L 4 b x s c).symm

/-- Summing over the same orders and sites with a fixed outgoing site
transfers the pointwise reserve equality to the pinned test domain. -/
theorem uvOriginalPlaneQuartet_pinnedAddressReservedMass_eq_prepared
    {H : Type} [Fintype H] {p : Fin 2 → ℝ × ℝ}
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData p)
    (raw : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (len : H → ℝ) (κ s c : ℝ) (pin : Fin 4) (site : Pt) :
    let D := physicalKernelChart A false
    let hist (k : ℕ) := (PhysicalT2BulkHistory.state A V k).1
    let R := uvPlaneRawRowsOfAddress raw
    let L : ∀ m b x, (R [] m b x).Index → ℝ := fun _ _ _ => len
    uvPlanePinnedReservedMass (uvOriginalPlaneQuartetRowsOfAddress F.correction g raw)
      (fun _ _ => UVPlaneQuartetNestedAddress.length len) κ s c pin site =
      uvPlanePinnedReservedMass (physicalT3PlanePreparedRows D F hist l g R 0)
        (physicalT3PlanePreparedZeroRowLength D F hist l g R L 4) κ s c pin site := by
  intro D hist R L
  unfold uvPlanePinnedReservedMass
  apply tsum_congr
  intro v
  exact congrArg (_ * ·) (uvOriginalPlaneQuartet_addressReservedMass_eq_prepared
    A V F l g raw len (Prod.fst ∘ v.val) (Prod.snd ∘ v.val) s c)

end TiltedIsing.Impl.RG.Packet3
