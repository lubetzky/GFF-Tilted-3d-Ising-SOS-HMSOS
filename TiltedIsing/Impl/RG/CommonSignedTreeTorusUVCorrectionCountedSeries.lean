-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionCountedContractions
import all TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickSelf
import Mathlib.Tactic

/-! # Absolute series of the signed allocated cutoff corrections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- The relative norm of the signed contraction, before assigning its
engineering field weight. -/
@[expose] noncomputable def physicalUVCorrectionAllocatedDatumRow
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (κ : ℝ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (typ : Fin m → Fin 3) :
    CorrectionRetainedWord (⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩ : Fin d.external) m → ℝ :=
  let s := infraredScale O.shell 0
  let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  let U : SourceWord → Raw := fun e => match e with
    | [] => V.value
    | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
  fun z =>
    let word := List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j), typ j))
    correctionRetainedWordWeight κ (s/2) z *
      ‖((r+1).factorial : ℂ)⁻¹ * allocate word U
        (fun W => sourceRGRawColorContraction g (r+1) d W d.external
          (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val))‖

/-- The signed allocated field-bearing coefficient from one canonical
datum, in native-scale field and spatial units. The first retained
field fixes the common translation of the original labelled marks. -/
@[expose] noncomputable def physicalUVCorrectionAllocatedDatumMass
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (κ ρ : ℝ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (typ : Fin m → Fin 3) : ℝ :=
  let s := infraredScale O.shell 0
  (ρ ^ d.external * (s/2) ^ ((d.external : ℝ)/2 - 2)) *
    ∑' z, physicalUVCorrectionAllocatedDatumRow O V w κ d typ z

private theorem physicalUVCorrectionAllocatedDatumMass_nonneg
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {r m : ℕ}
    (d : JetKernelOneStepColorDatum (r+1)) (typ : Fin m → Fin 3) :
    0 ≤ physicalUVCorrectionAllocatedDatumMass O V w κ ρ d typ := by
  have hs : 0 < infraredScale O.shell 0 := div_pos O.shell.dStar.property (by positivity)
  unfold physicalUVCorrectionAllocatedDatumMass physicalUVCorrectionAllocatedDatumRow correctionRetainedWordWeight
  positivity

/-- For a fixed profile, summing the signed allocated contractions in
absolute value uses the previously counted relative mass. Selection,
colour, and all source allocations are summed here. -/
theorem physicalUVCorrection_allocatedDatumMass_sum_le_of_outerBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L M sites y) a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    {r m : ℕ} (degree retained : Fin (r+1) → ℕ) (typ : Fin m → Fin 3) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let datum (S : JetKernelOneStepSelections (fun i => degree i + 2) retained)
        (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    (∑ S, ∑ b, physicalUVCorrectionAllocatedDatumMass O V w κ ρ (datum S b) typ) ≤
      physicalUVCorrectionRetainedMass O V w κ ρ degree retained typ := by
  intro w datum
  let s := infraredScale O.shell 0
  let n := ∑ i, retained i
  let E := ρ ^ n * (s/2) ^ ((n : ℝ)/2 - 2)
  let C := (((r+1).factorial : ℝ) * (s^2)^r)⁻¹
  let count (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) := Fintype.card {j : Fin m // owner j = i}
  let labels (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) :=
    (Fintype.equivFin {j : Fin m // owner j = i}).symm
  let R (owner : Fin m → Fin (r+1)) (S) (b) :=
    let d := datum S b
    ∑ h, ∑' v, physicalUVCorrectionColorRow O V w κ d
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩ owner typ (count owner) (labels owner) h v
  have hs := G.scale_pos
  have hE : 0 ≤ E := by unfold E; positivity
  have hHist := (physicalUVCorrection_colorRows_allocation_mass_le_of_outerBudgets Q Kf L M sites y
    O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU degree retained typ labels).1
  have hSB (S) (b) :
      physicalUVCorrectionAllocatedDatumMass O V w κ ρ (datum S b) typ ≤
        E * (C * ∑ owner, sourceAllocationFactor owner * R owner S b) := by
    let d := datum S b
    have hd : d.external = n := d.external_eq
    have h := physicalUVCorrection_allocatedContraction_relativeMass_of_countedRows Q Kf L M sites y
      O V a₀ c ρm hρm (hMarked.trans_lt hB) G.kappa_nonneg d typ
      (fun owner h => hHist owner S b h)
    unfold physicalUVCorrectionAllocatedDatumMass
    change (ρ ^ d.external * (s/2) ^ ((d.external : ℝ)/2 - 2)) * _ ≤ _
    have hScaleFactor : ρ ^ d.external * (s/2) ^ ((d.external : ℝ)/2 - 2) = E := by rw [hd]
    rw [hScaleFactor]
    exact mul_le_mul_of_nonneg_left h.2 hE
  refine (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun b _ => hSB S b).trans_eq ?_
  simp only [← Finset.mul_sum]
  have hSwap :
      (∑ S, ∑ b, ∑ owner, sourceAllocationFactor owner * R owner S b) =
      ∑ owner, sourceAllocationFactor owner * ∑ S, ∑ b, R owner S b := by
    calc
      _ = ∑ S, ∑ owner, ∑ b, sourceAllocationFactor owner * R owner S b :=
        Finset.sum_congr rfl fun S _ => Finset.sum_comm
      _ = ∑ owner, ∑ S, ∑ b, sourceAllocationFactor owner * R owner S b := Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  rw [hSwap]
  have hC : C = ‖((r+1).factorial : ℂ)⁻¹‖ * ((s^2)^r)⁻¹ := by
    simp only [C, mul_inv_rev, norm_inv, Complex.norm_natCast, mul_comm]
  rw [hC]
  unfold physicalUVCorrectionRetainedMass
  rw [← mul_assoc, ← mul_assoc]
  rfl

/-- The absolute contraction on the complete rooted source and
retained field carrier is summable at every canonical datum. -/
theorem physicalUVCorrection_allocatedDatumRow_summable_of_outerBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L M sites y) a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (typ : Fin m → Fin 3) :
    Summable (physicalUVCorrectionAllocatedDatumRow O V (movingFirstStepBulkKernel Q Kf L M sites y)
      κ d typ) := by
  let labels (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) :=
    (Fintype.equivFin {j : Fin m // owner j = i}).symm
  let b : JetKernelOneStepColorFiber d.degree d.retained d.selection :=
    ⟨d.color,d.balanced,d.nonconstant,d.even⟩
  let d' := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d.degree d.retained d.selection b
  have h := (physicalUVCorrection_colorRows_allocation_mass_le_of_outerBudgets Q Kf L M sites y
    O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d.degree d.retained typ labels).1
  have hs := (physicalUVCorrection_allocatedContraction_relativeMass_of_countedRows Q Kf L M sites y
    O V a₀ c ρm hρm (hMarked.trans_lt hB) G.kappa_nonneg d' typ
    (fun owner j => h owner d.selection b j)).1
  have he : d' = d := by cases d; rfl
  change Summable (physicalUVCorrectionAllocatedDatumRow O V _ κ d' typ) at hs
  rw [he] at hs
  exact hs

private abbrev CorrectionDatumProfile (r : ℕ) (d : Fin (r+2) → ℕ) :=
  Σ v : {v // v ∈ jetKernelOneStepRetainedBox d},
    Σ S : JetKernelOneStepSelections (fun i => d i + 2) v.val,
      JetKernelOneStepColorFiber d v.val S

private noncomputable def correctionBranchingDatumEquiv (r : ℕ) :
    JetKernelOneStepColorDatum (r+2) ≃ Σ d, CorrectionDatumProfile r d :=
  jetKernelOneStepCanonicalEquiv (by omega)

private noncomputable def correctionBranchingRegroup : (Σ r : ℕ, JetKernelOneStepColorDatum (r+2) × ℕ) ≃
    (Σ u : (Σ r : ℕ, (Fin (r+2) → ℕ) × ℕ), CorrectionDatumProfile u.1 u.2.1) where
  toFun u :=
    let e := correctionBranchingDatumEquiv u.1 u.2.1
    ⟨⟨u.1, e.1, u.2.2⟩, e.2⟩
  invFun u := ⟨u.1.1, (correctionBranchingDatumEquiv u.1.1).symm ⟨u.1.2.1,u.2⟩, u.1.2.2⟩
  left_inv u := by
    rcases u with ⟨r,d,m⟩
    exact congrArg (fun v : JetKernelOneStepColorDatum (r+2) =>
      (⟨r, v, m⟩ : Σ k : ℕ, JetKernelOneStepColorDatum (k+2) × ℕ))
      ((correctionBranchingDatumEquiv r).symm_apply_apply d)
  right_inv u := by
    rcases u with ⟨⟨r,d,m⟩,v⟩
    exact congrArg (fun a : Σ d, CorrectionDatumProfile r d =>
      (⟨⟨r,a.1,m⟩,a.2⟩ : Σ u : (Σ r : ℕ, (Fin (r+2) → ℕ) × ℕ),
        CorrectionDatumProfile u.1 u.2.1)) ((correctionBranchingDatumEquiv r).apply_symm_apply ⟨d,v⟩)

private theorem correctionBranching_summable_of_profiles
    (f : (Σ r : ℕ, JetKernelOneStepColorDatum (r+2) × ℕ) → ℝ)
    (h₀ : ∀ u, 0 ≤ f u)
    (h : Summable (fun u : Σ r : ℕ, (Fin (r+2) → ℕ) × ℕ =>
      ∑ v : CorrectionDatumProfile u.1 u.2.1,
        f ⟨u.1, (correctionBranchingDatumEquiv u.1).symm ⟨u.2.1,v⟩, u.2.2⟩)) :
    Summable f := by
  apply (correctionBranchingRegroup.symm.summable_iff (f := f)).mp
  apply (summable_sigma_of_nonneg (fun u => h₀ (correctionBranchingRegroup.symm u))).mpr
  refine ⟨fun u => Summable.of_finite, ?_⟩
  apply h.congr
  intro u
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro v _
  rfl

private theorem correctionUnary_summable_of_profiles
    (f : JetKernelOneStepCanonicalSelfIndex × ℕ → ℝ)
    (h₀ : ∀ u, 0 ≤ f u)
    (h : Summable (fun u : ℕ × ℕ => ∑ v : SelfFiber u.1, f (⟨u.1,v⟩, u.2))) :
    Summable f := by
  apply (outgoingSelfIndexEquiv.symm.summable_iff (f := f)).mp
  apply (summable_sigma_of_nonneg (fun u => h₀ (outgoingSelfIndexEquiv.symm u))).mpr
  refine ⟨fun u => Summable.of_finite, ?_⟩
  apply h.congr
  intro u
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro v _
  rfl

/-- The allocated cutoff-correction coefficients of connected orders
at least two have a joint native-scale mass on one source radius.
This sums the actual signed contractions in absolute value, in the
same datum order as the branching part of the corrected kernel. -/
theorem physicalUVCorrection_allocatedBranching_summable_of_outerBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L M sites y) a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤) (hmax : B ≤ Bmax) :
    let s := infraredScale O.shell 0
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 →
    2 * ρ * Real.sqrt s / min 1 c.val < 1 →
    (Cint / Cgram) * (V.normAt κ ρ s).toReal ≤ 1/4 →
    ∃ R : ℝ, 0 < R ∧ R ≤ ρm ∧ ∀ typ : (m : ℕ) → Fin m → Fin 3,
      Summable (fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r+2) × ℕ =>
        physicalUVCorrectionAllocatedDatumMass O V w κ ρ u.2.1 (typ u.2.2) * R ^ u.2.2) := by
  intro s w a τ ha haτ hDegree hSmall
  obtain ⟨R,hR,hRρ,hBound⟩ := physicalUVCorrection_branchingMass_summable_of_outerBudgets
    Q Kf L M sites y O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU Bmax hBmax hmax
    ha haτ hDegree hSmall
  refine ⟨R,hR,hRρ,fun typ => ?_⟩
  let e := correctionBranchingDatumEquiv
  let mass (r : ℕ) (d : JetKernelOneStepColorDatum (r+2)) (m : ℕ) :=
    physicalUVCorrectionAllocatedDatumMass O V w κ ρ d (typ m) * R ^ m
  let f (u : Σ r : ℕ, (Fin (r+2) → ℕ) × ℕ) :=
    ∑ v : CorrectionDatumProfile u.1 u.2.1, mass u.1 ((e u.1).symm ⟨u.2.1, v⟩) u.2.2
  have hnn (r) (d) (m) : 0 ≤ mass r d m :=
    mul_nonneg (physicalUVCorrectionAllocatedDatumMass_nonneg O V w κ hρ.le d (typ m)) (pow_nonneg hR.le m)
  have hF : Summable f := (hBound typ).of_nonneg_of_le
    (fun u => Finset.sum_nonneg fun v _ => hnn u.1 _ u.2.2) (by
      rintro ⟨r,d,m⟩
      dsimp only [f]
      rw [Fintype.sum_sigma]
      simp only [mass, ← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR.le m)
      rw [← Finset.sum_coe_sort (jetKernelOneStepRetainedBox d)
        (fun v => physicalUVCorrectionRetainedMass O V w κ ρ d v (typ m))]
      apply Finset.sum_le_sum
      intro v _
      rw [Fintype.sum_sigma]
      exact physicalUVCorrection_allocatedDatumMass_sum_le_of_outerBudgets
        Q Kf L M sites y O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d v.val (typ m))
  exact correctionBranching_summable_of_profiles (fun u => mass u.1 u.2.1 u.2.2)
    (fun u => hnn u.1 u.2.1 u.2.2) hF

/-- The contracted unary part of the physical correction has the
same relative mass bound in its canonical self indices. The unique
allocation of the source slots gives the full unary kernel coefficient. -/
theorem physicalUVCorrection_allocatedUnary_summable_of_outerBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L M sites y) a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤) (hmax : B ≤ Bmax) :
    let s := infraredScale O.shell 0
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 →
    2 * ρ * Real.sqrt s / min 1 c.val < 1 →
    (Cint / Cgram) * (V.normAt κ ρ s).toReal ≤ 1/4 →
    ∃ R : ℝ, 0 < R ∧ R ≤ ρm ∧ ∀ typ : (m : ℕ) → Fin m → Fin 3,
      Summable (fun u : JetKernelOneStepCanonicalSelfIndex × ℕ =>
        physicalUVCorrectionAllocatedDatumMass O V w κ ρ u.1.datum (typ u.2) * R ^ u.2) := by
  intro s w a τ ha haτ hDegree hSmall
  obtain ⟨R,hR,hRρ,hBound⟩ := physicalUVCorrection_unaryMass_summable_of_outerBudgets
    Q Kf L M sites y O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU Bmax hBmax hmax
    ha haτ hDegree hSmall
  refine ⟨R,hR,hRρ,fun typ => ?_⟩
  let mass (d : JetKernelOneStepCanonicalSelfIndex) (m : ℕ) :=
    physicalUVCorrectionAllocatedDatumMass O V w κ ρ d.datum (typ m) * R ^ m
  let f (u : ℕ × ℕ) := ∑ v : SelfFiber u.1, mass ⟨u.1, v⟩ u.2
  have hnn (d) (m) : 0 ≤ mass d m :=
    mul_nonneg (physicalUVCorrectionAllocatedDatumMass_nonneg O V w κ hρ.le d.datum (typ m))
      (pow_nonneg hR.le m)
  have hF : Summable f := (hBound typ).of_nonneg_of_le
    (fun u => Finset.sum_nonneg fun v _ => hnn _ u.2) (by
      rintro ⟨d,m⟩
      dsimp only [f]
      rw [Fintype.sum_sigma]
      simp only [mass, ← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR.le m)
      rw [← Finset.sum_coe_sort (Finset.range (d+1))
        (fun v => physicalUVCorrectionRetainedMass O V w κ ρ
          (fun _ : Fin 1 => d) (fun _ => d-v) (typ m))]
      apply Finset.sum_le_sum
      intro v _
      rw [Fintype.sum_sigma]
      exact physicalUVCorrection_allocatedDatumMass_sum_le_of_outerBudgets
        Q Kf L M sites y O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU
        (fun _ : Fin 1 => d) (fun _ => d - v.val) (typ m))
  exact correctionUnary_summable_of_profiles (fun u => mass u.1 u.2) (fun u => hnn u.1 u.2) hF

end TiltedIsing.Impl.RG.Packet3

