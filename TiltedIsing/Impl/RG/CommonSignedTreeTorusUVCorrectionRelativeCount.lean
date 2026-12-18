-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRelativeHistory
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import TiltedIsing.Impl.RG.CoefficientRgSourceAllocationProfiles
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingEngineering
import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import TiltedIsing.Impl.RG.JetKernelOneStepSelectedHistoryCount
import Mathlib.Tactic

/-! # Counting the joint source and field rows of the physical correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

private theorem correctionRelativeChild_color_sum
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (κ s : ℝ) {f m : ℕ} (pivot : Fin f) (typ : Fin m → Fin 3) :
    let all := physicalUVCorrectionRelativeChild w V (fun _ => True) typ κ s pivot
    let row (color : Fin f → Bool) := physicalUVCorrectionRelativeChild w V
      (jetKernelOneStepWordColorMask color) typ κ s pivot
    Summable all →
    (∀ b, Summable (row b)) ∧
      (∑ b, (∑' z, row b z) / (f.factorial : ℝ)) = (∑' z, all z) / (f.factorial : ℝ) := by
  classical
  intro all row hAll
  let color (α : Fin f → JetLeg) (k : Fin f) := decide ((α k).1.val % 2 = 0)
  have hrow (b) (z) : row b z =
      if color (fun k => (z.1.val k).1) = b then all z else 0 := by
    have hmask := jetKernelOneStepWordColorMask_iff b (fun k => (z.1.val k).1)
    dsimp only [row, all, physicalUVCorrectionRelativeChild, sourceRGMixedInitialChild]
    by_cases hb : color (fun k => (z.1.val k).1) = b
    · simp only [ite_eq_left (hmask.mpr hb), ite_eq_left hb, ite_true]
    · simp only [ite_eq_right (fun hm => hb (hmask.mp hm)), ite_eq_right hb, mul_zero, norm_zero, zero_mul]
  have hnn (z) : 0 ≤ all z := by
    dsimp only [all, physicalUVCorrectionRelativeChild]
    positivity
  have hs (b) : Summable (row b) := hAll.of_nonneg_of_le
    (fun z => by rw [hrow]; split_ifs; exacts [hnn z, le_rfl])
    (fun z => by rw [hrow]; split_ifs; exacts [le_rfl, hnn z])
  refine ⟨hs, ?_⟩
  rw [← Finset.sum_div, ← Summable.tsum_finsetSum (fun b _ => hs b)]
  congr 1
  apply tsum_congr
  intro z
  simp [hrow]

private theorem correctionRelativeChild_colorFiber_sum_le
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (κ s : ℝ) {r : ℕ} (degree retained : Fin r → ℕ)
    (S : JetKernelOneStepSelections (fun i => degree i + 2) retained)
    (marks : Fin r → ℕ) (typ : ∀ i, Fin (marks i) → Fin 3) :
    let all (i : Fin r) := physicalUVCorrectionRelativeChild w V (fun _ => True) (typ i) κ s (0 : Fin (degree i + 2))
    let row (i : Fin r) (color : Fin (degree i + 2) → Bool) :=
      physicalUVCorrectionRelativeChild w V (jetKernelOneStepWordColorMask color) (typ i) κ s
        (0 : Fin (degree i + 2))
    (∀ i, Summable (all i)) →
    (∀ i c, Summable (row i c)) ∧
      (∑ b : JetKernelOneStepColorFiber degree retained S,
        ∏ i, (∑' z, row i (b.val i) z) / ((degree i + 2).factorial : ℝ)) ≤
        ∏ i, (∑' z, all i z) / ((degree i + 2).factorial : ℝ) := by
  classical
  intro all row hAll
  have hpart (i : Fin r) :=
    correctionRelativeChild_color_sum V w κ s
      (0 : Fin (degree i + 2)) (typ i) (hAll i)
  refine ⟨fun i c => (hpart i).1 c, ?_⟩
  let full (b : (i : Fin r) → Fin (degree i + 2) → Bool) :=
    ∏ i, (∑' z, row i (b i) z) / ((degree i + 2).factorial : ℝ)
  calc
    _ ≤ ∑ b, full b := by
      let emb : JetKernelOneStepColorFiber degree retained S ↪ _ :=
        ⟨Subtype.val, Subtype.val_injective⟩
      change (∑ b : JetKernelOneStepColorFiber degree retained S, full (emb b)) ≤ _
      rw [← Finset.sum_map]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro b _ _
      exact Finset.prod_nonneg fun i _ => div_nonneg
        (tsum_nonneg fun z => by simp only [row, physicalUVCorrectionRelativeChild]; positivity)
        (by positivity)
    _ = _ := by
      rw [show (∑ b, full b) =
        ∏ i, ∑ c, (∑' z, row i c z) / ((degree i + 2).factorial : ℝ) from
        (Fintype.prod_sum (fun i (c : Fin (degree i + 2) → Bool) =>
          (∑' z, row i c z) / ((degree i + 2).factorial : ℝ))).symm]
      apply Finset.prod_congr rfl
      intro i _
      exact (hpart i).2

/-- One colour datum of the physical correction, rooted at a retained
occurrence. The coordinates include the original labelled source offsets. -/
@[expose] noncomputable def physicalUVCorrectionColorRow
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (κ : ℝ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (pin : Fin d.external) (owner : Fin m → Fin (r + 1)) (typ : Fin m → Fin 3)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i})
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (v : {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
      (z (sourceRetainedBlock d.pairs d.external pin)).2 = 0} × (Fin m → ℤ × ℤ)) : ℝ :=
  let s := infraredScale O.shell 0
  let G := jetKernelOneStepCovariance (sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value
    (fun k => v.1.val (Fin.castAdd d.external k))
  let ext := fun k => v.1.val (sourceRetainedBlock d.pairs d.external k)
  let X := Set.range (fun k => rgIntegerDisplacement (ext k).2) ∪
    Set.range (fun k => rgIntegerDisplacement (v.2 k))
  let K (i : Fin (r + 1)) (α : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) :=
    sourceRGMixedInitialChild w V (d.mask i) α x
      (fun k => (selectedPatchFourierCoord (v.2 (labels i k).val), typ (labels i k).val))
  (s ^ 2) ^ r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
    (‖jetKernelOneStepDatumNormalization d.family * ((s : ℂ) ^ jetWordOrder (fun k => (ext k).1) *
      (jetKernelOneStepInputProduct d.family K v.1.val *
        renormalizedVertexBBFChannel d.family G h.1.val h.2.val))‖ / (d.external.factorial : ℝ))

private theorem correctionRelativeChild_tsum_cast
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (κ s : ℝ) {f f' m : ℕ} (he : f = f') (pivot : Fin f)
    (mask : (Fin f → JetLeg) → Prop) (typ : Fin m → Fin 3) :
    (∑' z, physicalUVCorrectionRelativeChild w V mask typ κ s pivot z) =
      ∑' z, physicalUVCorrectionRelativeChild w V (fun α => mask (fun k => α (Fin.cast he k)))
        typ κ s (Fin.cast he pivot) z := by
  subst f'
  simp

/-- At fixed incoming degrees and labelled source allocation the
actual correction rows sum over all retained selections, colour masks,
compatible histories, and relative source and field coordinates.
The colour sum uses a partition of the incoming rows, so it spends
no further degree radius. This includes a contracted unary datum. -/
theorem physicalUVCorrection_colorRows_selection_mass_le_of_outerBudgets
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
    {r m : ℕ} (degree retained : Fin (r + 1) → ℕ)
    (owner : Fin m → Fin (r + 1)) (typ : Fin m → Fin 3)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i}) :
    let s := infraredScale O.shell 0
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let numPairs := ((∑ i, (degree i + 2)) - (∑ i, retained i)) / 2
    let mass (i : Fin (r + 1)) :=
      (∑' z, physicalUVCorrectionRelativeChild w V (fun _ => True)
        (fun k => typ (labels i k).val) κ s (0 : Fin (degree i + 2)) z) /
          ((degree i + 2).factorial : ℝ)
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    let row (S : I) (b : JetKernelOneStepColorFiber degree retained S)
        (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :=
      physicalUVCorrectionColorRow O V w κ (datum S b)
        ⟨0, lt_of_lt_of_le Nat.zero_lt_two (datum S b).nonconstant⟩ owner typ count labels h
    (∀ S b h, Summable (row S b h)) ∧
      (∑ S, ∑ b, ∑ h, ∑' v, row S b h v) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i)) : ℝ) *
        ((Cgram * s) ^ (numPairs - r) * (Cint * s) ^ r) *
        (∏ i, ((degree i + 2).choose (retained i) : ℝ)) * ∏ i, mass i := by
  intro s w numPairs mass I datum row
  let treeCount : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i))
  let fac : ℝ := treeCount * ((Cgram * s) ^ (numPairs - r) * (Cint * s) ^ r)
  let srcType (i : Fin (r + 1)) (k : Fin (count i)) := typ (labels i k).val
  have hs : 0 < s := G.scale_pos
  have hGram : 0 < Cgram := G.gram_pos
  have hInt : 0 < Cint := G.line_pos
  have hfac : 0 ≤ fac := by dsimp only [fac, treeCount]; positivity
  have hAll (i : Fin (r + 1)) : Summable (physicalUVCorrectionRelativeChild w V
      (fun _ => True) (srcType i) κ s (0 : Fin (degree i + 2))) := by
    have h := physicalUVCorrection_child_mass_le_of_outerBudgets (srcType i) O V w a₀ c ρm hρm
      B hB hMarked G.kappa_nonneg hρ hScale hU hs₁ (degree i + 2) (degree i) rfl (fun _ => True)
    exact h.1
  have hDatum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :
      (∀ h, Summable (row S b h)) ∧
        (∑ h, ∑' v, row S b h v) ≤ fac *
          ∏ i, (∑' z, physicalUVCorrectionRelativeChild w V (jetKernelOneStepWordColorMask (b.val i))
            (srcType i) κ s (0 : Fin (degree i + 2)) z) / ((degree i + 2).factorial : ℝ) := by
    let d := datum S b
    let pin : Fin d.external := ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
    obtain ⟨root, pivot, hpivot⟩ := d.retained_pivot_exists pin
    have hp : (d.family.words root).get (pivot root) = sourceRetainedBlock d.pairs d.external pin := hpivot
    let Hist := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    let N (i : Fin (r+1)) := (∑' z, physicalUVCorrectionRelativeChild w V
      (jetKernelOneStepWordColorMask (b.val i)) (srcType i) κ s (0 : Fin (degree i + 2)) z) /
        ((degree i + 2).factorial : ℝ)
    have hq : d.pairs = numPairs := by
      have hh := d.total_degree
      rw [d.external_eq] at hh
      have hd : d.degree = degree := rfl
      have he : d.retained = retained := rfl
      rw [hd, he] at hh
      change d.pairs = ((∑ i, (degree i + 2)) - (∑ i, retained i)) / 2
      rw [hh, Nat.add_sub_cancel]
      omega
    let K := (Cgram * s) ^ (numPairs - r) * (Cint * s) ^ r * ∏ i, N i
    have hN (i : Fin (r+1)) : 0 ≤ N i := by
      unfold N
      exact div_nonneg (tsum_nonneg fun _ => by unfold physicalUVCorrectionRelativeChild; positivity)
        (Nat.cast_nonneg _)
    have hK : 0 ≤ K :=
      mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hGram.le hs.le) _)
        (pow_nonneg (mul_nonneg hInt.le hs.le) _)) (Finset.prod_nonneg fun i _ => hN i)
    have hrow (h : Hist) : Summable (row S b h) ∧ (∑' v, row S b h v) ≤ K := by
      let E : {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt //
          (z ((d.family.words root).get (pivot root))).2 = 0} × (Fin m → Pt) ≃
          {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt //
            (z (sourceRetainedBlock d.pairs d.external pin)).2 = 0} × (Fin m → Pt) :=
        Equiv.prodCongr (Equiv.subtypeEquivRight fun z => by rw [hp]) (Equiv.refl _)
      have hm (i : Fin (r+1)) :
          (∑' z, physicalUVCorrectionRelativeChild w V (d.mask i) (srcType i) κ s
            (⟨0, by rw [d.length i]; omega⟩ : Fin (d.family.words i).length) z) /
              ((d.family.words i).length.factorial : ℝ) = N i := by
        have h := correctionRelativeChild_tsum_cast V w κ s (d.length i)
          (⟨0, by rw [d.length i]; omega⟩ : Fin (d.family.words i).length) (d.mask i) (srcType i)
        have hm₀ : (fun α => d.mask i (fun k => α (Fin.cast (d.length i) k))) =
            jetKernelOneStepWordColorMask (d.color i) :=
          funext fun α => propext (d.mask_original i α)
        rw [hm₀] at h
        unfold N
        rw [h]
        congr 1
        exact congrArg (fun n : ℕ => (n.factorial : ℝ)) (d.length i)
      have hMass := physicalUVCorrection_relativeHistory_mass_le_of_outerBudgets
        Q Kf L M sites y O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU
        d.family d.mask h root d.degree d.length owner typ count labels pivot
      let childMass (i : Fin (r+1)) :=
        (∑' z, physicalUVCorrectionRelativeChild w V (d.mask i) (srcType i) κ s
          (⟨0, by rw [d.length i]; omega⟩ : Fin (d.family.words i).length) z) /
            ((d.family.words i).length.factorial : ℝ)
      change Summable (row S b h ∘ E) ∧ (∑' v, (row S b h ∘ E) v) ≤
        (Cgram * s) ^ (d.pairs - h.1.val.toList.length) *
          (∏ _ : {i : Fin (r+1) // i ≠ root}, Cint * s) * ∏ i, childMass i at hMass
      have hsum : (∑' v, (row S b h ∘ E) v) = ∑' v, row S b h v := E.tsum_eq _
      rw [E.summable_iff, hsum] at hMass
      have ht : h.1.val.toList.length = r := by
        have hc := wickSpanningTrees_card h.1.property
        rw [Fintype.card_fin] at hc
        rw [Finset.length_toList]
        omega
      have hChild : childMass = N := funext hm
      simpa only [hChild, ht, hq, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel, K] using hMass
    refine ⟨fun h => (hrow h).1, ?_⟩
    apply (Finset.sum_le_sum fun h _ => (hrow h).2).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have he : (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
        Sum.elim d.family.blackVertex d.family.whiteVertex j = v}) =
        (fun i => degree i + 2 - retained i) := funext d.capacity
    have hcount := jetKernelOneStep_wick_histories_card_le d.family.blackVertex d.family.whiteVertex
    have hTree := congrArg (fun c : Fin (r+1) → ℕ => Nat.card (JetKernelOneStepAssignedWickTrees c)) he
    have hCount : Fintype.card Hist ≤ Nat.card (JetKernelOneStepAssignedWickTrees
        (fun i => degree i + 2 - retained i)) :=
      (Nat.card_eq_fintype_card (α := Hist)).symm.trans_le (hcount.trans_eq hTree)
    have hCountReal : (Fintype.card Hist : ℝ) ≤ treeCount := by
      dsimp only [treeCount]
      exact_mod_cast hCount
    exact (mul_le_mul_of_nonneg_right hCountReal hK).trans_eq (by
      change treeCount * K = fac * ∏ i, N i
      simp only [fac, K, mul_assoc])
  refine ⟨fun S b h => (hDatum S b).1 h, ?_⟩
  have hSelection (S : I) : (∑ b, ∑ h, ∑' v, row S b h v) ≤ fac * ∏ i, mass i := by
    refine (Finset.sum_le_sum fun b _ => (hDatum S b).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (correctionRelativeChild_colorFiber_sum_le V w κ s degree retained S count srcType hAll).2 hfac
  apply (Finset.sum_le_sum fun S _ => hSelection S).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I, jetKernelOneStepSelections_card, Nat.cast_prod]
  dsimp only [fac, treeCount]
  ring

/-- The all-allocation sum of the cutoff-correction rows uses the
convolution of the actual ordinary degree masses and the 
marked budgets. The two copies of a repeated source have independent
allocation labels until the Taylor factorial is applied. -/
theorem physicalUVCorrection_colorRows_allocation_mass_le_of_outerBudgets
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
    {r m : ℕ} (degree retained : Fin (r + 1) → ℕ) (typ : Fin m → Fin 3) :
    let s := infraredScale O.shell 0
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let numPairs := ((∑ i, (degree i + 2)) - (∑ i, retained i)) / 2
    let A (i : Fin (r+1)) (l : ℕ) :=
      if l = 0 then (V.degreeNorm κ s (degree i)).toReal
      else sourceRGInitialMarkedChildBudget c ρm B (degree i + 2) l / ((degree i + 2).factorial : ℝ)
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    let count (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) := Fintype.card {j : Fin m // owner j = i}
    ∀ (labels : ∀ owner i, Fin (count owner i) ≃ {j : Fin m // owner j = i}),
    let row (owner : Fin m → Fin (r+1)) (S : I) (b : JetKernelOneStepColorFiber degree retained S)
        (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :=
      physicalUVCorrectionColorRow O V w κ (datum S b)
        ⟨0, lt_of_lt_of_le Nat.zero_lt_two (datum S b).nonconstant⟩ owner typ (count owner) (labels owner) h
    (∀ owner S b h, Summable (row owner S b h)) ∧
    (∑ owner, ((∏ i, ((count owner i).factorial : ℝ)) / (m.factorial : ℝ)) *
      ∑ S, ∑ b, ∑ h, ∑' v, row owner S b h v) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i)) : ℝ) *
      ((Cgram * s) ^ (numPairs - r) * (Cint * s) ^ r) *
      (∏ i, ((degree i + 2).choose (retained i) : ℝ)) *
      ∑ c' ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, A i (c' i) := by
  intro s w numPairs A I datum count labels row
  let C := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i)) : ℝ) *
    ((Cgram * s) ^ (numPairs - r) * (Cint * s) ^ r) *
    (∏ i, ((degree i + 2).choose (retained i) : ℝ))
  have hs : 0 < s := G.scale_pos
  have hGram : 0 < Cgram := G.gram_pos
  have hInt : 0 < Cint := G.line_pos
  have hC : 0 ≤ C := by unfold C; positivity
  let alloc (owner : Fin m → Fin (r + 1)) :=
    (∏ i, ((count owner i).factorial : ℝ)) / (m.factorial : ℝ)
  let full (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
    (∑' z, physicalUVCorrectionRelativeChild w V (fun _ => True)
      (fun k => typ (labels owner i k).val) κ s (0 : Fin (degree i + 2)) z) /
        ((degree i + 2).factorial : ℝ)
  have hFull (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) :
      full owner i ≤ A i (count owner i) := by
    have h := physicalUVCorrection_child_mass_le_of_outerBudgets (fun k => typ (labels owner i k).val)
      O V w a₀ c ρm hρm B hB hMarked G.kappa_nonneg hρ hScale hU hs₁
      (degree i + 2) (degree i) rfl (fun _ => True)
    have hmask : V.maskedDegreeNorm κ s (degree i) (fun _ => True) = V.degreeNorm κ s (degree i) := by
      simp only [JetKernel.maskedDegreeNorm, JetKernel.degreeNorm, ite_true]
    apply (div_le_iff₀ (by positivity : 0 < ((degree i + 2).factorial : ℝ))).mpr
    rw [mul_comm]
    have hmass := h.2
    change (∑' z, physicalUVCorrectionRelativeChild w V (fun _ => True)
      (fun k => typ (labels owner i k).val) κ s (0 : Fin (degree i + 2)) z) ≤
        (if count owner i = 0 then ((degree i + 2).factorial : ℝ) *
          (V.maskedDegreeNorm κ s (degree i) (fun _ => True)).toReal else _) at hmass
    refine hmass.trans_eq ?_
    dsimp only [A]
    rw [hmask]
    split_ifs
    · rfl
    · rw [mul_div_cancel₀ _ (by positivity : ((degree i+2).factorial : ℝ) ≠ 0)]
  have hCount (owner : Fin m → Fin (r+1)) :
      (∀ S b h, Summable (row owner S b h)) ∧
        (∑ S, ∑ b, ∑ h, ∑' v, row owner S b h v) ≤ C * ∏ i, full owner i :=
    physicalUVCorrection_colorRows_selection_mass_le_of_outerBudgets
      Q Kf L M sites y O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU
      degree retained owner typ (count owner) (labels owner)
  refine ⟨fun owner => (hCount owner).1, ?_⟩
  calc
    _ ≤ ∑ owner, alloc owner * (C * ∏ i, A i (count owner i)) := by
      apply Finset.sum_le_sum
      intro owner _
      have ha : 0 ≤ alloc owner := by unfold alloc; positivity
      apply mul_le_mul_of_nonneg_left _ ha
      apply (hCount owner).2.trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.prod_le_prod₀ _ (fun i _ => hFull owner i)
      intro i _
      unfold full
      exact div_nonneg (tsum_nonneg fun _ => by unfold physicalUVCorrectionRelativeChild; positivity)
        (Nat.cast_nonneg _)
    _ = C * ∑ owner, alloc owner * ∏ i, A i (count owner i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro owner _
      ring
    _ = _ := congrArg (C * ·) (sourceAllocation_factorialWeight_sum_eq_profiles m A)

/-- The full labelled allocation and colour sum of the actual correction
in the output engineering units. The spatial weights and derivative
powers are at the incoming scale, so they also control the output at
half that scale. The field normalization of this correction is one. -/
theorem physicalUVCorrection_colorRows_halfScale_mass_le_of_outerBudgets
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
    {r m q k : ℕ} (degree retained : Fin (r + 1) → ℕ) (typ : Fin m → Fin 3)
    (hTotal : (∑ i, (degree i + 2)) = 2 * q + 2 * k)
    (hRetained : (∑ i, retained i) = 2 * k)
    (hLe : ∀ i, retained i ≤ degree i + 2) (hTree : r ≤ q) :
    let s := infraredScale O.shell 0
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let A (i : Fin (r+1)) (l : ℕ) :=
      if l = 0 then (V.degreeNorm κ s (degree i)).toReal
      else sourceRGInitialMarkedChildBudget c ρm B (degree i + 2) l / ((degree i + 2).factorial : ℝ)
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    let count (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) := Fintype.card {j : Fin m // owner j = i}
    ∀ (labels : ∀ owner i, Fin (count owner i) ≃ {j : Fin m // owner j = i}),
    let row (owner : Fin m → Fin (r+1)) (S : I) (b : JetKernelOneStepColorFiber degree retained S)
        (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :=
      physicalUVCorrectionColorRow O V w κ (datum S b)
        ⟨0, lt_of_lt_of_le Nat.zero_lt_two (datum S b).nonconstant⟩ owner typ (count owner) (labels owner) h
    let ζ : ℂ := 1
    let E := ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ * ((s ^ 2) ^ r)⁻¹
    let W (i : Fin (r + 1)) := (s ^ 2)⁻¹ * ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2)
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    E * (∑ owner, ((∏ i, ((count owner i).factorial : ℝ)) / (m.factorial : ℝ)) *
      ∑ S, ∑ b, ∑ h, ∑' v, row owner S b h v) ≤
      (4 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i)) : ℝ) *
      (∏ i, ((degree i + 2).choose (retained i) : ℝ) * a ^ (retained i) *
        τ ^ (degree i + 2 - retained i)) *
      ∑ c ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, W i * A i (c i) := by
  intro s w A I datum count labels row ζ E W a τ
  have h := physicalUVCorrection_colorRows_allocation_mass_le_of_outerBudgets
    Q Kf L M sites y O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU degree retained typ labels
  have hζ : ζ ≠ 0 := one_ne_zero
  have hq : (Finset.univ.sum (fun i => degree i + 2) - Finset.univ.sum retained) / 2 = q := by
    rw [hTotal, hRetained, Nat.add_sub_cancel]
    omega
  have hmass := h.2
  rw [hq] at hmass
  have hE : 0 ≤ E := by
    have := G.scale_pos
    dsimp only [E]
    positivity
  refine (mul_le_mul_of_nonneg_left hmass hE).trans_eq ?_
  let T : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i))
  let U := ∏ i, ((degree i + 2).choose (retained i) : ℝ)
  let P := ∑ c ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, A i (c i)
  have hEng := sourceRGOutgoing_halfScale_factor (Cint := Cint) (fun i => degree i + 2) retained
    hTotal hRetained hLe hTree hρ G.scale_pos G.gram_pos hζ
  change E * ((Cgram * s) ^ (q - r) * (Cint * s) ^ r) =
    (4 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      (∏ i, a ^ (retained i) * τ ^ (degree i + 2 - retained i)) * ∏ i, W i at hEng
  have hP : (∑ c ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, W i * A i (c i)) =
      (∏ i, W i) * P := by
    simp only [P, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [hP]
  simp only [Finset.prod_mul_distrib]
  change E * (T * ((Cgram * s) ^ (q - r) * (Cint * s) ^ r) * U * P) = _
  calc
    _ = (E * ((Cgram * s) ^ (q - r) * (Cint * s) ^ r)) * T * U * P := by ring
    _ = _ := by rw [hEng]; simp only [Finset.prod_mul_distrib]; ring

end TiltedIsing.Impl.RG.Packet3

