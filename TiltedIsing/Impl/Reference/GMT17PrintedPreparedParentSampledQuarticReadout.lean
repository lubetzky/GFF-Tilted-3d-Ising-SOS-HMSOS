-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCarryCollapse
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFastEntry
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledField
import all TiltedIsing.Impl.Reference.GMT17NativeChartQuarticReinsertion
import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryQuarticSeries
import TiltedIsing.Impl.Reference.GMT17NativeBareReadout
public import TiltedIsing.Impl.RG.JetKernelForm
import TiltedIsing.Impl.RG.JetKernelSymbolJets
import Mathlib.Tactic

/-! # The inherited quartic coefficient on the common cell lattice -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The zero-frequency sum of the actual sampled occurrence keeps its
Majorana coefficient. The possible half-cell displacement drops out
by the native sampler's exactness on the constant plane wave. -/
theorem preparedParentSampledFastField_hasSum_zeroMode
    (D : InfraredShellData) (j : ℕ) (α : Fin 4) (F : PlaneField) :
    HasSum (preparedParentSampledFastField D j α F)
      (F.sum fun v c => c * chartMajoranaInverseEntry v.2 α) := by
  classical
  let d := chartCellSamplingRadius D j
  have hd : 0 < d := chartCellSamplingRadius_pos D j
  have hπ : 2 * d < Real.pi := by
    dsimp only [d]
    linarith [chartCellSamplingRadius_lt D j]
  apply hasSum_sum (s := F.support)
  intro v _
  simpa only [mul_one, d] using
    (preparedParentCellSample_hasSum hd hπ (preparedParentChargeCellSite α v.1)).mul_left
      (F v * chartMajoranaInverseEntry v.2 α)

/-- Taking the ordered zero-momentum determinant after sampling all
four positions multiplies the native retained word by the inverse
Majorana determinant. The sum is evaluated within each original
occurrence before taking the exterior determinant. -/
theorem preparedParentSampledQuartic_det_zeroMode
    (D : InfraredShellData) (j : ℕ) (F : Fin 4 → PlaneField) :
    (Matrix.of fun i α : Fin 4 =>
      ∑' u : Fin 2 → ℤ, preparedParentSampledFastField D j α (F i) u).det =
      wordSymbol F id 0 / 4 := by
  classical
  let A := Matrix.of fun i γ : Fin 4 => fieldSymbol γ 0 (F i)
  let B := Matrix.of fun γ α : Fin 4 => chartMajoranaInverseEntry γ α
  have he : (Matrix.of fun i α : Fin 4 =>
      ∑' u : Fin 2 → ℤ, preparedParentSampledFastField D j α (F i) u) = A * B := by
    ext i α
    rw [Matrix.of_apply, (preparedParentSampledFastField_hasSum_zeroMode D j α (F i)).tsum_eq,
      Matrix.mul_apply]
    have hchar (x : Position) : positionCharacter 0 x = 1 := by simp [positionCharacter]
    simp only [A, B, Matrix.of_apply, fieldSymbol, Finsupp.linearCombination_apply,
      Finsupp.sum, smul_eq_mul, neg_zero, hchar, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_eq_single v.2]
    · simp
    · intro γ _ hγ
      simp [Ne.symm hγ]
    · simp
  rw [he, Matrix.det_mul, show B.det = 1 / 4 from chartMajoranaInverseEntry_det]
  change wordSymbol F id 0 * (1 / 4) = _
  ring

private theorem orderedQuartic_pointSymbol (v : Fin 4 → Leg) :
    wordSymbol (fun i => planeFieldAt (v i)) id 0 = preparedParentCollapsedQuarticSign v := by
  let L := wordSymbolMap (id : Fin 4 → Fin 4) (0 : Fin 4 → Momentum)
  have he : L (fun i => planeFieldAt (v i)) =
      L (fun i => planeFieldAt ((v 0).1, (v i).2)) := by
    change wordSymbol _ id 0 = wordSymbol _ id 0
    unfold wordSymbol
    congr 1
    ext i γ
    simp [fieldSymbol, planeFieldAt, positionCharacter]
  change L (fun i => planeFieldAt (v i)) = _
  rw [he, preparedParentCollapsedQuartic_response]
  have h : L (fun i => planeFieldAt ((v 0).1, i)) = 1 := by
    change (Matrix.of fun i γ : Fin 4 => fieldSymbol γ 0 (planeFieldAt ((v 0).1, i))).det = 1
    have hmat : (Matrix.of fun i γ : Fin 4 => fieldSymbol γ 0 (planeFieldAt ((v 0).1, i))) = 1 := by
      ext i γ
      simp [fieldSymbol, planeFieldAt, positionCharacter, Matrix.one_apply]
    rw [hmat, Matrix.det_one]
  rw [h, mul_one]

/-- At each fixed inherited placement, the signed sum of the actual
normalized collapse coefficients equals four times the sampled ordered
raw coefficient of the same monomial. This is the conversion for one
physical start. The negative sign of its subtraction stays at the
parent occurrence. -/
theorem preparedParentCollapsedQuarticWeight_sum_eq_sampled
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (M : PlaneGroupedMonomial 1) :
    (∑ v ∈ Fintype.piFinset (fun i => (M.field i).support),
      preparedParentCollapsedQuarticWeight z M v) =
      4 * (rescaleEven z 1 * M.weight *
        (Matrix.of fun i α : Fin 4 =>
          ∑' u : Fin 2 → ℤ, preparedParentSampledFastField D j α (M.field i) u).det) := by
  classical
  rw [preparedParentSampledQuartic_det_zeroMode]
  have hs := word_eq_sum_points (wordSymbolMap id (0 : Fin 4 → Momentum)).toMultilinearMap M.field
  change wordSymbol M.field id 0 = _ at hs
  have he (x : ℂ) : 4 * (rescaleEven z 1 * M.weight * (x / 4)) =
      rescaleEven z 1 * M.weight * x := by ring
  rw [he, hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change preparedParentCollapsedQuarticWeight z M v =
    rescaleEven z 1 * M.weight * ((∏ i, M.field i (v i)) *
      wordSymbol (fun i => planeFieldAt (v i)) id 0)
  rw [orderedQuartic_pointSymbol, preparedParentCollapsedQuarticWeight,
    preparedParentResolvedQuarticWeight]
  ring

private theorem fieldSymbol_zero_translate (γ : Fin 4) (t : Position) (F : PlaneField) :
    fieldSymbol γ 0 (printedFieldTranslate t F) = fermiPhase γ t * fieldSymbol γ 0 F := by
  have hat (v : Leg) (x : Position) :
      fieldSymbol γ 0 (planeFieldAt (x, v.2)) = if v.2 = γ then 1 else 0 := by
    simp [fieldSymbol, planeFieldAt, positionCharacter]
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG, mul_add]
  | single v u =>
    rw [← Finsupp.smul_single_one]
    change fieldSymbol γ 0 (printedFieldTranslate t (u • planeFieldAt v)) = _
    simp only [map_smul, smul_eq_mul, printedFieldTranslate_at]
    change u * (fermiPhase v.2 t * fieldSymbol γ 0 (planeFieldAt (v.1 + t, v.2))) =
      fermiPhase γ t * (u * fieldSymbol γ 0 (planeFieldAt (v.1, v.2)))
    rw [hat v (v.1 + t), hat v v.1]
    by_cases h : v.2 = γ <;> simp [h, mul_comm]

private theorem orderedQuartic_symbol_zero_translate (F : Fin 4 → PlaneField) (t : Position) :
    wordSymbol (fun i => printedFieldTranslate t (F i)) id 0 = wordSymbol F id 0 := by
  let A := Matrix.of fun i γ : Fin 4 => fieldSymbol γ 0 (F i)
  let B := Matrix.diagonal (fun γ : Fin 4 => fermiPhase γ t)
  have h : (Matrix.of fun i γ : Fin 4 => fieldSymbol γ 0 (printedFieldTranslate t (F i))) =
      A * B := by
    ext i γ
    rw [Matrix.mul_diagonal]
    simpa only [Matrix.of_apply, A, B, mul_comm] using fieldSymbol_zero_translate γ t (F i)
  change (Matrix.of fun i γ : Fin 4 => fieldSymbol γ 0 (printedFieldTranslate t (F i))).det =
    A.det
  rw [h, Matrix.det_mul, show B.det = 1 by dsimp only [B]; rw [Matrix.det_diagonal, fermiPhase_product], mul_one]

/-- Both physical starts of the same inherited monomial have the same
sampled zero-frequency determinant, including the restored Fermi phases.
Their sum is the per-cell quartic in the receiving field units. -/
theorem preparedParentCollapsedQuarticWeight_eq_sampled_twoStarts
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (M : PlaneGroupedMonomial 1) :
    let Q (t : Position) := rescaleEven z 1 * M.weight *
      (Matrix.of fun i α : Fin 4 => ∑' u : Fin 2 → ℤ,
        preparedParentSampledFastField D j α (printedFieldTranslate t (M.field i)) u).det
    (∑ v ∈ Fintype.piFinset (fun i => (M.field i).support),
      preparedParentCollapsedQuarticWeight z M v) = 2 * (Q 0 + Q e₁) := by
  intro Q
  have he (t : Position) : Q t = rescaleEven z 1 * M.weight * (wordSymbol M.field id 0 / 4) := by
    dsimp only [Q]
    rw [preparedParentSampledQuartic_det_zeroMode, orderedQuartic_symbol_zero_translate]
  rw [preparedParentCollapsedQuarticWeight_sum_eq_sampled D j z M,
    preparedParentSampledQuartic_det_zeroMode]
  simp only [he]
  ring

/-- Sum independent sampled positions in the outgoing charge order.
For each exterior permutation the field at the selected original
occurrence is sampled at the position of its outgoing charge. -/
theorem preparedParentSampledQuartic_hasSum_zeroMode
    (D : InfraredShellData) (j : ℕ) (F : Fin 4 → PlaneField) :
    HasSum (fun u : Fin 4 → Fin 2 → ℤ =>
      (Matrix.of fun i α : Fin 4 => preparedParentSampledFastField D j α (F i) (u α)).det)
      (wordSymbol F id 0 / 4) := by
  classical
  let f (i α : Fin 4) := preparedParentSampledFastField D j α (F i)
  let v (i α : Fin 4) := (F i).sum fun x c => c * chartMajoranaInverseEntry x.2 α
  have h (i α : Fin 4) : HasSum (f i α) (v i α) :=
    preparedParentSampledFastField_hasSum_zeroMode D j α (F i)
  have ht := hasSum_sum (s := Finset.univ) fun (σ : Equiv.Perm (Fin 4)) _ =>
    (hasSum_sampledFactors (fun α => f (σ α) α) (fun α => v (σ α) α)
      (fun α => h (σ α) α)).mul_left (Equiv.Perm.sign σ : ℂ)
  have hv : (Matrix.of v).det = wordSymbol F id 0 / 4 := by
    rw [← preparedParentSampledQuartic_det_zeroMode D j F]
    congr 1
    ext i α
    exact (h i α).tsum_eq.symm
  rw [← hv, Matrix.det_apply']
  simp only [Matrix.of_apply]
  exact ht.congr_fun fun u => by rw [Matrix.det_apply']; rfl

/-- The sampled retained-position sum at both physical starts reads
half of the native normalized collapse weight. This is for the
inherited monomial itself, before its negative insertion at the parent. -/
theorem preparedParentCollapsedQuarticWeight_hasSum_sampled_twoStarts
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (M : PlaneGroupedMonomial 1) :
    HasSum (fun u : Fin 4 → Fin 2 → ℤ =>
      ∑ t : Bool, rescaleEven z 1 * M.weight *
        (Matrix.of fun i α : Fin 4 => preparedParentSampledFastField D j α
          (printedFieldTranslate (if t then e₁ else 0) (M.field i)) (u α)).det)
      ((∑ v ∈ Fintype.piFinset (fun i => (M.field i).support),
        preparedParentCollapsedQuarticWeight z M v) / 2) := by
  classical
  have h := hasSum_sum (s := Finset.univ) fun (t : Bool) _ =>
    (preparedParentSampledQuartic_hasSum_zeroMode D j
      (fun i => printedFieldTranslate (if t then e₁ else 0) (M.field i))).mul_left
        (rescaleEven z 1 * M.weight)
  simp only [orderedQuartic_symbol_zero_translate] at h
  have he := preparedParentCollapsedQuarticWeight_eq_sampled_twoStarts D j z M
  dsimp only at he
  simp only [preparedParentSampledQuartic_det_zeroMode, orderedQuartic_symbol_zero_translate] at he
  rw [he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_nsmul] at h
  convert h using 1 <;> ring

/-- The ordered raw quartic row of a finite printed monomial, with
the positions relative to the first outgoing charge and with both
physical starts restored. -/
@[expose] noncomputable def preparedParentSampledQuarticRow
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (M : PlaneGroupedMonomial 1)
    (y : RGAnchoredPositionTuple 3) : ℂ :=
  ∑' x : Position, ∑ t : Bool, rescaleEven z 1 * M.weight *
    (Matrix.of fun i α : Fin 4 => preparedParentSampledFastField D j α
      (printedFieldTranslate (if t then e₁ else 0) (M.field i))
      ((finTwoArrowEquiv ℤ).symm (y.val α + x))).det

/-- Group the absolute retained-position sum by the positions relative
to the first outgoing charge. The free anchor is summed within each
ordered quartic row. -/
theorem preparedParentCollapsedQuarticWeight_hasSum_sampled_anchored
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (M : PlaneGroupedMonomial 1) :
    HasSum (preparedParentSampledQuarticRow D j z M)
      ((∑ v ∈ Fintype.piFinset (fun i => (M.field i).support),
        preparedParentCollapsedQuarticWeight z M v) / 2) := by
  classical
  let E := (Equiv.piCongrRight fun _ : Fin 4 => finTwoArrowEquiv ℤ).trans
    ((jetPositionAnchorEquiv 3).trans (Equiv.prodComm _ _))
  have h := (E.symm.hasSum_iff).2
    (preparedParentCollapsedQuarticWeight_hasSum_sampled_twoStarts D j z M)
  apply h.prod_fiberwise
  intro y
  exact (h.summable.comp_injective (Prod.mk_right_injective y)).hasSum

open Classical in
/-- Restore the common lattice translation and exterior signs of the
ordered zero-jet quartic row. The compensating factorial is the finite
alternating projection's normalization. -/
@[expose] noncomputable def preparedParentSampledQuarticKernel
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (M : PlaneGroupedMonomial 1) :
    JetKernel chartCellFermi :=
  JetKernel.ofRelative chartCellFermi fun
    | 3, a, x => if a = jetQuarticWord then 24 * preparedParentSampledQuarticRow D j z M x else 0
    | _, _, _ => 0

private theorem preparedParentSampledQuarticKernel_ordered
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (M : PlaneGroupedMonomial 1)
    (x : RGAnchoredPositionTuple 3) :
    (preparedParentSampledQuarticKernel D j z M).value 4 jetQuarticWord x.val =
      preparedParentSampledQuarticRow D j z M x := by
  classical
  let f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ
    | 3, a, y => if a = jetQuarticWord then 24 * preparedParentSampledQuarticRow D j z M y else 0
    | _, _, _ => 0
  change (Nat.factorial 4 : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin 4),
    (Equiv.Perm.sign π : ℂ) * jetRestoreRelative chartCellFermi f 4
      (jetQuarticWord ∘ π) (x.val ∘ π)) = _
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 4))]
  · have hπa : jetQuarticWord ∘ (1 : Equiv.Perm (Fin 4)) = jetQuarticWord := rfl
    have hπx : x.val ∘ (1 : Equiv.Perm (Fin 4)) = x.val := rfl
    rw [hπa, hπx]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, jetRestoreRelative]
    have hB : 2 ≤ 3 + 1 ∧ Even (3 + 1) ∧
        InfraredBalancedLabels (fun i => (jetQuarticWord i).1) :=
      ⟨by decide, by decide, jetQuarticWord_balanced⟩
    rw [ite_eq_left hB]
    have hx : (⟨fun i => x.val i - x.val 0, sub_self _⟩ : RGAnchoredPositionTuple 3) = x := by
      apply Subtype.ext
      funext i
      change x.val i - x.val 0 = x.val i
      rw [show x.val 0 = (0 : Position) from x.property, sub_zero]
    rw [hx, x.property]
    have hzero :
        renormalizedLatticeCharacter (jetWordMomentum chartCellFermi jetQuarticWord) (0, 0) = 1 := by
      simp [renormalizedLatticeCharacter, sourceMomentumDot, rgIntegerDisplacement]
    rw [hzero, mul_one]
    simp only [f, ite_true]
    norm_num <;> ring
  · intro π _ hπ
    have ha : jetQuarticWord ∘ π ≠ jetQuarticWord := by
      intro h
      apply hπ
      apply Equiv.ext
      intro i
      exact congrArg Prod.fst (congrFun h i)
    simp only [jetRestoreRelative, f, ha, ite_false]
    split_ifs <;> simp
  · simp

/-- The collapse coefficient is twice the ordered quartic readout of
the corresponding raw kernel in normalized cell units. The signed
collapse and the raw readout use the same retained monomial. -/
theorem preparedParentCollapsedQuarticWeight_eq_sampled_readout
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (M : PlaneGroupedMonomial 1) :
    (∑ v ∈ Fintype.piFinset (fun i => (M.field i).support),
      preparedParentCollapsedQuarticWeight z M v) =
        2 * ((preparedParentSampledQuarticKernel D j z M).localReadout (infraredScale D j)).quartic := by
  change _ = 2 * (preparedParentSampledQuarticKernel D j z M).symbol 3 id 0
  rw [JetKernel.symbol_at_zero]
  change _ = 2 * ∑' y : RGAnchoredPositionTuple 3,
    (preparedParentSampledQuarticKernel D j z M).value 4 jetQuarticWord y.val
  simp only [preparedParentSampledQuarticKernel_ordered]
  rw [(preparedParentCollapsedQuarticWeight_hasSum_sampled_anchored D j z M).tsum_eq]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
