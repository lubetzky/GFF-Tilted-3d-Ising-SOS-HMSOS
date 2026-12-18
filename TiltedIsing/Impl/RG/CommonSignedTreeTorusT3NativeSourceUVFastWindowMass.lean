-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVFastPatchMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordOuterActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledJet
public import TiltedIsing.Impl.Transfer.LastModeSourceFormula
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowTupleMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordWindowDisc
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordDiscJet
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteConnected
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import Mathlib.Tactic

/-! # A labelled source-disc majorant for the original moving fast window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Matrix Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

private theorem nativeUV_fastTupleHistoryMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    {r : ℕ} (P : Fin (r+1) → TorusFirstTreesPlanarInput) (amp : Fin (r+1) → ℂ)
    (hamp : ∀ v, ‖amp v‖ ≤ ∑ c, (if (P v).isRight then a else 1) *
      vacuumPlanarSplitCoefficient Q K.weights c (P v)) :
    let f := dressedSourceFastSpatialMatrixElement S.family S.member
    let A P := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
      f (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
    (∑' i : VacuumBarePlanarHistory P, ENNReal.ofReal
      ‖((r+1).factorial : ℂ)⁻¹ * (∏ v, amp v) *
        torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily words)
          (fun l => !(label l).2) id id (fun _ => 0) ∅ i‖) ≤
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (vacuumPlanarAbsorbedLine f) P /
        ((r+1).factorial : ℝ≥0∞) := by
  classical
  intro f A
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
    f (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
  let entry (i : VacuumBarePlanarHistory P) :=
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily words)
      (fun l => !(label l).2) id id (fun _ => 0) ∅ i
  let mass := ∑' i, ‖entry i‖
  let trees := ∑ t : {t : Finset (ForestPair (Fin (r+1))) // t ∈ wickSpanningTrees},
    ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine f)
      (P (firstTreeLabelledParent t k)).support (P k.succ).support
  let patch v c := (vacuumPlanarInputPatch L M c (P v)).2.2
  let R v : ℝ := if (P v).isRight then a else 1
  let w v c := R v * vacuumPlanarSplitCoefficient Q K.weights c (P v)
  let det v c := ‖(selectedPatchMatrix (patch v c) K.weights).det‖
  let cost v c := vacuumPlanarPatchGramCost (u := u) (M := m) (patch v c) K.weights B
  have hR (v : Fin (r+1)) : 0 ≤ R v := by
    unfold R
    split
    · exact ha
    · exact zero_le_one
  have hw v c : 0 ≤ w v c := mul_nonneg (hR _) (vacuumPlanarSplitCoefficient_nonneg Q _ _ _)
  have hcost v c : 0 ≤ cost v c := by unfold cost vacuumPlanarPatchGramCost; positivity
  have hmass₀ : 0 ≤ mass := tsum_nonneg fun _ => norm_nonneg _
  have htree (tag : Fin (r+1) → Bool) :
      ENNReal.ofReal mass * (∏ v, ENNReal.ofReal (det v (tag v))) ≤
      (∏ v, ENNReal.ofReal (cost v (tag v))) * trees := by
    have h := physicalT3_nativeUV_fastTuplePatchMass_le_of_gram S.family S.member K hK
      u W B hGram L M tag P m hm
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => norm_nonneg ((selectedPatchMatrix
      (patch v (tag v)) K.weights).det)), ← ENNReal.ofReal_mul hmass₀,
      ← ENNReal.ofReal_prod_of_nonneg (fun v _ => hcost v (tag v))]
    exact h
  have hcancel (v : Fin (r+1)) (c : Bool) :
      ENNReal.ofReal (det v c) * (ENNReal.ofReal (w v c) / ENNReal.ofReal (det v c)) =
        ENNReal.ofReal (w v c) := by
    by_cases hz : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0
    · simp [w,hz]
    · have hd : 0 < det v c := norm_pos_iff.mpr (hdet (P v) c hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul hd.le,
        mul_div_cancel₀ (w v c) hd.ne']
  have hprod := ennreal_mul_prod_split_le (ENNReal.ofReal mass) trees
    (fun v c => ENNReal.ofReal (w v c)) (fun v c => ENNReal.ofReal (det v c))
    (fun v c => ENNReal.ofReal (cost v c)) htree hcancel
  have hactivity (v : Fin (r+1)) (c : Bool) :
      ENNReal.ofReal (w v c) / ENNReal.ofReal (det v c) * ENNReal.ofReal (cost v c) =
        vacuumPlanarSplitActivity Q K.weights L M B u m a c (P v) := by
    by_cases hz : det v c = 0
    · have hc : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0 := by
        by_contra hh
        exact (hdet _ _ hh) (norm_eq_zero.mp hz)
      simp [w, hc, vacuumPlanarSplitActivity]
    · have hd : 0 < det v c := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul (div_nonneg (hw v c) hd.le)]
      rfl
  simp_rw [hactivity] at hprod
  have hnorm (i : VacuumBarePlanarHistory P) :
      ‖((r+1).factorial : ℂ)⁻¹ * (∏ v, amp v) * entry i‖ =
        (((r+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖) * ‖entry i‖ := by
    simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_prod]
  change (∑' i : VacuumBarePlanarHistory P, ENNReal.ofReal
    ‖((r+1).factorial : ℂ)⁻¹ * (∏ v, amp v) * entry i‖) ≤ _
  simp_rw [hnorm, ENNReal.ofReal_mul (by positivity : 0 ≤
    (((r+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖)), ENNReal.tsum_mul_left]
  have hsum : (∑' i : VacuumBarePlanarHistory P, ENNReal.ofReal ‖entry i‖) = ENNReal.ofReal mass := by
    have hm' : mass = ∑ i : VacuumBarePlanarHistory P, ‖entry i‖ := tsum_fintype _
    rw [hm', tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  rw [hsum, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]
  calc
    _ = ENNReal.ofReal mass * ENNReal.ofReal (∏ v, ‖amp v‖) *
        ((r+1).factorial : ℝ≥0∞)⁻¹ := by ac_rfl
    _ ≤ ENNReal.ofReal mass * ENNReal.ofReal (∏ v, ∑ c, w v c) *
        ((r+1).factorial : ℝ≥0∞)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => hamp v)))
        bot_le) bot_le
    _ ≤ _ := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => Finset.sum_nonneg fun c _ => hw v c)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => hw _ c)]
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ bot_le
      have hp : (∏ v, A (P v)) * trees =
          firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (vacuumPlanarAbsorbedLine f) P := by
        unfold trees firstTreePatternTupleWeight firstTreePatternUnrootedTerm
        rw [Finset.mul_sum]
      rw [← hp]
      exact hprod

private theorem nativeUV_fastWindowOrder_le_of_activity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (window : Finset HexVertex) (A : Finset TorusFirstTreesPlanarInput)
    (hA : ∀ P ∈ A, P.support ⊆ window)
    {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (hsite : ∀ x ∈ window, site (loc x) = torusFirstStepModeCoordinates x.1)
    (k : ℕ) (amp : TorusFirstTreesPlanarInput → ℂ)
    (hamp : ∀ P ∈ A, ‖amp P‖ ≤ 2 * (∑ c, (if P.isRight then a else 1) *
      vacuumPlanarSplitCoefficient Q K.weights c P)) :
    let f := dressedSourceFastSpatialMatrixElement S.family S.member
    let act P := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let C : Matrix (Fin n) (Fin n) ℂ := fun i l => f (site i - site l)
    let X := ∑ P ∈ A, vacuumPlanarWindowInput loc amp P
    let c := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X)
    ENNReal.ofReal ‖c (k+1)‖ ≤ ∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
      if (p 0).support ⊆ window then firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support
        (fun P => 2 * act P) (vacuumPlanarAbsorbedLine f) p / (k.factorial : ℝ≥0∞) else 0 := by
  classical
  intro f act C X c
  let term (P : Fin (k+1) → TorusFirstTreesPlanarInput) :=
    firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support (fun P => 2 * act P) (vacuumPlanarAbsorbedLine f) P /
      ((k+1).factorial : ℝ≥0∞)
  have hterm (P : Fin (k+1) → A) :
      ENNReal.ofReal ‖((k+1).factorial : ℂ)⁻¹ *
        firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
          (fun i => vacuumPlanarWindowInput loc amp (P i).val)‖ ≤ term (Subtype.val ∘ P) := by
    let p := Subtype.val ∘ P
    let word := vacuumBarePlanarWords p
    let label := firstTreeInputSlotLabel word
    have hmem i : label i ∈ window := by
      let slot := firstTreeInputSlotEnum word i
      apply hA (p slot.1) (P slot.1).property
      apply (vacuumPlanar_bareWords_mem_iff_support p slot.1 (label i)).mp
      exact List.get_mem _ _
    have hC : C.submatrix (loc ∘ label) (loc ∘ label) =
        (fun i l => f (torusFirstStepModeCoordinates (label i).1 -
          torusFirstStepModeCoordinates (label l).1)) := by
      ext i l
      exact congrArg f (congrArg₂ Sub.sub (hsite _ (hmem i)) (hsite _ (hmem l)))
    change ENNReal.ofReal ‖((k+1).factorial : ℂ)⁻¹ *
      firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
        (fun v => vacuumPlanarWindowInput loc amp (p v))‖ ≤ term p
    rw [vacuumPlanarWindow_cumulant_eq_histories C loc amp p]
    rw [show C.submatrix (loc ∘ firstTreeInputSlotLabel (vacuumBarePlanarWords p))
      (loc ∘ firstTreeInputSlotLabel (vacuumBarePlanarWords p)) = _ from hC,
      ← mul_assoc, ← tsum_mul_left]
    let amp' (v : Fin (k+1)) := amp (p v) / 2
    have hamp' (v : Fin (k+1)) : ‖amp' v‖ ≤ ∑ c, (if (p v).isRight then a else 1) *
        vacuumPlanarSplitCoefficient Q K.weights c (p v) := by
      unfold amp'
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2 (by
        rw [mul_comm]
        exact hamp (p v) (P v).property)
    have hscale (v : Fin (k+1)) : amp (p v) = 2 * amp' v := by
      unfold amp'
      ring
    let entry (h : VacuumBarePlanarHistory p) :=
      torusFirstStepBBFCoordinateEntry
        (fun i l => f (torusFirstStepModeCoordinates (label i).1 -
          torusFirstStepModeCoordinates (label l).1)) (firstTreeInputWordFamily word)
          (fun i => !(label i).2) id id (fun _ => 0) ∅ h
    let fct : ℂ := ((k+1).factorial : ℂ)⁻¹
    let base (h : VacuumBarePlanarHistory p) := fct * (∏ v, amp' v) * entry h
    have hscaled (h : VacuumBarePlanarHistory p) :
        fct * (∏ v, amp (p v)) * entry h = 2^(k+1) * base h := by
      have hp : (∏ v, amp (p v)) = (2:ℂ)^(k+1) * ∏ v, amp' v := by
        conv_lhs => rw [Finset.prod_congr rfl (fun v _ => hscale v)]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hp]
      unfold base
      ring
    change ENNReal.ofReal ‖∑' h : VacuumBarePlanarHistory p,
      fct * (∏ v, amp (p v)) * entry h‖ ≤ term p
    simp_rw [hscaled, tsum_mul_left, norm_mul, norm_pow, show ‖(2:ℂ)‖ = 2 by norm_num,
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^(k+1)),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    have ht := nativeUV_fastTupleHistoryMass Q S K hK u W B hGram
      L M m a hm ha hdet p amp' hamp'
    have hbase : ENNReal.ofReal ‖∑' h, base h‖ ≤ ∑' h, ENNReal.ofReal ‖base h‖ := by
      rw [tsum_fintype, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    have hmul : (2 : ℝ≥0∞)^(k+1) * ENNReal.ofReal ‖∑' h, base h‖ ≤
        (2 : ℝ≥0∞)^(k+1) * (firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support
          act (vacuumPlanarAbsorbedLine f) p / ((k+1).factorial : ℝ≥0∞)) :=
      mul_le_mul_of_nonneg_left (hbase.trans ht) bot_le
    refine hmul.trans_eq ?_
    unfold term firstTreePatternTupleWeight
    simp only [firstTreePatternUnrootedTerm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, mul_assoc, ← Finset.mul_sum, div_eq_mul_inv]
  rw [show c (k+1) = _ from vacuumPlanarWindow_logOrder_eq_cumulants C loc amp A]
  let F (P : Fin (k+1) → A) := ((k+1).factorial : ℂ)⁻¹ *
    firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
      (fun i => vacuumPlanarWindowInput loc amp (P i).val)
  let g (p : Fin (k+1) → TorusFirstTreesPlanarInput) :=
    if (p 0).support ⊆ window then firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support
      (fun P => 2 * act P) (vacuumPlanarAbsorbedLine f) p / (k.factorial : ℝ≥0∞) else 0
  have hinj : Function.Injective (fun P : Fin (k+1) → A => (Subtype.val ∘ P)) := by
    intro P P' h
    funext i
    exact Subtype.ext (congrFun h i)
  calc
    ENNReal.ofReal ‖∑ P, F P‖ ≤ ∑ P, ENNReal.ofReal ‖F P‖ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ ∑ P, g (Subtype.val ∘ P) := by
      apply Finset.sum_le_sum
      intro P _
      rw [show g (Subtype.val ∘ P) = _ from ite_eq_left (hA _ (P 0).property)]
      apply (hterm P).trans
      exact ENNReal.div_le_div_left (by exact_mod_cast Nat.factorial_le (Nat.le_succ k)) _
    _ ≤ ∑' p, g p := by
      have heq : (∑' P : Fin (k+1) → A, g (Subtype.val ∘ P)) =
          ∑ P : Fin (k+1) → A, g (Subtype.val ∘ P) := tsum_fintype _
      exact heq.symm.le.trans (ENNReal.tsum_comp_le_tsum_of_injective hinj g)

private theorem nativeUV_fastWindowOrderMajorant
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    {q : ℕ} (e : Fin (q+1) → CoefficientRgEdge) (ha' : 0 < a)
    (window : Finset HexVertex) {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (hsite : ∀ x ∈ window, site (loc x) = torusFirstStepModeCoordinates x.1) :
    let f := dressedSourceFastSpatialMatrixElement S.family S.member
    let act P := 2 * ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let C : Matrix (Fin n) (Fin n) ℂ := fun i l => f (site i - site l)
    let Y (A : Fin (q+1) → ℂ) := ∑ P ∈ vacuumPlanarWindowInputs window,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights e A) P
    let c (k : ℕ) (A : Fin (q+1) → ℂ) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (Y A)) (k+1)
    (∀ x ∈ window, firstTreePatternSeries TorusFirstTreesPlanarInput.support act
      (vacuumPlanarAbsorbedLine f) x ≠ ⊤) →
    ∃ (R : ℝ) (M : ℕ → ℝ), 0 < R ∧ Summable M ∧ ∀ k A, ‖A‖ < R → ‖c k A‖ ≤ M k := by
  classical
  intro f act C Y c hRoot
  let R := min (a/(q+1)) (1/(2*(q+1)))
  have hR : 0 < R := lt_min (div_pos ha' (by positivity)) (by positivity)
  let m₀ (k : ℕ) := ∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
    if (p 0).support ⊆ window then
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support act (vacuumPlanarAbsorbedLine f) p /
        (k.factorial : ℝ≥0∞) else 0
  have hm₀ : (∑' k, m₀ k) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr hRoot)
    (firstTreePatternTupleWeight_window_le _ _ _ _ vacuumPlanarInput_support_nonempty)
  refine ⟨R, fun k => (m₀ k).toReal, hR, ENNReal.summable_toReal hm₀, ?_⟩
  intro k A hA
  have h := nativeUV_fastWindowOrder_le_of_activity Q S K hK u W B hGram
    L M m a hm ha hdet window (vacuumPlanarWindowInputs window)
    (fun P hP => (mem_vacuumPlanarWindowInputs window P).mp hP) site loc hsite
    k (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights e A)
    (fun P _ => allWordWindowAmplitude_norm_le_split Q K.weights e P A hA)
  have hk : ENNReal.ofReal ‖c k A‖ ≤ m₀ k := h
  have hf : m₀ k ≠ ⊤ := ne_top_of_le_ne_top hm₀ (ENNReal.le_tsum k)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg (c k A))] using ENNReal.toReal_mono hf hk

noncomputable local instance fastWindowRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance fastWindowSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- Absolute summability of the full labelled jet of the original moving fast
log on each patch window. The unrooted window sum uses the rooted activity
reserve before taking any source derivative. -/
theorem physicalT3_nativeUV_fastWindowLabelledMass_of_rootedActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    {q : ℕ} (e : Fin (q+1) → CoefficientRgEdge) (ha' : 0 < a)
    (window : Finset HexVertex) {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (hsite : ∀ x ∈ window, site (loc x) = torusFirstStepModeCoordinates x.1) :
    let f := dressedSourceFastSpatialMatrixElement S.family S.member
    let act P := 2 * ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let C : Matrix (Fin n) (Fin n) ℂ := fun i l => f (site i - site l)
    let Y (A : Fin (q+1) → ℂ) := ∑ P ∈ vacuumPlanarWindowInputs window,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights e A) P
    let c (k : ℕ) (A : Fin (q+1) → ℂ) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (Y A)) (k+1)
    (∀ x ∈ window, firstTreePatternSeries TorusFirstTreesPlanarInput.support act
      (vacuumPlanarAbsorbedLine f) x ≠ ⊤) →
    Summable (fun k => ‖allWordLabelledJet 0 (q+1) (allWordCoordinateDirection (q+1)) (c k)‖) := by
  intro f act C Y c hRoot
  obtain ⟨R, majorant, hR, hM, hBound⟩ := nativeUV_fastWindowOrderMajorant
    Q S K hK u W B hGram L M m a hm ha hdet e ha' window site loc hsite hRoot
  let F := (gaussianCovarianceFunctional C).toContinuousLinearMap
  have hY (t : Fin (q+1) → ℂ) : AnalyticAt ℂ Y t :=
    allWord_outerInsertion_analyticAt D β ξ K.weights e window loc t
  exact allWordLabelledJet_norm_summable_of_disc 0 (q+1) (allWordCoordinateDirection (q+1))
    c R hR majorant hM (fun k t _ => vacuumPlanarSpatial_logOrder_analyticAt F (hY t) (k+1))
    (fun k t ht => hBound k t (by simpa only [Metric.mem_ball, dist_zero_right] using ht))

end TiltedIsing.Impl.RG.Packet3
