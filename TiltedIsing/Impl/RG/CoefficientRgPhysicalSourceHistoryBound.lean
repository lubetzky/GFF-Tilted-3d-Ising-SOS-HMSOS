-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryCenteredSum
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryMarkedSlots
import Mathlib.Tactic

/-! # The spatial bound for a centered physical source history -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- At one fixed history, the complete centered BBF integral has an
absolutely summable weighted spatial bound. The same enlarged marked
mass covers the two selected moves, the residual Gram moves and the
retained phase. The input (G) bounds the residual Gram factor on the
configuration class being estimated (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredHistory_spatialSum_of_markedMoment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ κGram sGram cGram cΓ C b : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    (SGram : JetKernelTreeShellControl g κGram sGram cGram cΓ)
    (hC : 0 ≤ C) (hb : 0 < b)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (i l : Fin (a.words root).length) (source : ℤ × ℤ) (k : Fin n → ℂ)
    {B R L G : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hk : ∀ t, ‖k t‖ ≤ B) (hBL : B ≤ L * s) (hRL : R ≤ L * s)
    (hD : SGram.HasDisplacementBound R) :
    let Y (j : Fin (r + 1)) := {y : Fin (a.words j).length → JetLeg × (ℤ × ℤ) //
      (y (pivot j)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    (∀ (y : (j : Fin (r + 1)) → Y j) (v : {j : Fin (r + 1) // j ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    ∀ (K : (j : Fin (r + 1)) → Y j → ℝ) (N : Fin (r + 1) → ℝ),
      let pos (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
      let A (j : Fin (r + 1)) (y : Y j) :=
        K j y * jetPositionWeight κ s (fun t => (y.val t).2)
      let M (y : Y root) := K root y *
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
          (Fin.cons source (fun t => (y.val t).2))
      (∀ j y, 0 ≤ K j y) →
      (∀ j, j ≠ root → Summable (A j) ∧ (∑' y, A j y) ≤ N j) →
      Summable M → (∑' y, M y) ≤ N root →
      (∀ yx, (∏ j, K j (yx.1 j)) ≠ 0 →
        sourceShellHistoryGramBudget sGram cΓ (pos yx ∘ sourceBlackBlock q n)
          (pos yx ∘ sourceWhiteBlock q n) h.2.val ≤ G) →
      let F (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        let z := pos yx
        let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
        let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l)
        let az := z ∘ sourceBlackBlock q n
        let dz := z ∘ sourceWhiteBlock q n
        let az' := sourceShellHistoryMoveSite az black source
        let dz' := sourceShellHistoryMoveSite dz white source
        let V : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (az f) (dz t)
        let V' : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (az' f) (dz' t)
        let phase := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z
          ((a.words root).get i) ((a.words root).get l) source k : ℂ))
        jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
          ((s ^ 2) ^ r * ‖phase *
            sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V -
            sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V'‖) *
          ∏ j, K j (yx.1 j)
      Summable F ∧ (∑' yx, F yx) ≤
        G * ((4 * L + 2) * (2 / b ^ 2) * (∏ j, N j) *
          ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s)) := by
  classical
  intro Y X hrow K N pos A M hK hA hM hSum hGram F
  let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
  let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l)
  have hOrd := sourceRGOrdinaryHistory_spatialSum_of_markedMoment S a h root pivot
    i l source k black hB hR hL hb hk hBL hRL
    (fun _ hj => sourceRGMarkedBlock_owner a _ root i hj) K N hK hA hM hSum
  have hBlack := sourceRGSelectedBlackCost_spatialSum_of_markedMoment S hC hb
    a h root pivot i source (fun y v u => hrow y v true u) K N hK hA hM hSum
  have hWhite := sourceRGSelectedWhiteCost_spatialSum_of_markedMoment S hC hb
    a h root pivot i l source (fun y v u => hrow y v false u) K N hK hA hM hSum
  obtain ⟨hoS, hoB⟩ := hOrd
  obtain ⟨hbS, hbB⟩ := hBlack
  obtain ⟨hwS, hwB⟩ := hWhite
  let Q := ∏ j, N j
  let J := 2 / b ^ 2
  let P := ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s)
  let P₀ := ∏ _j : {j : Fin (r + 1) // j ≠ root}, (c₁ * s)
  have hs0 := S.scale_pos.le
  have hc₁ := S.line_pos.le
  have hQ : 0 ≤ Q := by
    unfold Q
    apply Finset.prod_nonneg
    intro j _
    by_cases hj : j = root
    · subst j
      exact (tsum_nonneg fun y => mul_nonneg (hK root y) (Real.exp_nonneg _)).trans hSum
    · exact (tsum_nonneg fun y => mul_nonneg (hK j y) (Real.exp_nonneg _)).trans (hA j hj).2
  have hP : P₀ ≤ P := Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hc₁ hs0)
    (fun _ _ => mul_le_mul_of_nonneg_right (le_max_right _ _) hs0)
  have hF₀ (yx : ((j : Fin (r + 1)) → Y j) × X) : 0 ≤ F yx := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (pow_nonneg (sq_nonneg _) _) (norm_nonneg _)))
      (Finset.prod_nonneg fun j _ => hK j (yx.1 j))
  have hcombine {fo fb fw : ((j : Fin (r + 1)) → Y j) × X → ℝ}
      (hoS : Summable fo) (hbS : Summable fb) (hwS : Summable fw)
      (hoB : ∑' yx, fo yx ≤ (4 * L * J) * Q * P₀)
      (hbB : ∑' yx, fb yx ≤ J * Q * P)
      (hwB : ∑' yx, fw yx ≤ J * Q * P)
      (hle : ∀ yx, F yx ≤ G * ((fo yx + fb yx) + fw yx)) :
      Summable F ∧ (∑' yx, F yx) ≤ G * ((4 * L + 2) * J * Q * P) := by
    have hS := (((hoS.add hbS).add hwS).mul_left G)
    have hSF := Summable.of_nonneg_of_le hF₀ hle hS
    refine ⟨hSF, (hSF.tsum_le_tsum hle hS).trans ?_⟩
    rw [tsum_mul_left, (hoS.add hbS).tsum_add hwS, hoS.tsum_add hbS]
    apply mul_le_mul_of_nonneg_left _ hG
    have hO : ∑' yx, fo yx ≤ (4 * L * J) * Q * P :=
      hoB.trans (mul_le_mul_of_nonneg_left hP (by unfold J; positivity))
    exact (add_le_add (add_le_add hO hbB) hwB).trans_eq (by ring)
  refine hcombine hoS hbS hwS hoB hbB hwB ?_
  intro yx
  let z := pos yx
  let az := z ∘ sourceBlackBlock q n
  let dz := z ∘ sourceWhiteBlock q n
  let a₁ := sourceShellHistoryMoveSite az black source
  let d₁ := sourceShellHistoryMoveSite dz white source
  let V : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (az f) (dz t)
  let V₁ : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (a₁ f) (dz t)
  let V₂ : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (a₁ f) (d₁ t)
  let phase := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z
    ((a.words root).get i) ((a.words root).get l) source k : ℂ))
  let mb := ‖jetShellSite source - jetShellSite (z ((a.words root).get i)).2‖
  let mw := ‖jetShellSite source - jetShellSite (z ((a.words root).get l)).2‖
  let W := jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2))
  let Kprod := ∏ j, K j (yx.1 j)
  let D₀ := (‖phase - 1‖ + R * mb) * ‖contractionCovarianceProduct V h.2.val‖ +
    (R * mw) * ‖contractionCovarianceProduct V₁ h.2.val‖
  let D₁ := sourceShellHistorySelectedBlackCost h.2.val V V₁ black
  let D₂ := sourceShellHistorySelectedWhiteCost h.2.val V₁ V₂ white
  let T₀ := ((‖phase - 1‖ + R * mb) * (W * ((s ^ 2) ^ r *
    ‖contractionCovarianceProduct V h.2.val‖)) +
    (R * mw) * (W * ((s ^ 2) ^ r * ‖contractionCovarianceProduct V₁ h.2.val‖))) * Kprod
  change F yx ≤ G * ((T₀ + W * ((s ^ 2) ^ r * D₁) * Kprod) +
    W * ((s ^ 2) ^ r * D₂) * Kprod)
  change W * ((s ^ 2) ^ r * ‖phase *
    sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V -
    sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V₂‖) * Kprod ≤ _
  by_cases hzero : Kprod = 0
  · simp only [T₀, hzero, mul_zero, add_zero, le_refl]
  have hb₁ (f : Fin q) (hf : black = some f) : ‖jetShellSite source - jetShellSite (az f).2‖ ≤ mb := by
    change sourceRGOccurrenceInBlock _ _ = _ at hf
    have he := (sourceRGOccurrenceInBlock_eq_some_iff _ _ _).mp hf
    change ‖jetShellSite source - jetShellSite (z (sourceBlackBlock q n f)).2‖ ≤ mb
    rw [he]
  have hw₁ (f : Fin q) (hf : white = some f) : ‖jetShellSite source - jetShellSite (dz f).2‖ ≤ mw := by
    change sourceRGOccurrenceInBlock _ _ = _ at hf
    have he := (sourceRGOccurrenceInBlock_eq_some_iff _ _ _).mp hf
    change ‖jetShellSite source - jetShellSite (z (sourceWhiteBlock q n f)).2‖ ≤ mw
    rw [he]
  have hnorm := norm_sourceShellHistory_centered_bilinear_le SGram hD h.1.val
    a.blackVertex a.whiteVertex az dz h.2.val
    (wickSpanningTrees_isTree h.1.property).isAcyclic black white source phase hR
  have hbudget := sourceShellHistoryCenteredBudget_le_selected_add_residual SGram az dz
    h.2.val black white source phase hR (norm_nonneg _) (norm_nonneg _) hb₁ hw₁
  have hD₁ : 0 ≤ D₁ := by
    unfold D₁ sourceShellHistorySelectedBlackCost
    exact Finset.sum_nonneg fun _ _ => by
      split
      · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      · exact le_rfl
  have hD₂ : 0 ≤ D₂ := by
    unfold D₂ sourceShellHistorySelectedWhiteCost
    exact Finset.sum_nonneg fun _ _ => by
      split
      · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      · exact le_rfl
  have hD₀ : 0 ≤ D₀ := by unfold D₀ mb mw; positivity
  have hsmall : 0 ≤ (s ^ 2) ^ r := pow_nonneg (sq_nonneg _) _
  have hKprod : 0 ≤ Kprod := Finset.prod_nonneg fun j _ => hK j (yx.1 j)
  have hwgt : 0 ≤ W := Real.exp_nonneg _
  have hGram' := hGram yx hzero
  calc
    _ ≤ W * ((s ^ 2) ^ r * ((D₀ + D₁ + D₂) *
        sourceShellHistoryGramBudget sGram cΓ az dz h.2.val)) * Kprod :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hnorm.trans hbudget) hsmall) hwgt) hKprod
    _ ≤ W * ((s ^ 2) ^ r * ((D₀ + D₁ + D₂) * G)) * Kprod :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hGram' (add_nonneg (add_nonneg hD₀ hD₁) hD₂)) hsmall) hwgt) hKprod
    _ = _ := by unfold T₀ D₀; ring

end TiltedIsing.Impl.RG
