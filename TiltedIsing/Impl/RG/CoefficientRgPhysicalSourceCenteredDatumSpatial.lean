-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredDatum
import Mathlib.Tactic

/-! # Spatial majorization of the actual centered occurrence cumulant -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The actual signed centered occurrence datum is absolutely summable
in the rooted spatial coordinates. The bound retains the common extraction
cost and all shell-scale powers. Wick signs are taken inside the norm before
applying the positive history estimate (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredDatum_spatialSum_of_markedMoment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ C b : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hC : 0 ≤ C) (hb : 0 < b)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ j, Even (a.words j).length)
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (i l : Fin (a.words root).length) (source : ℤ × ℤ) (k : Fin n → ℂ)
    {B R L : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hk : ∀ t, ‖k t‖ ≤ B) (hBL : B ≤ L * s) (hRL : R ≤ L * s)
    (hD : S.HasDisplacementBound R) :
    let g' := sourceRGRescaledPairing g s
    let Y (j : Fin (r + 1)) := {y : Fin (a.words j).length → JetLeg × (ℤ × ℤ) //
      (y (pivot j)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    (∀ (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (y : (j : Fin (r + 1)) → Y j) (v : {j : Fin (r + 1) // j ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g' κ s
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
      let F (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        let z := pos yx
        let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
        let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l)
        let az := z ∘ sourceBlackBlock q n
        let dz := z ∘ sourceWhiteBlock q n
        let az' := sourceShellHistoryMoveSite az black source
        let dz' := sourceShellHistoryMoveSite dz white source
        let V : Matrix (Fin q) (Fin q) ℂ := fun f t => g'.value (az f) (dz t)
        let V' : Matrix (Fin q) (Fin q) ℂ := fun f t => g'.value (az' f) (dz' t)
        let phase := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z
          ((a.words root).get i) ((a.words root).get l) source k : ℂ))
        jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
          ((s ^ 2) ^ r * ‖phase *
            renormalizedVertexCumulant a V -
            renormalizedVertexCumulant a V'‖) *
          ∏ j, K j (yx.1 j)
      Summable F ∧
        (∑' yx, F yx) ≤ renormalizedExternalExtractionCost n *
          (
          (Nat.card (JetKernelOneStepAssignedWickTrees
            (fun v => Nat.card {j : Fin q ⊕ Fin q //
              Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
            ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) * (∏ j, N j) *
              (max C c₁ * s) ^ r))) := by
  classical
  intro g' Y X hrow K N pos A M hK hA hM hSum F
  let B (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (yx : ((j : Fin (r + 1)) → Y j) × X) :=
    let z := pos yx
    let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
    let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l)
    let az := z ∘ sourceBlackBlock q n
    let dz := z ∘ sourceWhiteBlock q n
    let az' := sourceShellHistoryMoveSite az black source
    let dz' := sourceShellHistoryMoveSite dz white source
    let V : Matrix (Fin q) (Fin q) ℂ := fun f t => g'.value (az f) (dz t)
    let V' : Matrix (Fin q) (Fin q) ℂ := fun f t => g'.value (az' f) (dz' t)
    let phase := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z
      ((a.words root).get i) ((a.words root).get l) source k : ℂ))
    jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
      ((s ^ 2) ^ r * ‖phase *
        sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V -
        sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V'‖) *
      ∏ j, K j (yx.1 j)
  let E := renormalizedExternalExtractionCost n
  have hE : 0 ≤ E := by unfold E renormalizedExternalExtractionCost; exact norm_nonneg _
  obtain ⟨hS, hsum⟩ := sourceRGCenteredRescaledHistories_spatialSum_of_markedMoment S hC hb
    a root pivot i l source k hB hR hL hk hBL hRL hD hrow K N hK hA hM hSum
  change Summable (fun yx => ∑ h, B h yx) at hS
  change (∑' yx, ∑ h, B h yx) ≤ _ at hsum
  have hn (yx : ((j : Fin (r + 1)) → Y j) × X) : 0 ≤ F yx := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (pow_nonneg (sq_nonneg _) _) (norm_nonneg _)))
      (Finset.prod_nonneg fun j _ => hK j (yx.1 j))
  have hpoint (yx : ((j : Fin (r + 1)) → Y j) × X) : F yx ≤ E * ∑ h, B h yx := by
    let z := pos yx
    let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
    let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l)
    let az := z ∘ sourceBlackBlock q n
    let dz := z ∘ sourceWhiteBlock q n
    let az' := sourceShellHistoryMoveSite az black source
    let dz' := sourceShellHistoryMoveSite dz white source
    let V : Matrix (Fin q) (Fin q) ℂ := fun f t => g'.value (az f) (dz t)
    let V' : Matrix (Fin q) (Fin q) ℂ := fun f t => g'.value (az' f) (dz' t)
    let phase := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z
      ((a.words root).get i) ((a.words root).get l) source k : ℂ))
    let W := jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2))
    let J := ∏ j, K j (yx.1 j)
    let P (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
      ‖phase * sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V -
        sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V'‖
    have h := norm_renormalizedVertexCumulant_centered_le_wickHistories a heven V V' phase
    change W * ((s ^ 2) ^ r * ‖phase * renormalizedVertexCumulant a V -
      renormalizedVertexCumulant a V'‖) * J ≤ E * ∑ h, W * ((s ^ 2) ^ r * P h) * J
    have hW : 0 ≤ W := Real.exp_nonneg _
    have hJ : 0 ≤ J := Finset.prod_nonneg fun j _ => hK j (yx.1 j)
    have hs : 0 ≤ (s ^ 2) ^ r := pow_nonneg (sq_nonneg _) _
    calc
      _ ≤ W * ((s ^ 2) ^ r * (E * ∑ h, P h)) * J :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h hs) hW) hJ
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl
                  intro h _; ring
  have hmaj := hS.mul_left E
  have hSF : Summable F := .of_nonneg_of_le hn hpoint hmaj
  refine ⟨hSF, (hSF.tsum_le_tsum hpoint hmaj).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hsum hE

end TiltedIsing.Impl.RG
