-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryOrdinarySum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedBilinear
import Mathlib.Tactic

/-! # The retained marked phase in the physical rooted BBF sum -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- A slot of the marked child has exactly its relative position in the
rooted configuration, so the retained phase depends on the marked child
and the external momenta only (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGMarkedRetainedPhase_le_rootMoment
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (i l : Fin (a.words root).length) (source : ℤ × ℤ) (k : Fin n → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hk : ∀ t, ‖k t‖ ≤ B) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    ‖Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z
      ((a.words root).get i) ((a.words root).get l) source k : ℂ)) - 1‖ ≤
      B * ‖jetShellSite ((y root).val i).2 - jetShellSite source‖ +
      B * ‖jetShellSite ((y root).val l).2 - jetShellSite source‖ := by
  intro z
  have hslot (t : Fin (a.words root).length) :
      (z ((a.words root).get t)).2 = ((y root).val t).2 := by
    have he := congrArg Prod.snd (jetKernelOneStepSpatialEquiv_symm_word a root pivot y x root t)
    simpa only [z, x.property, add_zero] using he
  refine (norm_sourceRGMarkedRetainedPhase_sub_one_le z _ _ source k).trans ?_
  apply add_le_add
  · rw [hslot i]
    cases sourceRGOccurrenceInBlock (sourceRetainedBlock q n) ((a.words root).get i) with
    | none => exact mul_nonneg hB (norm_nonneg _)
    | some t => exact mul_le_mul_of_nonneg_right (hk t) (norm_nonneg _)
  · rw [hslot l]
    cases sourceRGOccurrenceInBlock (sourceRetainedBlock q n) ((a.words root).get l) with
    | none => exact mul_nonneg hB (norm_nonneg _)
    | some t => exact mul_le_mul_of_nonneg_right (hk t) (norm_nonneg _)

/-- The area-normalized selected covariance product times the retained
phase difference is summable under the marked first-moment mass. The
bound uses the ordinary shell-row factor on every edge
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGPhaseHistory_spatialSum_of_moment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (i l : Fin (a.words root).length) (source : ℤ × ℤ) (k : Fin n → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hk : ∀ t, ‖k t‖ ≤ B) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    ∀ (K : (j : Fin (r + 1)) → Y j → ℝ) (N : Fin (r + 1) → ℝ),
      let charge (y : Y root) := B * ‖jetShellSite (y.val i).2 - jetShellSite source‖ +
        B * ‖jetShellSite (y.val l).2 - jetShellSite source‖
      let A (j : Fin (r + 1)) (y : Y j) :=
        if hj : j = root then
          (K j y * jetPositionWeight κ s (Fin.cons source (fun t => (y.val t).2))) *
            charge (hj ▸ y)
        else K j y * jetPositionWeight κ s (fun t => (y.val t).2)
      (∀ j y, 0 ≤ K j y) →
      (∀ j, Summable (A j) ∧ (∑' y, A j y) ≤ N j) →
      let F (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
        let C : Matrix (Fin q) (Fin q) ℂ := fun u v =>
          g.value (z (sourceBlackBlock q n u)) (z (sourceWhiteBlock q n v))
        let phase := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z
          ((a.words root).get i) ((a.words root).get l) source k : ℂ))
        ‖phase - 1‖ * (jetPositionWeight κ s
          (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
            ((s ^ 2) ^ r * ‖contractionCovarianceProduct C h.2.val‖)) *
          ∏ j, K j (yx.1 j)
      Summable F ∧ (∑' yx, F yx) ≤ (∏ j, N j) *
        ∏ _j : {j : Fin (r + 1) // j ≠ root}, (c₁ * s) := by
  intro Y X K N charge A hK hA F
  have hcharge (y : Y root) : 0 ≤ charge y :=
    add_nonneg (mul_nonneg hB (norm_nonneg _)) (mul_nonneg hB (norm_nonneg _))
  obtain ⟨hSummable, hsum⟩ := sourceRGOrdinaryHistory_spatialSum_of_charge
    S a h root pivot none source (by simp) K N charge hK hcharge hA
  have hF (yx : ((j : Fin (r + 1)) → Y j) × X) : 0 ≤ F yx := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (pow_nonneg (sq_nonneg _) _) (norm_nonneg _))))
      (Finset.prod_nonneg fun j _ => hK j (yx.1 j))
  have hle (yx : ((j : Fin (r + 1)) → Y j) × X) :
      F yx ≤
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
        charge (yx.1 root) * (jetPositionWeight κ s
          (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
          ∏ j : {j : Fin (r + 1) // j ≠ root},
            s ^ 2 * ‖g.value (z (jetKernelOneStepParentBlackSlot a h root j))
              (z (jetKernelOneStepParentWhiteSlot a h root j))‖) * ∏ j, K j (yx.1 j) := by
    dsimp only [F]
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm yx).val
    have hp := sourceShellHistoryCovarianceProduct_eq_parentProduct g a h root z s
    change (s ^ 2) ^ r * ‖contractionCovarianceProduct
      (fun u v => g.value (z (sourceBlackBlock q n u)) (z (sourceWhiteBlock q n v))) h.2.val‖ = _ at hp
    rw [hp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sourceRGMarkedRetainedPhase_le_rootMoment
        a root pivot yx.1 yx.2 i l source k hB hk)
        (mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun _ _ =>
          mul_nonneg (sq_nonneg _) (norm_nonneg _))))
      (Finset.prod_nonneg fun j _ => hK j (yx.1 j))
  simp only [reduceCtorEq, ite_false, Prod.mk.eta] at hSummable hsum
  have hS := Summable.of_nonneg_of_le hF hle hSummable
  exact ⟨hS, (hS.tsum_le_tsum hle hSummable).trans hsum⟩

end TiltedIsing.Impl.RG
