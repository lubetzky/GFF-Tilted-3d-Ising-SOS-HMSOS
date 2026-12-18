-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryResidualSum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryRootMoment
import Mathlib.Tactic

/-! # The ordinary-row costs in a centered physical Wick history -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The phase and both residual Gram displacements use the same enlarged
marked mass. The white residual is weighted by the selected covariance
product after the black update (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOrdinaryHistory_spatialSum_of_markedMoment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (i l : Fin (a.words root).length) (source : ℤ × ℤ) (k : Fin n → ℂ)
    (black : Option (Fin q))
    {B R L b : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hL : 0 ≤ L) (hb : 0 < b)
    (hk : ∀ t, ‖k t‖ ≤ B) (hBL : B ≤ L * s) (hRL : R ≤ L * s)
    (hblack : ∀ j, black = some j → a.owner (sourceBlackBlock q n j) = root) :
    let Y (j : Fin (r + 1)) := {y : Fin (a.words j).length → JetLeg × (ℤ × ℤ) //
      (y (pivot j)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    ∀ (K : (j : Fin (r + 1)) → Y j → ℝ) (N : Fin (r + 1) → ℝ),
      let A (j : Fin (r + 1)) (y : Y j) :=
        K j y * jetPositionWeight κ s (fun t => (y.val t).2)
      let M (y : Y root) := K root y *
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
          (Fin.cons source (fun t => (y.val t).2))
      (∀ j y, 0 ≤ K j y) →
      (∀ j, j ≠ root → Summable (A j) ∧ (∑' y, A j y) ≤ N j) →
      Summable M → (∑' y, M y) ≤ N root →
      let F (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
        let C : Matrix (Fin q) (Fin q) ℂ := fun u v =>
          g.value (z (sourceBlackBlock q n u)) (z (sourceWhiteBlock q n v))
        let C₁ : Matrix (Fin q) (Fin q) ℂ := fun u v =>
          g.value (sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n) black source u)
            (z (sourceWhiteBlock q n v))
        let phase := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z
          ((a.words root).get i) ((a.words root).get l) source k : ℂ))
        let W := jetPositionWeight κ s
          (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2))
        ((‖phase - 1‖ + R * ‖jetShellSite source -
          jetShellSite (z ((a.words root).get i)).2‖) *
            (W * ((s ^ 2) ^ r * ‖contractionCovarianceProduct C h.2.val‖)) +
          (R * ‖jetShellSite source - jetShellSite (z ((a.words root).get l)).2‖) *
            (W * ((s ^ 2) ^ r * ‖contractionCovarianceProduct C₁ h.2.val‖))) *
          ∏ j, K j (yx.1 j)
      Summable F ∧ (∑' yx, F yx) ≤
        (4 * L * (2 / b ^ 2)) * (∏ j, N j) *
          ∏ _j : {j : Fin (r + 1) // j ≠ root}, (c₁ * s) := by
  classical
  intro Y X K N A M hK hA hM hMN F
  let J := L * (2 / b ^ 2)
  let N₁ (j : Fin (r + 1)) := if j = root then J * N j else N j
  let N₂ (j : Fin (r + 1)) := if j = root then (2 * J) * N j else N j
  let ysites (y : Y root) (t : Fin (a.words root).length) := (y.val t).2
  have hphase := jetPositionWeight_markedRootTwoMoments_tsum_le
    ysites i l source κ S.scale_pos hb hB hL hBL (K root) (hK root) hM hMN
  have hres (t : Fin (a.words root).length) :=
    jetPositionWeight_markedRootMoment_tsum_le
      ysites t source κ S.scale_pos hb hR hL hRL (K root) (hK root) hM hMN
  have hp := sourceRGPhaseHistory_spatialSum_of_moment S a h root pivot
    i l source k hB hk K N₂ hK (by
      intro j
      by_cases hj : j = root
      · subst j
        simpa only [J, N₂, dite_true, ite_true, ysites, mul_assoc] using hphase
      · simpa only [N₂, hj, dite_false, ite_false, A] using hA j hj)
  have hr (t : Fin (a.words root).length) (move : Option (Fin q))
      (hm : ∀ j, move = some j → a.owner (sourceBlackBlock q n j) = root) :=
    sourceRGResidualHistory_spatialSum_of_moment S a h root pivot t source move
      hR hm K N₁ hK (by
        intro j
        by_cases hj : j = root
        · subst j
          simpa only [J, N₁, dite_true, ite_true, ysites, norm_sub_rev (jetShellSite source)]
            using hres t
        · simpa only [N₁, hj, dite_false, ite_false, A] using hA j hj)
  obtain ⟨hpS, hpB⟩ := hp
  obtain ⟨hiS, hiB⟩ := hr i none (by simp)
  obtain ⟨hlS, hlB⟩ := hr l black hblack
  let P (u : ℝ) :=
    (∏ j : Fin (r + 1), if j = root then u * N j else N j) *
      ∏ _j : {j : Fin (r + 1) // j ≠ root}, (c₁ * s)
  have hprod (u : ℝ) : P u = u * (∏ j, N j) *
      ∏ _j : {j : Fin (r + 1) // j ≠ root}, (c₁ * s) := by
    unfold P
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root),
      ← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ root)]
    simp only [ite_true]
    rw [mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
  have hcombine {fp fi fl : ((j : Fin (r + 1)) → Y j) × X → ℝ}
      (hpS : Summable fp) (hiS : Summable fi) (hlS : Summable fl)
      (hpB : ∑' yx, fp yx ≤ P (2 * J)) (hiB : ∑' yx, fi yx ≤ P J)
      (hlB : ∑' yx, fl yx ≤ P J)
      (hF : ∀ yx, F yx = (fp yx + fi yx) + fl yx) :
      Summable F ∧ (∑' yx, F yx) ≤ (4 * L * (2 / b ^ 2)) * (∏ j, N j) *
        ∏ _j : {j : Fin (r + 1) // j ≠ root}, (c₁ * s) := by
    rw [show F = _ from funext hF]
    refine ⟨(hpS.add hiS).add hlS, ?_⟩
    rw [Summable.tsum_add (hpS.add hiS) hlS, hpS.tsum_add hiS]
    refine (add_le_add (add_le_add hpB hiB) hlB).trans_eq ?_
    rw [hprod (2 * J), hprod J]
    unfold J
    ring
  refine hcombine hpS hiS hlS hpB hiB hlB ?_
  intro yx
  dsimp only [F, sourceShellHistoryMoveSite, Option.elim_none, Function.comp_apply]
  ring

end TiltedIsing.Impl.RG
