-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryOrdinaryGluing
import Mathlib.Tactic

/-! # Summing the ordinary covariance product with one marked factor -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Sum the area-normalized selected covariance product with an additional
nonnegative factor of the marked relative sites. This factor can be paid
from the first moment of the marked child for a residual displacement or
the retained phase. If the first leg already moved on a selected line,
the parent row at that edge has the corresponding translated anchor
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOrdinaryHistory_spatialSum_of_charge
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (moved : Option {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    (∀ i, moved = some i → a.owner (b i) = root) →
    ∀ (K : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ) (c : Y root → ℝ),
      let A (i : Fin (r + 1)) (y : Y i) :=
        if hi : i = root then
          (K i y * jetPositionWeight κ s (Fin.cons source (fun j => (y.val j).2))) *
            c (hi ▸ y)
        else K i y * jetPositionWeight κ s (fun j => (y.val j).2)
      (∀ i y, 0 ≤ K i y) → (∀ y, 0 ≤ c y) →
      (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
      let F (yx : ((i : Fin (r + 1)) → Y i) × X) :=
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
        let l i := ((z (b i)).1, if moved = some i then source else (z (b i)).2)
        c (yx.1 root) * (jetPositionWeight κ s
          (Fin.cons source (fun j => (z (Fin.natAdd (q + q) j)).2)) *
          ∏ i, s ^ 2 * ‖g.value (l i) (z (w i))‖) * ∏ i, K i (yx.1 i)
      Summable F ∧ (∑' yx, F yx) ≤ (∏ i, N i) *
        ∏ _i : {i : Fin (r + 1) // i ≠ root}, (c₁ * s) := by
  intro Y X b w hm K N c A hK hc hMass F
  let shift (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root}) :=
    if moved = some i then source - (jetKernelOneStepRelativeOccurrence a pivot y (b i)).2 else 0
  have hA (i : Fin (r + 1)) (y : Y i) : 0 ≤ A i y := by
    unfold A
    split
    · exact mul_nonneg (mul_nonneg (hK i y) (Real.exp_nonneg _)) (hc _)
    · exact mul_nonneg (hK i y) (Real.exp_nonneg _)
  have hF (yx : ((i : Fin (r + 1)) → Y i) × X) : 0 ≤ F yx := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (hc _) (mul_nonneg (Real.exp_nonneg _)
      (Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))))
      (Finset.prod_nonneg fun i _ => hK i (yx.1 i))
  have hsum := sourceRGOrdinaryHistory_spatialSum_of_markedMass S a h root pivot
    shift A N F 1 zero_le_one hA hMass hF
  simp only [one_mul] at hsum
  apply hsum
  intro y x
  let W (i : Fin (r + 1)) := if i = root then jetPositionWeight κ s
    (Fin.cons source (fun j => ((y i).val j).2)) else jetPositionWeight κ s (fun j => ((y i).val j).2)
  have hchild (i : Fin (r + 1)) :
      A i (y i) = (K i (y i) * W i) * (if i = root then c (y root) else 1) := by
    by_cases hi : i = root
    · subst i
      simp [A, W]
    · simp [A, W, hi]
  have hprod : (∏ i, A i (y i)) = (∏ i, K i (y i)) * (∏ i, W i) * c (y root) := by
    simp only [hchild, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hh := sourceRGOrdinaryHistory_afterSelectedMove_weighted_le g a h root pivot y x moved
    source κ s S.kappa_nonneg S.scale_pos.le hm
  have hKprod : 0 ≤ ∏ i, K i (y i) := Finset.prod_nonneg fun i _ => hK i (y i)
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (hc (y root))) hKprod
  refine hh'.trans_eq ?_
  rw [hprod]
  dsimp only [W, shift]
  ring

end TiltedIsing.Impl.RG
