-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import all TiltedIsing.Impl.RG.DressedReferenceParity

/-! # Relabeling the single direction slot of a mixed cumulant -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Grassmann

private theorem stagedShell_even_of_odd_coord_zero {m : ℕ} (A : Alg m)
    (ha : ∀ S, ¬ Even S.card → (basis m).coord S A = 0) :
    Packet9ReferenceEven A := by
  classical
  let b := basis m
  have hSum : A = ∑ S, b.coord S A • b S := by
    exact (b.sum_equivFun A).symm
  unfold Packet9ReferenceEven
  conv_lhs => rw [hSum, map_sum]
  conv_rhs => rw [hSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, parity_basis]
  by_cases hs : Even S.card
  · rw [hs.neg_one_pow, one_smul]
  · simp only [b, ha S hs, zero_smul]

/-- The cumulant is unchanged when the direction is moved to slot zero
and the ordinary slots retain their order. All inserted words are even. -/
theorem stagedMixedTuple_eq_at_zero (w : Window) (g : ℝ) (j : ℕ) {r : ℕ}
    (pos : Fin (r+1)) (t₀ : StagedTerm w) (ts : Fin r → StagedTerm w) :
    stagedMixedTuple w g j pos t₀.value (fun i => (ts i).ordinaryValue) =
      stagedMixedTuple w g j 0 t₀.value (fun i => (ts i).ordinaryValue) := by
  classical
  let v : Fin r → PreparedCoords w := fun i => (ts i).ordinaryValue
  let z : Fin (r+1) → PreparedCoords w := Fin.insertNth 0 t₀.value v
  let e : Equiv.Perm (Fin (r+1)) := (finSuccEquiv' pos).trans (finSuccEquiv' 0).symm
  have hReindex : Fin.insertNth pos t₀.value v = z ∘ e := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove pos i with rfl | ⟨k, rfl⟩
    · simp [z, e]
    · simp [z, e]
  have hEven (i : Fin (r+1)) : Packet9ReferenceEven (packet9ShellOfCoordinates (z i)) := by
    apply stagedShell_even_of_odd_coord_zero
    intro S hS
    rw [stagedShell_coord]
    rcases Fin.eq_self_or_eq_succAbove (0 : Fin (r+1)) i with rfl | ⟨k, rfl⟩
    · have hc : S.card ≠ t₀.f := fun h => hS (h.symm ▸ t₀.even_f)
      simp only [z, Fin.insertNth_apply_same, StagedTerm.value,
        coord_ιMulti_gen_eq_zero_of_card_ne _ _ hc, VectorMeasure.integral_zero, mul_zero]
    · have hc : S.card ≠ (ts k).f := fun h => hS (h.symm ▸ (ts k).even_f)
      simp only [z, Fin.insertNth_apply_succAbove, v, StagedTerm.ordinaryValue,
        finiteWindowTransferWord_coord_eq_zero_of_card_ne _ _ _ _ _ _ hc, mul_zero]
  let X (i : Fin (r+1)) := splitAlg (substitute (packet9ShellOfCoordinates (z i)))
  have hCom (i k : Fin (r+1)) : Commute (X i) (X k) :=
    ((hEven i).commute _).map (splitAlg.comp substitute)
  have hp := referenceUV_gaussianCovarianceJointCumulant_permute
    (Matrix.diagonal (stagedStepCov w g j)) X hCom e
  funext u
  change stagedCumulantTest w g j u (r+1) (Fin.insertNth pos t₀.value v) =
    stagedCumulantTest w g j u (r+1) z
  rw [hReindex, stagedCumulantTest_apply, stagedCumulantTest_apply]
  change _ * (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant _ (X ∘ e))) =
    _ * (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant _ X))
  rw [hp]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
