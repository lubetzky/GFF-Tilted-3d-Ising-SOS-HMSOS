-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import Mathlib.Tactic

/-! # Charge changes of basis through printed child preparation -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Act on the four Majorana colors at each site by the same matrix. -/
@[expose] noncomputable def printedColorMap (A : Fin 4 → Fin 4 → ℂ) : PlaneField →ₗ[ℂ] PlaneField :=
  Finsupp.linearCombination ℂ fun v : Leg =>
    ∑ γ, A v.2 γ • planeFieldAt (v.1, γ)

theorem printedColorMap_at (A : Fin 4 → Fin 4 → ℂ) (v : Leg) :
    printedColorMap A (planeFieldAt v) = ∑ γ, A v.2 γ • planeFieldAt (v.1, γ) := by
  simp only [printedColorMap, planeFieldAt, Finsupp.linearCombination_single, one_smul]

private theorem remainderWeight_colorMap (m : ℕ) (u : Fin (2 * (m + 1)) → Leg)
    (γ : Fin (2 * (m + 1)) → Fin 4) (j : Fin (secondRemainderTermCount m)) :
    secondRemainderTermWeight m (fun i => ((u i).1, γ i)) j =
      secondRemainderTermWeight m u j := by
  rcases m with _ | _ | m
  · exact Fin.cases rfl (fun _ => rfl) j
  · exact Fin.cases rfl (fun _ => rfl) j
  · rfl

private theorem remainderWord_colorMap (m : ℕ) (u : Fin (2 * (m + 1)) → Leg)
    (γ : Fin (2 * (m + 1)) → Fin 4) (j : Fin (secondRemainderTermCount m))
    (i : Fin (2 * (m + 1))) :
    secondRemainderTermWord m (fun i => ((u i).1, γ i)) j i =
      ((secondRemainderTermWord m u j i).1, γ i) := by
  rcases m with _ | _ | m
  · refine Fin.cases rfl (fun k => ?_) j
    fin_cases i <;> rfl
  · exact Fin.cases rfl (fun _ => rfl) j
  · rfl

private theorem remainderMultilinear_colorMap (m : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ)
    (A : Fin (2 * (m + 1)) → Fin 4 → Fin 4 → ℂ) :
    (remainderMultilinear m R).compLinearMap (fun i => printedColorMap (A i)) =
      remainderMultilinear m (R.compLinearMap (fun i => printedColorMap (A i))) := by
  classical
  apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
  intro u
  let f (i : Fin (2 * (m + 1))) := printedColorMap (A i)
  let T := remainderMultilinear m R
  change T (fun i => f i (planeFieldAt (u i))) =
    remainderMultilinear m (R.compLinearMap f) (fun i => planeFieldAt (u i))
  simp only [f, printedColorMap_at, T, (remainderMultilinear m R).map_sum,
    (remainderMultilinear m R).map_smul_univ, remainderMultilinear_at, smul_eq_mul,
    remainderWeight_colorMap, remainderWord_colorMap, MultilinearMap.compLinearMap_apply,
    R.map_sum, R.map_smul_univ, secondRemainderTermWord_color]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => by ring

/-- Preparation commutes with independent, spatially constant color maps on
the ordered slots. The six two-leg stencil terms and the two signed four-leg
terms use color-independent coefficients. Higher degrees only rescale. -/
theorem prepareWord_colorMap_response (z : ℝ) {d : ℕ} (M : PlaneGroupedMonomial d)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (A : Fin (2 * (d + 1)) → Fin 4 → Fin 4 → ℂ) :
    (prepareWord z ⟨d, ⟨M.weight, fun i => printedColorMap (A i) (M.field i)⟩⟩).response d R =
      (prepareWord z ⟨d, M⟩).response d
        (R.compLinearMap (fun i => printedColorMap (A i))) := by
  rw [prepareWord_response_eq_remainderMultilinear, prepareWord_response_eq_remainderMultilinear]
  congr 1
  exact congrArg (fun T => T M.field) (remainderMultilinear_colorMap d R A)

/-- If a color projection annihilates one incoming slot, an ordered test
with that projection is zero even after the printed remainder. -/
theorem prepareWord_colorMap_response_eq_zero_of_slot (z : ℝ) {d : ℕ}
    (M : PlaneGroupedMonomial d)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (A : Fin (2 * (d + 1)) → Fin 4 → Fin 4 → ℂ)
    (i : Fin (2 * (d + 1))) (hi : printedColorMap (A i) (M.field i) = 0) :
    (prepareWord z ⟨d, M⟩).response d
      (R.compLinearMap (fun i => printedColorMap (A i))) = 0 := by
  rw [← prepareWord_colorMap_response, prepareWord_response_eq_remainderMultilinear]
  rw [(remainderMultilinear d R).map_coord_zero i hi, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
