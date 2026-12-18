-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceSelectedRootMoment
import Mathlib.Tactic

/-! # The white selected line after a retained or residual black slot -/

public section

namespace TiltedIsing.Impl.RG

/-- A black move outside the selected lines leaves the selected white-line
difference unchanged. This applies when the black slot is retained or
when it belongs to the residual Gram minor. The white displacement itself
still changes the actual selected covariance (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistoryLineDifference_white_after_unselectedBlack
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {q r : ℕ} (h : ContractionHistory q r)
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (black : Option (Fin q))
    (x : ℤ × ℤ) (v : Fin r)
    (hblack : ∀ f, black ≠ some (jetKernelOneStepHistoryBlackEmbedding h f)) :
    let w := jetKernelOneStepHistoryWhiteEmbedding h
    let a' := sourceShellHistoryMoveSite a black x
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => g.value (a i) (d j)
    let C' : Matrix (Fin q) (Fin q) ℂ := fun i j => g.value (a' i) (d j)
    let M := C.updateCol (w v) (fun i => g.value (a i) ((d (w v)).1, x))
    let M' := C'.updateCol (w v) (fun i => g.value (a' i) ((d (w v)).1, x))
    sourceShellHistoryLineDifference h C' M' v = sourceShellHistoryLineDifference h C M v := by
  intro w a' C C' M M'
  let b := jetKernelOneStepHistoryBlackEmbedding h
  have ha (f : Fin r) : a' (b f) = a (b f) := by
    cases black with
    | none => rfl
    | some i =>
      have hi : b f ≠ i := fun he => hblack f (congrArg some he.symm)
      simp [a', sourceShellHistoryMoveSite, hi]
  have hC (f : Fin r) : C' (b f) (w f) = C (b f) (w f) := by
    dsimp only [C', C]
    rw [ha]
  have hM : M' (b v) (w v) = M (b v) (w v) := by
    simp only [M, M', Matrix.updateCol_apply, eq_self, ite_true, ha]
  unfold sourceShellHistoryLineDifference
  change ‖M' (b v) (w v) - C' (b v) (w v)‖ * _ =
    ‖M (b v) (w v) - C (b v) (w v)‖ * _
  rw [hC v, hM]
  congr 1
  exact Finset.prod_congr rfl fun f _ => congrArg norm (hC f)

end TiltedIsing.Impl.RG
