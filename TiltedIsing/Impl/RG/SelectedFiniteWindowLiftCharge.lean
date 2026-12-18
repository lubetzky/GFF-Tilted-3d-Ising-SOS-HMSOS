-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLift
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import TiltedIsing.Impl.Reference.C3SeedChiralitySupport

/-! # Chirality balance of the signed finite-window lift -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference

/-- At positive total order the actual ordered density vanishes if a
retained chirality has unequal black and white multiplicities. The
finite-log expansion keeps the signed tree densities. -/
theorem finiteWindow_ordered_eq_zero_of_chiralityCharge
    {r q f : ℕ} [Nonempty (Fin (r+q))] (w : Window) (η : Fin q → Bool)
    (β : Fin f → Bool × Bool) (o : Slots f q) (ω : Bool)
    (hβ : (∑ i, if (β i).1 = ω then (if (β i).2 then (1 : ℤ) else -1) else 0) ≠ 0) :
    ordered w r η β o = 0 := by
  classical
  unfold ordered
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun s hs => ?_)
  let A := referenceUV_bareSelectedCoefficient w.L
    (referenceUV_gaussianTorusPotential w.L) η s o
  let b (i : Fin A.contractedPairs) := decide (A.blackChirality i = ω)
  let v (i : Fin A.contractedPairs) := decide (A.whiteChirality i = ω)
  have hCharge := packet7C3BareRetainedWord_chiralityCharge w.L
    (referenceUV_gaussianTorusPotential w.L) η s o ω
  dsimp only at hCharge
  rw [(Finset.mem_filter.mp hs).2] at hCharge
  have hCount : (∑ i, if b i then (1 : ℕ) else 0) ≠ ∑ i, if v i then (1 : ℕ) else 0 := by
    intro h
    apply hβ
    rw [hCharge]
    apply sub_eq_zero.mpr
    have hInt := congrArg (fun n : ℕ => (n : ℤ)) h.symm
    push_cast at hInt
    simpa only [b, v, decide_eq_true_eq] using hInt
  have hDensity : nativeWindowSelectionDensity w r η s o = 0 := by
    funext x
    let C : Matrix (Fin A.contractedPairs) (Fin A.contractedPairs) ℂ :=
      Matrix.of fun i k => if A.blackChirality i = A.whiteChirality k then
        nativeLine w (A.blackChirality i) (A.blackPosition x i - A.whitePosition x k) else 0
    have hC (i j : Fin A.contractedPairs) (hne : b i ≠ v j) : C i j = 0 := by
      have hContra : A.blackChirality i ≠ A.whiteChirality j :=
        fun h => hne (by simp only [b, v, h])
      simp only [C, Matrix.of_apply, ite_eq_right hContra]
    have hMarked := referenceUV_gaussianPartitionSeries_log_eq_markedTree
      A.occurrences id id (A.retainedProbes x) C A.evenWords A.monomial
    have hZero : gaussianMarkedTreeCoefficient A.occurrences id id (A.retainedProbes x) C
        A.monomial = 0 := by
      unfold gaussianMarkedTreeCoefficient
      exact Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun H _ =>
        packet7C3_markedDensity_eq_zero_of_fastChiralityImbalance A.occurrences
          (A.retainedProbes x) A.monomial S H C b v hC hCount
    simpa only [nativeWindowSelectionDensity, A, C, Fintype.card_fin, Pi.zero_apply]
      using hMarked.trans hZero
  change ((A.measure.withDensity (nativeWindowSelectionDensity w r η s o)
    (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor o ∘ A.positions)) = 0
  rw [hDensity, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]

/-- Pin changes, the image lift and exterior symmetrization all preserve
the chirality selection rule of the actual ordered coefficients. -/
theorem finiteWindowLift_plane_eq_zero_of_chiralityCharge
    {r q f : ℕ} [Nonempty (Fin (r+q))] (w : Window) (η : Fin q → Bool)
    (β : Fin f → Bool × Bool) (o : Slots f q) (ω : Bool)
    (hβ : (∑ i, if (β i).1 = ω then (if (β i).2 then (1 : ℤ) else -1) else 0) ≠ 0) :
    (lift w r η β o).plane = 0 := by
  classical
  have hPerm (p : Equiv.Perm (Fin f)) :
      (∑ i, if ((β ∘ p) i).1 = ω then (if ((β ∘ p) i).2 then (1 : ℤ) else -1) else 0) ≠ 0 :=
    (Equiv.sum_comp p (fun i => if (β i).1 = ω then (if (β i).2 then (1 : ℤ) else -1) else 0)).symm ▸ hβ
  simp only [lift, referenceUV_symmetrizeCoefficient,
    finiteWindow_ordered_eq_zero_of_chiralityCharge w _ _ _ ω (hPerm _),
    map_zero, VectorMeasure.withDensity_zero_vectorMeasure,
    VectorMeasure.map_zero, treeLift, Finset.sum_const_zero, smul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
