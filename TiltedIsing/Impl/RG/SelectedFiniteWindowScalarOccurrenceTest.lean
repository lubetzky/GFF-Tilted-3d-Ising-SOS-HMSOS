-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
import all TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import Mathlib.Tactic

/-! # Bounded covariance for finite-window scalar occurrences -/

public section

open MeasureTheory Set Metric

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock

/-- At a fixed physical period, the actual incoming ratio's finite
covariance is continuous in positions and takes its values in a
compact set of matrices. -/
theorem selectedTorusGeometryAtRatio_covariance_continuous_bounded
    (D : AdaptedInfraredCutoffData) (L : ℝ) (z : ℂ) (j : ℕ) {q : ℕ}
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) :
    let G := selectedTorusGeometryAtRatio D z j L
    let Cov (x : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) := G.covariance χ ψ x.1 x.2 d e
    Continuous Cov ∧ ∃ K : Set (Matrix (Fin q) (Fin q) ℂ), IsCompact K ∧ ∀ x, Cov x ∈ K := by
  classical
  intro G Cov
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s := c/2
  let T := s*L
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let X (i : Fin q) := nativeOrdinaryOccurrenceJet c L T a (χ i,true) ((d i).map E)
  let Y (i : Fin q) := nativeOrdinaryOccurrenceJet c L T a (ψ i,false) ((e i).map E)
  let C := P.shellCovariance c L j z
  have hEntry (x : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) (i k : Fin q) :
      Cov x i k = ∑ l, X i (x.1 i) (phiIdx l false) * C l * Y k (x.2 k) (phiIdx l true) := rfl
  have hX (i : Fin q) : Continuous (X i) := nativeOrdinaryOccurrenceJet_continuous _ _ _ _ _ _
  have hY (i : Fin q) : Continuous (Y i) := nativeOrdinaryOccurrenceJet_continuous _ _ _ _ _ _
  constructor
  · apply continuous_pi fun i => continuous_pi fun k => ?_
    simp_rw [hEntry]
    exact continuous_finsetSum _ fun l _ =>
      ((((continuous_apply _).comp ((hX i).comp ((continuous_apply i).comp continuous_fst))).mul
        continuous_const).mul
        ((continuous_apply _).comp ((hY k).comp ((continuous_apply k).comp continuous_snd))))
  · choose B hB using fun i : Fin q => nativeOrdinaryOccurrenceJet_norm_le c L T a
      (χ i,true) ((d i).map E)
    choose B' hB' using fun i : Fin q => nativeOrdinaryOccurrenceJet_norm_le c L T a
      (ψ i,false) ((e i).map E)
    let R (i k : Fin q) := ∑ l, B i * ‖C l‖ * B' k
    refine ⟨univ.pi (fun i => univ.pi (fun k => Metric.closedBall (0 : ℂ) (R i k))),
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall .., ?_⟩
    intro x
    refine mem_pi.mpr fun i _ => mem_pi.mpr fun k _ => mem_closedBall_zero_iff.mpr ?_
    rw [hEntry]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ _).trans (hB i (x.1 i))) (norm_nonneg _))
      ((norm_le_pi_norm _ _).trans (hB' k (x.2 k))) (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans (hB i 0)) (norm_nonneg _))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
