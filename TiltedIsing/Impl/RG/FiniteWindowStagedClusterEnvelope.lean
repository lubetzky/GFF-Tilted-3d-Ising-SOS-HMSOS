-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedVacuumPerturb
public import TiltedIsing.Impl.RG.FiniteWindowStagedTaylorMarked
import all TiltedIsing.Impl.RG.FiniteWindowStagedTaylorMarked
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import TiltedIsing.Impl.RG.FiniteWindowStagedClusterCauchy

/-! # A Gaussian connected-order envelope on a direction disc -/

public section

open PowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TwoBlock Packet7R1
open TiltedIsing.Impl.Grassmann

attribute [local instance] stagedMomentFinite stagedMomentNormed stagedMomentScalarTower
  stagedMomentAlgebra stagedMomentBoundedSMul stagedMomentTopAdd stagedMomentComplete

local instance stagedEnvelopeTopRing (m : ℕ) : IsTopologicalRing (Alg m) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Alg m) inferInstance

local instance stagedEnvelopeTopSMul (m : ℕ) : ContinuousSMul ℂ (Alg m) :=
  IsBoundedSMul.continuousSMul

private theorem stagedGaussianMarkedQuotient_continuousOn {m : ℕ} (C : Fin m → ℂ)
    (X Y : Alg m) (K : Set (ℂ × ℂ))
    (hVac : ∀ p ∈ K, scalarPart (partialWick C (expTrunc (p.1 • (X + p.2 • Y)))) ≠ 0) :
    ContinuousOn (fun p : ℂ × ℂ =>
      stagedGaussianMarkedQuotient C (X + p.2 • Y) (X + p.2 • Y) p.1) K := by
  let A (p : ℂ × ℂ) := X + p.2 • Y
  let E (p : ℂ × ℂ) := expTrunc (p.1 • A p)
  let W (p : ℂ × ℂ) := partialWick C (E p)
  let Z (p : ℂ × ℂ) := scalarPart (W p)
  have hA : Continuous A := by dsimp only [A]; fun_prop
  have hE : Continuous E := by unfold E expTrunc; fun_prop
  have hWick : Continuous (partialWick C) := (partialWick C).continuous_of_finiteDimensional
  have hW : Continuous W := hWick.comp hE
  have hZ : Continuous Z := (scalarPart (m := m)).continuous_of_finiteDimensional.comp hW
  have hI : ContinuousOn (fun p => (Z p)⁻¹) K := hZ.continuousOn.inv₀ hVac
  have hBody : ContinuousOn (fun p => 1 - (Z p)⁻¹ • W p) K :=
    continuousOn_const.sub (hI.smul hW.continuousOn)
  have hM : Continuous (fun p => partialWick C (E p * A p)) := hWick.comp (hE.mul hA)
  change ContinuousOn (fun p => ((Z p)⁻¹ •
    ∑ r ∈ Finset.range (4 * m + 1), (1 - (Z p)⁻¹ • W p)^r) *
      partialWick C (E p * A p)) K
  exact (hI.smul (continuousOn_finsetSum _ fun r _ => hBody.pow r)).mul hM.continuousOn

private theorem stagedStepLog_summableBound_of_taylor {m : ℕ}
    (C : Fin m → ℂ) (X Y : Alg m) (hX : scalarPart X = 0)
    (hEven : ∀ s : ℂ, parityMap _ (splitAlg (X + s • Y)) = splitAlg (X + s • Y))
    (hVac : Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖))
    (hTaylor : ∀ (U : Finset (Fin (4 * m))) (n : ℕ) (s : ℂ),
      let A := X + s • Y
      iteratedDeriv n (fun z => (basis m).coord U (stagedGaussianMarkedQuotient C A A z)) 0 =
        (n.factorial : ℂ) * (basis m).coord U (coeff n (markedStepLogSeries (partialWick C) A A))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ U : Finset (Fin (4 * m)), ∃ u : ℕ → ℝ, Summable u ∧
      ∀ (n : ℕ) (s : ℂ), ‖s‖ < ρ → ‖(basis m).coord U (stepLogCoefficient C (X + s • Y) n)‖ ≤ u n := by
  obtain ⟨R, ρ, hR, hρ, hNZ⟩ := stagedGaussianVacuum_exists_largerDisc_of_vacuumLog C X Y hX
    (by simpa only [zero_smul, add_zero] using hEven 0) hVac
  refine ⟨ρ / 2, by positivity, fun U => ?_⟩
  let B := ((basis m).coord U).toContinuousLinearMap
  let F (p : ℂ × ℂ) := B (stagedGaussianMarkedQuotient C (X + p.2 • Y) (X + p.2 • Y) p.1)
  let K := Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) (ρ / 2)
  have hCont : ContinuousOn F K := B.continuous.comp_continuousOn
    (stagedGaussianMarkedQuotient_continuousOn C X Y K (by
      intro p hp
      have hs : ‖p.2‖ ≤ ρ / 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2
      exact hNZ p.1 p.2 (by simpa only [Metric.mem_closedBall, dist_zero_right] using hp.1)
        (hs.trans_lt (half_lt_self hρ))))
  have hDiff (s : ℂ) (hs : ‖s‖ < ρ / 2) :
      DiffContOnCl ℂ (fun z => F (z, s)) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hz' := closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hz
    let A := X + s • Y
    have hn : scalarPart (partialWick C (expTrunc (z • A))) ≠ 0 :=
      hNZ z s (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz')
        (hs.trans (half_lt_self hρ))
    have hQ := stagedGaussianMarkedQuotient_analyticAt C A A z hn
    change DifferentiableWithinAt ℂ (B ∘ stagedGaussianMarkedQuotient C A A) _ z
    exact ((B.analyticAt _).comp hQ).differentiableAt.differentiableWithinAt
  obtain ⟨v, hv, hvBound⟩ := stagedLogCoefficients_summableBound_of_taylor hR (half_pos hρ)
    F hCont hDiff
    (fun n s => let A := X + s • Y; B (coeff n (markedStepLogSeries (partialWick C) A A)))
    (fun n s _ => hTaylor U n s)
  let u : ℕ → ℝ := fun | 0 => 0 | n + 1 => v n
  refine ⟨u, (summable_nat_add_iff 1).mp hv, ?_⟩
  intro n s hs
  cases n with
  | zero => simp [stepLogCoefficient, firstSourceOrdinaryLogCoefficient, u]
  | succ n =>
    rw [coeff_markedStepLogSeries_self m C (X + s • Y) (hEven s), map_smul, norm_smul]
    apply le_trans _ (hvBound n s hs)
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)

/-- Absolute vacuum-log summability at the base supplies a connected-order
majorant for every coordinate, on one common disc of direction amplitudes. -/
theorem stagedStepLog_summableBound_of_vacuumLog {m : ℕ}
    (C : Fin m → ℂ) (X Y : Alg m) (hX : scalarPart X = 0) (hY : scalarPart Y = 0)
    (hEven : ∀ s : ℂ, parityMap _ (splitAlg (X + s • Y)) = splitAlg (X + s • Y))
    (hVac : Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ U : Finset (Fin (4 * m)), ∃ u : ℕ → ℝ, Summable u ∧
      ∀ (n : ℕ) (s : ℂ), ‖s‖ < ρ → ‖(basis m).coord U (stepLogCoefficient C (X + s • Y) n)‖ ≤ u n := by
  apply stagedStepLog_summableBound_of_taylor C X Y hX hEven hVac
  intro U n s A
  let B := ((basis m).coord U).toContinuousLinearMap
  let Q := stagedGaussianMarkedQuotient C A A
  have hA : scalarPart A = 0 := by simp only [A, map_add, map_smul, hX, hY, smul_zero, add_zero]
  have hNZ : scalarPart (partialWick C (expTrunc ((0 : ℂ) • A))) ≠ 0 := by
    simp [expTrunc_zero, partialWick_one, scalarPart_one]
  have hDiff : ContDiffAt ℂ n Q 0 :=
    (stagedGaussianMarkedQuotient_analyticAt C A A 0 hNZ).contDiffAt
  have h := B.iteratedFDeriv_comp_left hDiff (i := n) le_rfl
  have hB : iteratedDeriv n (B ∘ Q) 0 = B (iteratedDeriv n Q 0) :=
    congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ) ℂ =>
      M (fun _ => 1)) h
  change iteratedDeriv n (B ∘ Q) 0 = (n.factorial : ℂ) * B _
  rw [hB, stagedGaussianMarkedQuotient_taylor C A A hA n, map_smul, smul_eq_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
