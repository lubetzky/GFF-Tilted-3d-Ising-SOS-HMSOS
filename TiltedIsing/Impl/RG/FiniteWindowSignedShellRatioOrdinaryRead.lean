-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCutRead
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCumulant
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioCostLimit
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioMarkedSeries
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinarySupport
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import all TiltedIsing.Impl.RG.FiniteWindowStagedVacuumCap

/-! # The ordinary staged cumulant at a prescribed ratio -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun

/-- At a conserving receiving coordinate, the staged ordinary cumulant is
the sum of the Haar-restored cut measures at the prescribed ratio.
The input scalar coefficients are included in the ordinary measures. -/
theorem stagedOrdinaryCumulant_coord_eq_retainedCuts_atPrescribedRatio
    (w : Window) (z : ℂ) (j : ℕ) {r : ℕ}
    (tt : Fin (r+1) → StagedTerm w)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c / 2 * w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let f := fun i => (tt i).f
    let β := fun i => (tt i).β
    let dirs := fun i => (tt i).dirs
    let U := fun i => (tt i).coeff • (tt i).kernel
    let G := selectedTorusGeometryAtRatio w.D z j w.L
    let Valid := {S : ∀ i, Finset (Fin (f i)) //
      0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S}
    let K (S : Valid) := nativePositionRetainedSubsetOfSlots (fun i => (tt i).even_f) β S
    let ν (S : Valid) := (K S).coefficient G 0 dirs
      (Fin.elim0 : Fin 0 → Σ i : Fin (r+1), Fin 0) U (fun _ => 1) ((r+1 : ℂ)⁻¹)
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
    (∑ S, (basis _).coord u (finiteWindowTransferWord w (K S).colors
      ((K S).directions dirs) (Fin.elim0 : Fin 0 → ℤ × ℤ) (ν S))) =
      stagedCumulantTestWithCovariance w (stagedShellCov w j z) u (r+1)
        (fun i => (tt i).ordinaryValue) := by
  classical
  intro c T f β dirs U G Valid K ν hNeutral
  let hT : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : Fact (0 < stagedTorus w) := hT
  let (i : Fin (r+1)) : IsFiniteMeasure (U i).variation := by
    let : IsFiniteMeasure (tt i).kernel.variation := (tt i).finite_variation
    change IsFiniteMeasure ((tt i).coeff • (tt i).kernel).variation
    rw [VectorMeasure.variation_smul]
    infer_instance
  have h := auxiliaryOrdinaryTuple_coord_eq_retainedCuts_atRatio w z j
    (fun i => (tt i).even_f) β dirs U u hu hNeutral
  have hWord (i : Fin (r+1)) :
      nativeSuccessorPairedJetWord c w.L T (stagedFieldUnit w) (β i) (dirs i) (U i) =
        packet9ShellOfCoordinates (tt i).ordinaryValue := by
    rw [nativeSuccessorPairedJetWord_ordinary]
    exact ordinaryPairedJetWord_coeff_measure w (tt i)
  change (∑ S, (basis _).coord u (finiteWindowTransferWord w (K S).colors
      ((K S).directions dirs) (Fin.elim0 : Fin 0 → ℤ × ℤ) (ν S))) =
    ((r+1).factorial : ℂ)⁻¹ * (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal (stagedShellCov w j z)) (fun i => splitAlg (substitute
        (nativeSuccessorPairedJetWord c w.L T (stagedFieldUnit w) (β i) (dirs i) (U i)))))) at h
  simp_rw [hWord] at h
  exact h.trans (stagedCumulantTestWithCovariance_apply w (stagedShellCov w j z) u (r+1)
    (fun i => (tt i).ordinaryValue)).symm

/-- Summing signed ordinary coordinates costs at most the sum of their
presentation costs when this sum is finite. -/
theorem stagedOrdinaryNuExt_le_of_hasSum (w : Window)
    (H κ : ℝ) (j : ℕ) {ι : Type*} (v : ι → PreparedCoords w) (x : PreparedCoords w)
    (hSum : HasSum v x) (hMass : (∑' i, stagedOrdinaryNuExt w H κ j (v i)) < ⊤) :
    stagedOrdinaryNuExt w H κ j x ≤ ∑' i, stagedOrdinaryNuExt w H κ j (v i) := by
  classical
  apply stagedOrdinaryNuExt_le_of_tendsto w H κ j hMass hSum
  refine .of_forall fun s => ?_
  refine le_trans ?_ (ENNReal.sum_le_tsum s)
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact stagedOrdinaryNuExt_le w H κ j [] (by simp [stagedOrdinaryListValue])
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (stagedOrdinaryNuExt_add_le w H κ j _ _).trans (add_le_add le_rfl ih)

/-- Absolute prices for the signed conserving cuts bound the normalized
field log after division. Translation invariance and field support fill
the coordinates excluded from the signed cut read. -/
theorem stagedNormalizedStep_ordinaryCost_le_of_conservingOrderMass (w : Window)
    (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ) (d : ℂ) (j : ℕ) (H κ : ℝ)
    (X : PreparedCoords w) (hX : X ∈ PreparedTame w)
    (hCost : stagedOrdinaryNuExt w H κ j X < ⊤)
    (hVac : Summable (fun n => ‖scalarPart (stepLogCoefficient C
      (substitute (packet9ShellOfCoordinates X)) n)‖))
    (hNonzero : scalarPart (integrate C (packet9ShellOfCoordinates X)) ≠ 0)
    (v : ℕ → PreparedCoords w) (M : ℕ → ℝ) (hM : Summable M) (hM₀ : ∀ p, 0 ≤ M p) :
    let c := packet7InitialRadius w.D
    let T := stagedTorus w
    let Y : PreparedCoords w := fun U => (basis _).coord U
      (logNormalized (integrate C (packet9ShellOfCoordinates X)))
    let good (U : Finset (Fin (4 * irDim c w.L))) := U.Nonempty ∧ (∀ l ∈ U, InPhiBlock l) ∧
      ∀ x, (∏ l ∈ U, nativeCenteredRetainedTranslation c w.L T x l) = 1
    (∀ p U, v p U ≠ 0 → good U) →
    (∀ p U, good U → v p U = stagedCumulantTestWithCovariance w C U p (fun _ => X)) →
    (∀ p, stagedOrdinaryNuExt w H κ (j+1) (stagedFieldDivision w d (v p)) ≤ ENNReal.ofReal (M p)) →
    stagedOrdinaryNuExt w H κ (j+1) (stagedFieldDivision w d Y) ≤ ENNReal.ofReal (∑' p, M p) := by
  classical
  intro c T Y good hSupport hRead hOrder
  have hY := stagedNormalizedStep_consSupported_of_ordinaryCost w C H κ j X hCost
  have hCompatible (U) (h : Y U ≠ 0) : good U := by
    refine ⟨?_, hY U h⟩
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at h
    apply h
    exact scalarPart_logNormalized hNonzero
  have hSum : HasSum (fun p => stagedFieldDivision w d (v p)) (stagedFieldDivision w d Y) := by
    refine Pi.hasSum.mpr fun U => ?_
    simp only [stagedFieldDivision_apply]
    apply HasSum.mul_left
    by_cases hU : good U
    · simp_rw [hRead _ U hU]
      have hZero : (0 : PreparedCoords w) ∈ PreparedTame w := fun _ _ => rfl
      have h := stagedNormalizedStep_coord_hasSum_ordinaryOrder_of_vacuumLog
        w C X 0 hX hZero hVac U hU.1 0
      have hFun (p : ℕ) :
          Fin.append (fun _ : Fin 0 => (0 : PreparedCoords w)) (fun _ : Fin p => X) =
            (fun _ => X) := by
        funext l
        exact Fin.addCases (fun i => i.elim0) (fun i => Fin.append_right _ _ i) l
      have hFactorial (p : ℕ) : (p.factorial : ℂ) * (p.factorial : ℂ)⁻¹ = 1 :=
        mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero p)
      simp only [hFun, stagedCumulantTestWithCovariance_diag, Nat.zero_add, hFactorial,
        one_mul, iteratedDeriv_zero, smul_zero, add_zero] at h
      simpa only [Y, stagedCumulantTestWithCovariance_diag] using h
    · have hVan (p : ℕ) : v p U = 0 := not_ne_iff.mp (fun h => hU (hSupport p U h))
      have hYVan : Y U = 0 := not_ne_iff.mp (fun h => hU (hCompatible U h))
      simp only [hVan, hYVan, hasSum_zero]
  have hCosts : (∑' p, stagedOrdinaryNuExt w H κ (j+1) (stagedFieldDivision w d (v p))) ≤
      ENNReal.ofReal (∑' p, M p) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hM₀ hM]
    exact ENNReal.tsum_le_tsum hOrder
  exact (stagedOrdinaryNuExt_le_of_hasSum w H κ (j+1) _ _ hSum
    (hCosts.trans_lt ENNReal.ofReal_lt_top)).trans hCosts

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
