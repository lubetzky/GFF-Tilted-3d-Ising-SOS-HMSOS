-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedHigherOrders
import all TiltedIsing.Impl.RG.FiniteWindowStagedBaseCumulant
import TiltedIsing.Impl.RG.FiniteWindowStagedClusterEnvelope
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple
import all TiltedIsing.Impl.RG.FiniteWindowStagedMixedSlot
import TiltedIsing.Impl.Reference.ReceivingParity

/-! # Connected direction derivatives with prescribed shell covariance -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped Topology BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem normalizedStep_coord_eq_tsum (w : Window)
    (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ) (a : PreparedCoords w)
    (ha : a ∅ = 0)
    (hsum : ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)),
      Summable fun n => ‖stagedCumulantTestWithCovariance w C U n (fun _ => a)‖)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hS : S.Nonempty) :
    (basis _).coord S (logNormalized (integrate C (packet9ShellOfCoordinates a))) =
      ∑' n, stagedCumulantTestWithCovariance w C S n (fun _ => a) := by
  classical
  have hX : scalarPart (substitute (packet9ShellOfCoordinates a)) = 0 := by
    rw [scalarPart_substitute]
    exact (stagedShell_coord w a ∅).trans ha
  have hsum' : ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)),
      Summable fun n => ‖(basis _).coord U (stepLogCoefficient C
        (substitute (packet9ShellOfCoordinates a)) n)‖ := fun U => by
    simpa only [stagedCumulantTestWithCovariance_diag] using hsum U
  obtain ⟨_, hlog⟩ := partialWick_expTrunc_of_summable C hX hsum'
  unfold integrate
  rw [hlog, map_sub, coord_algebraMap_of_nonempty hS, sub_zero, coord_stepLogSum]
  simp_rw [stagedCumulantTestWithCovariance_diag]

private theorem normalizedStep_coord_hasSum_markedSubsets (w : Window)
    (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    (X Y : PreparedCoords w) (hX : X ∅ = 0) (hY : Y ∅ = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ u : ℕ → ℝ,
      Summable u ∧ ∀ (r : ℕ) (z : ℂ), ‖z‖ < ρ →
        ‖stagedCumulantTestWithCovariance w C U r (fun _ => X + z • Y)‖ ≤ u r)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hU : U.Nonempty) (k : ℕ) :
    HasSum (fun r => (k.factorial : ℂ) *
        ∑ S : Finset (Fin r) with S.card = k,
          stagedCumulantTestWithCovariance w C U r (S.piecewise (fun _ => Y) (fun _ => X)))
      (iteratedDeriv k (fun z : ℂ => (basis _).coord U
        (logNormalized (integrate C (packet9ShellOfCoordinates (X + z • Y))))) 0) := by
  classical
  let p (r : ℕ) (z : ℂ) := stagedCumulantTestWithCovariance w C U r (fun _ => X + z • Y)
  let B := Metric.ball (0 : ℂ) ρ
  let P (s : Finset ℕ) (z : ℂ) := ∑ r ∈ s, p r z
  let Q (z : ℂ) := ∑' r, p r z
  obtain ⟨u, hu, huB⟩ := hb U
  have hNormal : TendstoLocallyUniformlyOn P Q atTop B :=
    (tendstoUniformlyOn_tsum hu fun r z hz => huB r z (by simpa [B] using hz)).tendstoLocallyUniformlyOn
  have hPath (r n : ℕ) : ContDiff ℂ n (p r) := by
    dsimp only [p]
    simp_rw [stagedMultilinearPath_expand]
    exact ContDiff.sum fun S _ => (contDiff_id.pow S.card).mul contDiff_const
  have hSmooth (s : Finset ℕ) (n : ℕ) : ContDiff ℂ n (P s) :=
    ContDiff.sum fun r _ => hPath r n
  have hNormalDeriv (n : ℕ) :
      TendstoLocallyUniformlyOn (fun s => iteratedDeriv n (P s)) (iteratedDeriv n Q) atTop B := by
    induction n with
    | zero => simpa using hNormal
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (Eventually.of_forall fun s =>
        ((hSmooth s (n + 1)).differentiable_iteratedDeriv' n).differentiableOn)
        Metric.isOpen_ball
  have hSum : HasSum (fun r => iteratedDeriv k (p r) 0) (iteratedDeriv k Q 0) := by
    change Tendsto (fun s : Finset ℕ => ∑ r ∈ s, iteratedDeriv k (p r) 0) atTop _
    convert (hNormalDeriv k).tendsto_at (Metric.mem_ball_self hρ) using 1
    ext s
    exact (iteratedDeriv_fun_sum fun r _ =>
      (hPath r k).contDiffAt).symm
  have hEq : (fun z : ℂ => (basis _).coord U
      (logNormalized (integrate C (packet9ShellOfCoordinates (X + z • Y))))) =ᶠ[𝓝 0] Q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz
    have hz' : ‖z‖ < ρ := by simpa using hz
    have hsc : (X + z • Y) ∅ = 0 := by simp [hX, hY]
    apply normalizedStep_coord_eq_tsum w C _ hsc ?_ U hU
    intro S
    obtain ⟨uS, huS, hS⟩ := hb S
    exact huS.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => hS r z hz')
  rw [hEq.iteratedDeriv_eq k]
  convert hSum using 1
  funext r
  exact (stagedMultilinearTest_iteratedDeriv_path (stagedCumulantTestWithCovariance w C U r) X Y k).symm

private theorem normalizedStep_coord_hasSum_ordinaryOrder
    (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ) (X Y : PreparedCoords w)
    (hX : X ∈ PreparedTame w) (hY : Y ∈ PreparedTame w) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ u : ℕ → ℝ,
      Summable u ∧ ∀ (r : ℕ) (z : ℂ), ‖z‖ < ρ →
        ‖stagedCumulantTestWithCovariance w C U r (fun _ => X + z • Y)‖ ≤ u r)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hU : U.Nonempty) (k : ℕ) :
    HasSum (fun p => ((k + p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ *
        stagedCumulantTestWithCovariance w C U (k + p) (Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X)))
      (iteratedDeriv k (fun z : ℂ => (basis _).coord U
        (logNormalized (integrate C (packet9ShellOfCoordinates (X + z • Y))))) 0) := by
  classical
  let f (r : ℕ) := iteratedDeriv k
    (fun z : ℂ => stagedCumulantTestWithCovariance w C U r (fun _ => X + z • Y)) 0
  have hf : HasSum f (iteratedDeriv k (fun z : ℂ => (basis _).coord U
        (logNormalized (integrate C (packet9ShellOfCoordinates (X + z • Y))))) 0) := by
    simpa only [f, stagedMultilinearTest_iteratedDeriv_path] using
      normalizedStep_coord_hasSum_markedSubsets w C X Y
        (hX ∅ (Or.inl rfl)) (hY ∅ (Or.inl rfl)) hρ hb U hU k
  have hZero : (∑ i ∈ Finset.range k, f i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    dsimp only [f]
    rw [stagedMultilinearTest_iteratedDeriv_path]
    have hEmpty : (Finset.univ.filter (fun S : Finset (Fin i) => S.card = k)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro S _ hS
      have h := Finset.card_le_univ S
      simp only [Fintype.card_fin, hS] at h
      exact (not_le_of_gt (Finset.mem_range.mp hi)) h
    rw [hEmpty, Finset.sum_empty, mul_zero]
  have hTail := (hasSum_nat_add_iff' k).mpr hf
  rw [hZero, sub_zero] at hTail
  convert hTail using 1
  funext p
  rw [Nat.add_comm p k]
  exact (stagedCumulantTestWithCovariance_iteratedDeriv_path_pack w C U X Y hX hY k p).symm

/-- Absolute summability of the ordinary vacuum log at the prescribed
covariance supplies termwise differentiation of the normalized field log.
The connected derivative series is indexed by the number of ordinary input vertices. -/
theorem stagedNormalizedStep_coord_hasSum_ordinaryOrder_of_vacuumLog
    (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ) (X Y : PreparedCoords w)
    (hX : X ∈ PreparedTame w) (hY : Y ∈ PreparedTame w)
    (hVac : Summable (fun n => ‖scalarPart (stepLogCoefficient C
      (substitute (packet9ShellOfCoordinates X)) n)‖))
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hU : U.Nonempty) (k : ℕ) :
    HasSum (fun p => ((k + p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ *
      stagedCumulantTestWithCovariance w C U (k + p) (Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X)))
      (iteratedDeriv k (fun z : ℂ => (basis _).coord U
        (logNormalized (integrate C (packet9ShellOfCoordinates (X + z • Y))))) 0) := by
  let A := substitute (packet9ShellOfCoordinates X)
  let B := substitute (packet9ShellOfCoordinates Y)
  have hScalar (Z : PreparedCoords w) (hZ : Z ∈ PreparedTame w) :
      scalarPart (substitute (packet9ShellOfCoordinates Z)) = 0 := by
    rw [scalarPart_substitute]
    exact (stagedShell_coord w Z ∅).trans (hZ ∅ (Or.inl rfl))
  have hRep (z : ℂ) : substitute (packet9ShellOfCoordinates (X + z • Y)) = A + z • B := by
    change substitute (stagedShellLin w (X + z • Y)) = _
    rw [map_add, map_smul, map_add, map_smul]
    rfl
  have hEven (z : ℂ) : parityMap _ (splitAlg (A + z • B)) = splitAlg (A + z • B) := by
    rw [← hRep]
    have h := stagedShell_even_of_odd_coord_zero (packet9ShellOfCoordinates (X + z • Y)) (by
      intro S hS
      rw [stagedShell_coord, Pi.add_apply, Pi.smul_apply, hX S (Or.inr hS), hY S (Or.inr hS)]
      simp)
    unfold Packet9ReferenceEven at h
    unfold splitAlg substitute
    rw [Packet7R1.parityMap_exteriorMap, Packet7R1.parityMap_exteriorMap, h]
  obtain ⟨ρ, hρ, hMajorant⟩ := stagedStepLog_summableBound_of_vacuumLog C A B
    (hScalar X hX) (hScalar Y hY) hEven hVac
  refine normalizedStep_coord_hasSum_ordinaryOrder w C X Y hX hY hρ (fun S => ?_) U hU k
  obtain ⟨u, hu, hBound⟩ := hMajorant S
  exact ⟨u, hu, fun r z hz => by
    rw [stagedCumulantTestWithCovariance_diag, hRep]
    exact hBound r z hz⟩

/-- The absolutely priced marked orders bound the directional derivative
of the normalized field log after division at the prescribed outgoing ratio. -/
theorem stagedNormalizedStep_diagonal_bound_of_orderMass
    (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    (d : ℂ) (j : ℕ) (H : ℝ) (X Y : PreparedCoords w)
    (hX : X ∈ PreparedTame w) (hY : Y ∈ PreparedTame w)
    (hVac : Summable (fun n => ‖scalarPart (stepLogCoefficient C
      (substitute (packet9ShellOfCoordinates X)) n)‖))
    (k : ℕ) (M : ℕ → ℝ) (hM : Summable M) (hM₀ : ∀ p, 0 ≤ M p) :
    let v (p : ℕ) (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
      ((k + p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ *
        stagedCumulantTestWithCovariance w C U (k + p)
          (Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X))
    let D : PreparedCoords w := fun U => iteratedDeriv k (fun z : ℂ => (basis _).coord U
      (logNormalized (integrate C (packet9ShellOfCoordinates (X + z • Y))))) 0
    (∀ p, stagedNuExt w H (j + 1) (stagedLowModeProjection w (stagedFieldDivision w d (v p))) ≤
      ENNReal.ofReal (M p)) →
    stagedSeminormOf w H (j + 1) (stagedFieldDivision w d D) ≤ ∑' p, M p := by
  classical
  intro v D hOrder
  let out := stagedLowModeProjection w
  let div := stagedFieldDivision w d
  have hSum : HasSum (fun p => out (div (v p))) (out (div D)) := by
    refine Pi.hasSum.mpr fun U => ?_
    change HasSum (fun p => stagedLowModeProjection w (stagedFieldDivision w d (v p)) U)
      (stagedLowModeProjection w (stagedFieldDivision w d D) U)
    simp only [stagedFieldDivision_projection_coord]
    by_cases hU : stagedLowModeMask w U
    · simp only [hU, ite_true]
      exact (stagedNormalizedStep_coord_hasSum_ordinaryOrder_of_vacuumLog w C
        X Y hX hY hVac U hU.1 k).mul_left _
    · simp only [hU, ite_false]
      exact hasSum_zero
  let ν (a : PreparedCoords w) := stagedNuExt w H (j + 1) (out a)
  have hG := gauge_tsum_le ν (by simp [ν, out, stagedNuExt_zero])
    (stagedNuProj_add_le w H (j + 1))
    (fun z a => by
      simp only [ν, map_smul]
      exact stagedNuExt_smul_le w H (j + 1) z _)
    (fun a => packet9StagedHfin H w (j + 1) _) hSum
  have h : stagedNuExt w H (j + 1) (out (div D)) ≤ ENNReal.ofReal (∑' p, M p) := by
    simp only [ν, out, stagedLowModeProjection_idem] at hG
    rw [ENNReal.ofReal_tsum_of_nonneg hM₀ hM]
    exact hG.trans (ENNReal.tsum_le_tsum hOrder)
  rw [stagedSeminormOf_apply]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
    (ENNReal.toReal_ofReal (tsum_nonneg hM₀)).le

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
