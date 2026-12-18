-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledShift
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import TiltedIsing.Impl.RG.JetKernelLocalBound
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Active readout of the one-shell representative change -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped ENNReal

private theorem shellReadout_distance_comm (p q : ℝ × ℝ) :
    momentumTorusDistance p q = momentumTorusDistance q p := by
  unfold momentumTorusDistance
  congr 1
  ext r
  change (∃ m n : ℤ, r = _) ↔ (∃ m n : ℤ, r = _)
  constructor <;> rintro ⟨m, n, rfl⟩ <;> refine ⟨-m, -n, ?_⟩ <;>
    simp only [momentumNorm, Int.cast_neg] <;>
    congr 1 <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- The normalized one-shell bulk output can be replaced by its
trimmed representative with its own local jet restored. The
difference reads as zero on the actual outgoing grid ball. The
standing adapted-chart hypotheses provide the radius and separation
used in the readout (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
Finiteness here is for this one output, in the outgoing shell norm. -/
theorem lastMode_sampledShell_shift_on_outgoingGrid_of_finiteOutput
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (W : RenormalizedQuasiparticleInteraction)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (g : SourceRGNormalizedShells) (V : JetKernel D.shell.p) (ζ : ℂ)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let k := j + 1
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let U := (sourceRGGaussianStep D g j V).normalize ζ
    ∀ (hU : U.FiniteAt κ ρ s) (htrim : (U.trim D.shell k).FiniteAt κ ρ s),
    let phase (a : Fin 4) : AddChar Γ ℂ :=
      ((if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹ else
        τ (infraredLabelFlavor a))).compAddMonoidHom Γ.subtype
    let hphase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (γ : Γ) :
        ‖phase (a i.succ).1 γ‖ = 1 := by
      dsimp only [phase, AddChar.compAddMonoidHom_apply]
      split_ifs
      · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
      · exact hτ _ _
    let loc := JetKernel.localize D.shell.p s (U.localReadout s)
    let chart (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ s) :=
      K.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
        hphase κ ρ s hκ.le hρ hs hK
    let shift := chart loc (JetKernel.localize_finiteAt _ _ _ _ _) +
      chart (U.trim D.shell k) htrim - chart U hU
    let active := finiteVolumeAdaptedActiveModes D k
      (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
    WitnessGridChartBalanced shift ∧
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
        (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ s shift) = 0 := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  intro k s hs U hU htrim phase hphase loc chart shift active
  let R := jetEnlargedSamplingRadius D k
  let physical : RenormalizedQuasiparticleInteraction :=
    { lattice := W.lattice
      balanced := W.balanced
      fermiPoint := D.shell.p
      radius := R
      radius_pos := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k).1
      separated := by
        intro ω ω' hne
        fin_cases ω <;> fin_cases ω'
        · exact (hne rfl).elim
        · exact jetEnlargedSamplingRadius_separated D k
        · rw [shellReadout_distance_comm]
          exact jetEnlargedSamplingRadius_separated D k
        · exact (hne rfl).elim }
  have hball (q : ℝ × ℝ) (hq : momentumNorm (D.A q) ≤ 2 * infraredScale D.shell k) :
      momentumNorm q ≤ physical.radius := by
    have hmem : (⟨q.1, q.2⟩ : ℂ) ∈ jetAdaptedLowRegion D k := hq
    have h := jetAdaptedLowRegion_subset_enlargedBall D k hmem
    rw [Metric.mem_closedBall, dist_zero_right, ← jetKernelOneStep_momentumNorm] at h
    exact h
  have hrem : (sourceRGRemainder s U).FiniteAt κ ρ s :=
    hU.add ((JetKernel.localize_finiteAt _ _ _ _ _).smul (-1)) hs.le
  exact lastMode_sampledTrim_shift_on_cutoff Γ D k physical rfl τ hτ grid hball le_rfl
    hκ hρ hs (JetKernel.LowEquivalent.refl R U) hU hU hrem htrim

set_option backward.isDefEq.respectTransparency false in
/-- The estimate provides the finite trimmed remainder for the
one-shell outgoing shift, from the same sampled flow that provides the
incoming chart. Only the raw output of this particular shell needs a
separate finite norm, as supplied by the winding step
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_sampledFlow_shift_on_outgoingGrid_of_theoremOne
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants) (j J : ℕ) (hj : j ≤ J)
    (W : RenormalizedQuasiparticleInteraction)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V : JetKernel D.shell.p) (ε δ κ ρ : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hκC : κ ≤ C.κ) (hρC : ρ ≤ C.ρ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let G := sourceRGIntegration D g
    let k := j + 1
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let U := G.flowOutput D.shell H V j
    let I := G.irrelevantFlow D.shell H V k
    JetFlowTheorem1StatementWithSampling C (fun l => sourceRGShellPairing D (g l))
      D.shell H V J ε δ →
    ∀ hU : U.FiniteAt κ ρ s,
    let phase (a : Fin 4) : AddChar Γ ℂ :=
      ((if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹ else
        τ (infraredLabelFlavor a))).compAddMonoidHom Γ.subtype
    let hphase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (γ : Γ) :
        ‖phase (a i.succ).1 γ‖ = 1 := by
      dsimp only [phase, AddChar.compAddMonoidHom_apply]
      split_ifs
      · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
      · exact hτ _ _
    let loc := JetKernel.localize D.shell.p s (U.localReadout s)
    let chart (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ s) :=
      K.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
        hphase κ ρ s hκ.le hρ hs hK
    let active := finiteVolumeAdaptedActiveModes D k
      (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
    ∃ hI : I.FiniteAt κ ρ s,
      let shift := chart loc (JetKernel.localize_finiteAt _ _ _ _ _) +
        chart I hI - chart U hU
      WitnessGridChartBalanced shift ∧
        ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
          (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ s shift) = 0 := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  intro G k s hs U I hflow hU phase hphase loc chart active
  have hfin : I.FiniteAt C.κ C.ρ s := (hflow.1 k (Nat.succ_le_succ hj)).trans_lt
    ENNReal.ofReal_lt_top
  have hdegree : I.normAt C.κ ρ s ≤ I.normAt C.κ C.ρ s := by
    unfold JetKernel.normAt
    refine ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_right ?_ bot_le
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hρC _) (Real.rpow_nonneg hs.le _)
  have hI : I.FiniteAt κ ρ s :=
    ((I.normAt_le_of_spatialWeight_le hs.le hκC).trans hdegree).trans_lt hfin
  refine ⟨hI, ?_⟩
  exact lastMode_sampledShell_shift_on_outgoingGrid_of_finiteOutput Γ D j W τ hτ grid
    g (G.flowInput D.shell H V j) (H.normalization j) κ ρ hκ hρ hU hI

end TiltedIsing.Impl.Transfer
