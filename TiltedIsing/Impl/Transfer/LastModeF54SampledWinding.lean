-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledTerminal
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledVacuumBound
import TiltedIsing.Impl.Transfer.LastModeMovingF54AbsorbedWinding
import Mathlib.Tactic

/-! # Quantitative winding bootstrap in the physical outgoing field units -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann
open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
/-- The finite winding estimate and vacuum series on prescribed sampled
shells. The Gram and degree reserves use one common shell budget, and the
physical counterterm is supplied in outgoing field units
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledF54Winding_of_shellComparison
    (H cstar : ℝ) (C : JetFlowConstants)
    (a c c' M₀ B : ℝ) (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c)
    (hM₀ : 0 ≤ M₀) (hB : 0 ≤ B):
    ∃ K E ε : ℝ, 0 < K ∧ 0 ≤ E ∧ 0 < ε ∧
    ∀ (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
      (ζ t : ℕ → ℂ) (δ : ℝ),
      (∀ j, ζ j ≠ 0) →
      LastModeSampledF54ShellBudget D g ζ H cstar C →
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
    ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
    ∀ (J : ℕ), cstar ≤ (T.scale : ℝ) * infraredScale D.shell J →
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s j := infraredScale D.shell j
    let κ := C.κ / 2
    let cGram := C.cΓ
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1) {d m : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
      (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
      (U₀ : FiniteVolumeJetChart Γ) (A sampled rawBulk : ℕ → FiniteVolumeJetChart Γ),
    (∀ j < J, WitnessGridChartBalanced (A j)) →
    let order j X r := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram
      hρ (hs j) (ζ j) X r
    let alt j := witnessGridChartAlternating Γ τ hτ κ C.ρ (s j / 2) hρ (half_pos (hs j))
    let shift j := sampled (j + 1) - rawBulk j
    let N : ℝ := T.scale
    let U := lastModeSampledChartHistory Γ d τ hτ g κ C.ρ s (fun _ => cGram) hρ hs ζ A shift U₀
    WitnessGridChartBalanced U₀ →
    (∀ j < J, WitnessGridChartBalanced (shift j)) →
    0 ≤ δ → δ ≤ ε →
    (∀ j ≤ J, a ≤ N * s j) →
    (∀ j < J, ‖sampled j + A j‖ ≤ M₀ * δ) → ‖sampled J‖ ≤ M₀ * δ →
    ‖U₀ - sampled 0‖ ≤ B * δ * Real.exp (-c * Real.sqrt (N * s 0)) →
    (∀ j < J, ‖alt j (∑' r, order j (sampled j + A j) r) - rawBulk j‖ ≤
      B * δ * Real.exp (-c * Real.sqrt (N * s (j + 1)))) →
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s j)
    let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
      t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let vac j r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (cov j) (f j) (read j (U j + A j)) r)
    ‖U J‖ ≤ K * δ ∧
    (∀ j ≤ J, WitnessGridChartBalanced (U j)) ∧
    (∀ j ≤ J, ‖U j - sampled j‖ ≤ E * δ * Real.exp (-c' * Real.sqrt (N * s j))) ∧
    (∀ j < J, (C.c₁ / C.cΓ) * ‖U j + A j‖ / 2 ≤ 1 / 32 ∧
      Summable (fun r => ‖order j (U j + A j) r‖) ∧
      Summable (fun r => ‖vac j r‖)) := by
  let Λ := C.c₁ / C.cΓ
  have hΛ : 0 < Λ := div_pos C.c₁_pos C.cΓ_pos
  obtain ⟨K, E, ε₀, hK, hE, hε₀, hterminal⟩ :=
    lastMode_sampledTerminalChart_le_of_shellComparison a c c' (C.κ / 2)
      C.cΓ Λ M₀ B ha hc' hcc' (half_pos C.κ_pos).le C.cΓ_pos hΛ hM₀ hB
  let ε₁ := (16 * (Λ * K))⁻¹
  have hε₁ : 0 < ε₁ := inv_pos.mpr (mul_pos (by norm_num) (mul_pos hΛ hK))
  refine ⟨K, E, min ε₀ ε₁, hK, hE, lt_min hε₀ hε₁, ?_⟩
  intro D g ζ t δ hz hbudget T hT θ hθ J hstop Γ τ s κ cGram hρ hs hτ d m grid site
    U₀ A sampled rawBulk hA
    order alt shift N U hU₀ hshift hδ hδsmall hscale hmass hmassJ hinit herror read cov f vac
  let Hq := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ))
  let gram j := finiteVolumeJetBBFUnitPairing Γ τ (g j) (s j) (cGram * s j)
  have hg (j : Fin J) := hbudget.2.2 T hT θ hθ J hstop j.val j.isLt.le
  choose L W hpair hL hW using fun j : Fin J => (hg j).2.2.2.2
  let L' (j : ℕ) : JetLeg × ((ℤ × ℤ) ⧸ Γ) → Hq := if hj : j < J then L ⟨j, hj⟩ else 0
  let W' (j : ℕ) : JetLeg × ((ℤ × ℤ) ⧸ Γ) → Hq := if hj : j < J then W ⟨j, hj⟩ else 0
  have hratio (j : ℕ) (_hj : j < J) : ζ j ≠ 0 := hz j
  have hreserve (j : ℕ) (_hj : j < J) :
      (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) +
        4 * ((5 / 4 : ℝ) * (Real.sqrt cGram / C.ρ)) ≤ 1 :=
    (hbudget.2.1 j).2.2
  have hpair' (j : ℕ) (hj : j < J) (l m) : gram j l m = ⟪L' j l, W' j m⟫_ℂ := by
    simpa only [L', W', dite_eq_left hj] using hpair ⟨j, hj⟩ l m
  have hL' (j : ℕ) (hj : j < J) (l) : ‖L' j l‖ ≤ 1 := by
    simpa only [L', dite_eq_left hj] using hL ⟨j, hj⟩ l
  have hW' (j : ℕ) (hj : j < J) (m) : ‖W' j m‖ ≤ 1 := by
    simpa only [W', dite_eq_left hj] using hW ⟨j, hj⟩ m
  have hline (j : ℕ) (hj : j < J) (l m) :
      (∑' x, ‖gram j (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ (s j) x) ≤ Λ / (s j) ^ 2 :=
    (hg ⟨j, hj⟩).2.2.2.1 l m
  have hat := hterminal Γ D.shell 0 N d τ hτ g C.ρ hρ ζ A sampled rawBulk U₀ J δ
    hδ (hδsmall.trans (min_le_left _ _))
  simp only [Nat.zero_add] at hat
  obtain ⟨hterm, hwind, horders⟩ := hat hscale hratio hreserve Hq L' W' hpair' hL' hW' hline
    hmass hmassJ hinit herror
  have hbal (j : ℕ) (hj : j ≤ J) : WitnessGridChartBalanced (U j) := by
    induction j with
    | zero => exact hU₀
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      exact (witnessGridChart_alternating_balanced Γ τ hτ κ C.ρ (s j / 2) hρ
        (half_pos (hs j)) _ (witnessGridChart_step_balanced Γ d τ (g j) κ C.ρ (s j)
          cGram hρ (hs j) (ζ j) (U j + A j) ((ih hj'.le).add (hA j hj'))
          (horders j hj').2.of_norm)).add (hshift j hj')
  have hε := hδsmall.trans (min_le_right _ _)
  have hball : 16 * (Λ * (K * δ)) ≤ 1 := by
    have hb : (16 * (Λ * K)) * δ ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (mul_pos (by norm_num) (mul_pos hΛ hK))).mp (by
        simpa only [ε₁, one_div] using hε)
    convert hb using 1
    ring
  have hseries (j : ℕ) (hj : j < J) :
      Λ * ‖U j + A j‖ / 2 ≤ 1 / 32 ∧
      Summable (fun r => ‖order j (U j + A j) r‖) ∧ Summable (fun r => ‖vac j r‖) := by
    have hnorm := mul_le_mul_of_nonneg_left (horders j hj).1 hΛ.le
    have hsmall : Λ * ‖U j + A j‖ ≤ 1 / 16 := by linarith only [hball, hnorm]
    refine ⟨by change Λ * ‖U j + A j‖ / 2 ≤ 1 / 32; linarith only [hsmall],
      (horders j hj).2, ?_⟩
    have hcarry : 0 ≤ (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) := by positivity
    have hreserveVac : 4 * ((5 / 4) * Real.sqrt cGram / C.ρ) ≤ 1 := by
      have hb := hreserve j hj
      rw [mul_div_assoc]
      linarith only [hb, hcarry]
    exact (lastMode_sampledVacuum_summable_of_chartBall Γ D.shell.p θ hθ (g j) κ C.ρ
      (s j) cGram Λ (half_pos C.κ_pos).le hρ (hs j) C.cΓ_pos
      hΛ.le hreserveVac (L' j) (W' j) grid site (t j • LinearMap.id) (U j + A j)
      (hsmall.trans (by norm_num)) ((hbal j hj.le).add (hA j hj))
      (hpair' j hj) (hL' j hj) (hW' j hj) (hline j hj)).1
  exact ⟨hterm, hbal, hwind, hseries⟩

end TiltedIsing.Impl.Transfer
