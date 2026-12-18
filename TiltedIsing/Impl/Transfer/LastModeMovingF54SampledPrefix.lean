-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54PhysicalPrefix
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledHistory
public import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import Mathlib.Tactic

/-! # Sampled chart factorization of the physical causal prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers

set_option backward.isDefEq.respectTransparency false in
/-- Run the sampled history on the actual unscaled causal shells, starting
with the bare annulus and using the outgoing-field kinetic correction on
every successor shell. This identifies the physical terminal moment and
the accumulated connected vacuum using the same sequence of chart inputs
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.causalTerminalMoment_eq_sampledPrefix_of_summable
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d m n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ : ℝ) (hρ : 0 < ρ) (cΓ : ℕ → ℝ) (hcΓ : ∀ j, 0 < cΓ j)
    (U₀ : FiniteVolumeJetChart Γ) (hU₀ : WitnessGridChartBalanced U₀)
    (shift : ℕ → FiniteVolumeJetChart Γ) (J : ℕ)
    (hshift : ∀ j ≤ J, WitnessGridChartBalanced (shift j))
    (X : Algebra d) (v : Fin d → ℂ)
    (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace n) :
    let D := M.infrared
    let Z := M.bulk.referenceNormalization
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    ∀ hτ : ∀ ν x, ‖τ ν x‖ = 1,
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let cut j i := adaptedInfraredCutoff D j (q i)
    let active j := Finset.univ.filter (fun i : Fin d => cut j i ≠ 0)
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    let s j := infraredScale D.shell j
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
      (fun j => if j = 0 then 0 else Z j / Z (j - 1) - 1) Z false
    let t := M.torusHistory.fieldScale
    let ζ j := (Z (j + 1) : ℂ) / Z j
    let z := M.torusHistory.z
    let L i := linearDispersion D.shell (grid i).1 (q i)
    let A j := bilinearForm d (Matrix.diagonal fun i =>
      if cut (j + 1) i = 0 then 0 else -((Z (j + 1) / Z j - 1 : ℝ) : ℂ) * L i)
    let B : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ κ ρ (s (j + 1)) hρ (hs (j + 1))
          (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ (s (j + 1))
            (z (j + 1) / (1 + z (j + 1))))
    let U := lastModeSampledChartHistory Γ d τ hτ g κ ρ s cΓ hρ hs ζ B shift U₀
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let G j := finiteVolumeBBFGridCovariance Γ τ grid (fun ν q => t j ^ 2 * g (j + 1) ν q)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let vacuum j r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (read j (U j + B j)) r)
    let h : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t J)⁻¹ • LinearMap.id
    E 0 X = E 0 (IsNilpotent.exp (read 0 U₀)) →
    (∀ j ≤ J, E (j + 1) (read (j + 1) (shift j)) = 0) →
    (∀ j ≤ J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j)
      κ ρ (s j) (cΓ j) hρ (hs j) (ζ j) (U j + B j) r‖)) →
    (∀ j ≤ J, Summable (fun r => ‖vacuum j r‖)) →
    (∀ i, i ∉ active (J + 1) → v i = 0) →
    ψ.comp (finiteVolumeActiveModeProjection (active (J + 1))) = ψ →
    (∀ j ≤ J + 1, WitnessGridChartBalanced (U j)) ∧
    finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
        (witnessUnnormalizedShellHistory G (fun _ => LinearMap.id) f A
          (finiteVolumeShellMoment (C 0) LinearMap.id LinearMap.id X) J) =
      Complex.exp (∑ j ∈ Finset.range (J + 1), ∑' r, vacuum j r) •
        finiteVolumeShellMoment (((t J)⁻¹) ^ 2 • Matrix.diagonal v) LinearMap.id (ψ.comp h)
          (IsNilpotent.exp (read (J + 1) (U (J + 1)))) := by
  classical
  intro D Z τ hτ q cut active E s hs g t ζ z L A B U read C G f vacuum h
    hX hzero horder hvac hv hψ
  let K : ℕ → Algebra d
    | 0 => 0
    | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
        if cut (j + 1) i = 0 then 0 else -(z (j + 1) * L i / (1 + z (j + 1))))
  have ht (j : ℕ) : t j ^ 2 = (ζ j)⁻¹ := by
    rw [show ζ j = (Z (j + 1) : ℂ) / Z j from rfl, inv_div]
    exact (eq_div_iff (M.torusHistory.Z_ne_zero (j + 1))).2 (M.torusHistory.fieldScale_sq j)
  have hstep (j : ℕ) : WitnessGridChartBalanced (B j) ∧ E j (K j) = E j (read j (B j)) := by
    cases j with
    | zero =>
      refine ⟨by simp [B, WitnessGridChartBalanced], ?_⟩
      have he := finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ grid κ ρ (s 0) 0 0
      have hz : read 0 0 = 0 := by
        change read 0 (0 + 0) = read 0 0 + read 0 0 at he
        rw [zero_add] at he
        exact (add_left_cancel (show read 0 0 + 0 = read 0 0 + read 0 0 by
          rw [add_zero, ← he])).symm
      change E 0 0 = E 0 (read 0 0)
      rw [hz]
    | succ j =>
      obtain ⟨hb, he⟩ := M.causalOutputCorrection_activeReadout Γ θ hθ grid κ ρ hρ j
      refine ⟨witnessGridChart_alternating_balanced Γ τ hτ κ ρ (s (j + 1)) hρ (hs (j + 1)) _ hb, ?_⟩
      have halternate := witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ grid κ ρ
        (s (j + 1)) hρ (hs (j + 1)) _
        ((witnessGridChartBalanced_iff_decode Γ κ ρ (s (j + 1)) hρ (hs (j + 1)) _).mp hb) hτ
      change E (j + 1) (K (j + 1)) = E (j + 1) (read (j + 1) (B (j + 1)))
      dsimp only [B, read]
      rw [halternate]
      exact (congrArg (E (j + 1))
        (M.causalKineticInsertion_eq_in_outputFields j (fun i => (grid i).1) q)).symm.trans he.symm
  have hactive (j : ℕ) : active (j + 1) ⊆ active j := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcut =>
      (Finset.mem_filter.mp hi).2 (adaptedCutoff_eq_zero_at_succ D j (q i) hcut)⟩
  have hg (j : ℕ) (i : Fin d) (hi : i ∉ active j) : g j (grid i).1 (q i) = 0 := by
    have hcut : cut j i = 0 := by simpa [active] using hi
    cases j with
    | zero =>
      change criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false
        (grid i).1 (q i) = 0
      rw [criticalMatchingShell_halfCutoff]
      simp [adaptedInfraredShellCutoff, show adaptedInfraredCutoff D 0 (q i) = 0 from hcut,
        show adaptedInfraredCutoff D 1 (q i) = 0 from adaptedCutoff_eq_zero_at_succ D 0 (q i) hcut]
    | succ j =>
      change criticalAbsorbedShell (criticalHalfCutoff D) j _ _ false _ _ = _
      rw [criticalAbsorbedShell_halfCutoff]
      simp [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, adaptedInfraredShellCutoff,
        show adaptedInfraredCutoff D (j + 1) (q i) = 0 from hcut,
        show adaptedInfraredCutoff D (j + 2) (q i) = 0 from adaptedCutoff_eq_zero_at_succ D (j + 1) (q i) hcut]
  have hnil (j : ℕ) : IsNilpotent (K j) := by
    cases j with
    | zero => exact ⟨1, by simp [K]⟩
    | succ j => exact ⟨_, bilinearForm_pow_eq_zero _⟩
  let v' i := (t J)⁻¹ ^ 2 * v i
  have hv' (i : Fin d) (hi : i ∉ active (J + 1)) : v' i = 0 := by simp [v', hv i hi]
  have hψ' : (ψ.comp h).comp (finiteVolumeActiveModeProjection (active (J + 1))) = ψ.comp h := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply, h, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      using congrArg ((t J)⁻¹ • ·) (LinearMap.congr_fun hψ x)
  obtain ⟨hb, he⟩ := lastMode_selectedShellHistory_factorization_of_sampledCharts
    Γ D.shell.p θ hθ grid site g κ ρ s cΓ hρ hs hcΓ (infraredScale_succ D.shell)
    ζ t ht B shift U₀ (J + 1) active v' (ψ.comp h) K X
    (fun j _ => hactive j) hv' hψ' (fun j _ => hnil j) hU₀
    (fun j _ => (hstep j).1) (fun j hj => hshift j (Nat.le_of_lt_succ hj)) hτ
    (fun j _ => hg j) (fun j hj => horder j (Nat.le_of_lt_succ hj))
    (fun j hj => hvac j (Nat.le_of_lt_succ hj)) (fun j hj => hzero j (Nat.le_of_lt_succ hj))
    (fun j _ => (hstep j).2) hX
  have hvC : Matrix.diagonal v' = ((t J)⁻¹) ^ 2 • Matrix.diagonal v := by
    ext i k
    by_cases hik : i = k <;> simp [v', hik]
  rw [hvC] at he
  refine ⟨hb, ?_⟩
  exact (M.causalTerminalMoment_eq_outputRescaled Γ θ grid X (Matrix.diagonal v) ψ J).trans he

end TiltedIsing.Impl.Transfer
