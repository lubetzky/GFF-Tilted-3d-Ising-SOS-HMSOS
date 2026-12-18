-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedCount
import Mathlib.Tactic

/-! # Source multipliers inside the regular chart's degree reserve -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped Classical ENNReal Topology

/-- The factor used in the signed comparison bounds the cost of
reevaluating the sources on each common-period translate. Charge this
factor by increasing the chart's degree reserve once. -/
theorem lastModeUV_sourceMul_nodeBudget_eq {n t : ℕ}
    (S : SelectedPatchSupport n t) (coef det : ℂ) (c₀ B reserve ρ : ℝ) :
    Real.exp (ρ * n) * lastMode_movingVacuumNodeBudget S coef det c₀ B reserve =
      lastMode_movingVacuumNodeBudget S coef det c₀ B (reserve + ρ) := by
  unfold lastMode_movingVacuumNodeBudget
  rw [add_mul, Real.exp_add]
  ring

/-- A single pressure budget covers the two labelled interaction costs
of the rooted mixed comparison. The source charge uses the same bound
for the original evaluations and every common-period translate. The
constants and packing selection have the order of the canonical chart
budget (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUV_regularInteractionBudget_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    let c₀ := Real.sqrt (pressure / 16)
    ∃ L : ℕ+, ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∃ M : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching,
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
        (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
        (w : LiquidHoneycombWeights), pressure ≤ freeDimerPressure w →
        ∀ {T : RGTorusShape} (hT : T ∈ F.tori) (P : RGPlanarPattern)
        (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset P : Set HexVertex)),
      (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ reserve ρ : ℝ, reserve + ρ ≤ pressure / 16 →
      let n := rgPlanarPatternSize P
      let p (b : Bool) : FirstTreeCanonicalInput := (P, b)
      let S b := (firstTreeCanonicalInputData L (M w) (p b)).2.2
      let ST b := torusFirstStepCanonicalProjectedPatch T L (M w) (p b) hi
      let dT b := (rgTorusPatchMatrix (ST b) (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
      let coef (y' : Fin 3 → ℂ) b := firstTreeCanonicalInputCoefficient Q w y' (p b)
      (∀ b, (coef y b ≠ 0 → dT b ≠ 0) ∧
        (coef (fun _ => 1) b ≠ 0 → (selectedPatchMatrix (S b) w).det ≠ 0)) ∧
      (∑ b : Bool, ENNReal.ofReal
          (Real.exp (ρ * n) * lastMode_movingVacuumNodeBudget (S b) (coef y b) (dT b) c₀ B₀ reserve)) ≤
        lastMode_movingVacuumActiveActivity Q K₀ pressure P := by
  intro c₀
  obtain ⟨L, K₀, hK₀, M, hbudget⟩ :=
    lastMode_movingVacuum_canonicalBudget_uniform_of_pressureFloor F hexistence hparity
      pressure hp B₀ hB₀
  refine ⟨L, K₀, hK₀, M, ?_⟩
  filter_upwards [hbudget] with β hbudget
  intro hβ ξ hξ Q w hw T hT P hi hsmall y hy₀ hy₁ hy₂ reserve ρ hreserve n p S ST dT coef
  have hlocal (b : Bool) :=
    hbudget hβ ξ hξ Q w hw hT (p b) hi hsmall y hy₀ hy₁ hy₂ (reserve + ρ) hreserve
  refine ⟨fun b => ⟨(hlocal b).1, (hlocal b).2.1⟩, ?_⟩
  let active (b : Bool) : ℝ≥0∞ := if b then
    if Q.planarFatPart P = 0 then 0
    else ENNReal.ofReal (Real.exp ((-pressure / 2) * n))
    else firstTreeThinPatternActivity F β K₀ P
  have hc (b : Bool) : ENNReal.ofReal (Real.exp (ρ * n) *
      lastMode_movingVacuumNodeBudget (S b) (coef y b) (dT b) c₀ B₀ reserve) ≤ active b := by
    have hn := firstTreeCanonicalInputData_size L (M w) (p b)
    change (firstTreeCanonicalInputData L (M w) (p b)).1 = n at hn
    rw [← hn, lastModeUV_sourceMul_nodeBudget_eq]
    cases b
    · exact (hlocal false).2.2
    · by_cases h : Q.planarFatPart P = 0
      · have hz : coef y true = 0 := by
          simp [coef, p, firstTreeCanonicalInputCoefficient, h]
        simp [hz, h, active, lastMode_movingVacuumNodeBudget]
      · have hfat := Q.planar_fat_support P h
        simpa only [p, n, active, ite_true, ite_eq_right h, firstTreeFatPatternActivity, ite_eq_left hfat]
          using (hlocal true).2.2
  exact (Finset.sum_le_sum fun b _ => hc b).trans_eq (by
    simp [active, lastMode_movingVacuumActiveActivity, n, add_comm])

end TiltedIsing.Impl.Transfer
