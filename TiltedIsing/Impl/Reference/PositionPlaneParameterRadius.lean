-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneShellRatioEnvelope
import TiltedIsing.Impl.Reference.PositionForcingParameters
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # A uniform parameter radius for one frozen plane shell -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Finite changes of the two divisor coordinates and the ordinary
contact list control the signed shell uniformly on one frozen input. -/
theorem selectedPositionPlaneOrdinaryShell_uniform_parameterRadius
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
      (contacts : NativePositionWordLabels C) (V : NativePositionWords labels)
      [Fintype (C 0)] (κ ρ A : ℝ), 0 < κ → κ ≤ κ₀ → 0 ≤ ρ → 0 < A →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let price := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (V 0)
      Γ ≤ (A/4)^2 →
      nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (V 0) < ⊤ →
      (∀ n a k, (labels.directions n a k).length ≤ 2) →
      (∀ n a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n a).variation) < ⊤) →
      price < ⊤ → ENNReal.ofReal θ * price ≤ 1/2 →
      ∀ (K : Set ℂ) (a : K → ∀ n, C n → ℂ),
      (∀ g : K, ‖nativeStepRatio D g.val j‖ ≤ 1/2) →
      (∀ g : K, ‖(nativeDivisor D g.val (j+1))⁻¹‖ ≤ 2) →
      (∀ g : K, let z := ‖(nativeDivisor D g.val (j+1))⁻¹‖
        ρ * Real.sqrt (z/2) + A/4 ≤ A ∧ ρ * Real.sqrt (z/2) + 4 * Real.sqrt Γ ≤ A) →
      let parameter (g : K) : ℂ × ℂ × (C 0 → ℂ) :=
        (nativeStepRatio D g.val j, (nativeDivisor D g.val (j+1))⁻¹, a g 0)
      let out := nativePositionShellWordLabels labels contacts
      let rows (g : K) := nativePositionShellRowsP labels contacts D g.val j V (a g) 0
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ g q : K, dist (parameter g) (parameter q) ≤ δ →
        nativeJetPlaneFamilyMass (out.degree 0) κ ρ (R/2) (R/2) (out.directions 0)
          (rows g - rows q) ≤ ε := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hCompare⟩ :=
    selectedPositionPlaneOrdinaryShell_tendsto_of_ratio_comparison P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i j I C labels contacts V _ κ ρ A hκ hCap hρ hA D R price
    hGram hPlane hDirs hSpatial hFin hSmall K a hz hDiv hGuard parameter out rows
  apply exists_frozenComparisonRadius_of_sequential
    (fun g q : K => dist (parameter g) (parameter q))
    (fun g q => nativeJetPlaneFamilyMass (out.degree 0) κ ρ (R/2) (R/2)
      (out.directions 0) (rows g - rows q))
    (fun _ _ => dist_nonneg)
  intro g q hSeq
  have hIso (u : ℕ → ℝ) (h₀ : ∀ n, 0 ≤ u n)
      (h₁ : ∀ n, u n ≤ dist (parameter (g n)) (parameter (q n))) :
      Tendsto u atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSeq h₀ h₁
  have hRatio : Tendsto (fun n => ‖nativeStepRatio D (g n).val j -
      nativeStepRatio D (q n).val j‖) atTop (𝓝 0) :=
    hIso _ (fun _ => norm_nonneg _) (fun n => by
      rw [← dist_eq_norm]
      change dist (parameter (g n)).1 (parameter (q n)).1 ≤ _
      exact le_max_left _ _)
  have hInv : Tendsto (fun n => ‖(nativeDivisor D (g n).val (j+1))⁻¹ -
      (nativeDivisor D (q n).val (j+1))⁻¹‖) atTop (𝓝 0) :=
    hIso _ (fun _ => norm_nonneg _) (fun n => by
      rw [← dist_eq_norm]
      change dist (parameter (g n)).2.1 (parameter (q n)).2.1 ≤ _
      exact (le_max_left _ _).trans (le_max_right _ _))
  have hContact (l : C 0) : Tendsto (fun n => a (g n) 0 l - a (q n) 0 l) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply hIso _ (fun _ => norm_nonneg _)
    intro n
    rw [← dist_eq_norm]
    change dist ((parameter (g n)).2.2 l) ((parameter (q n)).2.2 l) ≤ _
    exact (dist_le_pi_dist _ _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact hCompare i j labels contacts V κ ρ A hκ hCap hρ hA hGram hPlane hDirs hSpatial hFin hSmall
    (fun n => (g n).val) (fun n => (q n).val) (a ∘ g) (a ∘ q)
    (fun n => hz (g n)) (fun n => hz (q n)) (fun n => hDiv (g n)) (fun n => hDiv (q n))
    hRatio hInv (fun n => hGuard (g n)) (fun n => hGuard (q n)) hContact

end TiltedIsing.Impl.Reference.Packet7R1
