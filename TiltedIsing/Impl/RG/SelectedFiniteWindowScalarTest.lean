-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarPhase
public import TiltedIsing.Impl.Reference.PositionHistoryContactLimit

/-! # Testing a pinned two-source history before the physical cutoff limit -/

public section

open Filter MeasureTheory Set

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

local notation "ScalarPos" => ((Fin 0 ⊕ Fin 2) → ℝ × ℝ)

/-- The finite-window scalar history tested against the periodic
correlation reads the unwrapped ordered displacement in the signed
integral on placed histories. -/
theorem packet8_finiteWindowPinnedScalar_integral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (w : Window) (g : ℝ) (j : ℕ)
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (ν : Measure Y) [SigmaFinite ν]
    (x : X × Y → ScalarPos) (hx : Measurable x)
    (d : X × Y → ℂ) (hd : Measurable d) (hdI : Integrable d (μ.variation.prod ν))
    (φ : (ℝ × ℝ) → ℂ) (C : ℝ)
    (hT : let T := packet8PeriodicShellTest (packet7InitialRadius w.D / 2) w.L φ
      Measurable T ∧ ∀ y, ‖T y‖ ≤ C) :
    let s := packet7InitialRadius w.D / 2
    letI : Fact (0 < s * w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let τ (p : ScalarPos) := packet8PeriodicShellTest s w.L φ (p (.inr 0) - p (.inr 1))
    let row := pinnedHistoryPushforward μ ν (fun p => G.phase (.inr 1) (x p) * d p)
      (fun p => G.reanchor (.inr 1) (x p))
    (∫ᵛ y, τ y ∂[ContinuousLinearMap.mul ℝ ℂ; row]) =
      ∫ p, τ (x p) * (d p * ComplexMeasure.rnDeriv μ μ.variation p.1) ∂(μ.variation.prod ν) := by
  intro s G τ row
  letI : Fact (0 < s*w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let keep (p : X × Y) := G.reanchor (.inr 1) (x p)
  have hphase (p : X × Y) : G.phase (.inr 1) (x p) = 1 := by
    change referenceUV_liftSign (referenceUV_wrapImages (s*w.L) (.inr 1) (x p)) = 1
    simp [referenceUV_liftSign]
  have hkeep : Measurable keep := by
    change Measurable (referenceUV_wrapReanchor (s*w.L) (.inr 1 : Fin 0 ⊕ Fin 2) ∘ x)
    exact (referenceUV_wrapReanchor_measurable (s*w.L) (.inr 1)).comp hx
  have ht : Measurable τ := hT.1.comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hb (p : ScalarPos) : ‖τ p‖ ≤ C := hT.2 _
  have hTi : Integrable (fun p => τ (keep p) * d p) (μ.variation.prod ν) :=
    hdI.bdd_mul (ht.comp hkeep).aestronglyMeasurable (Eventually.of_forall fun p => hb (keep p))
  have hr : row = pinnedHistoryPushforward μ ν d keep := by
    dsimp only [row]
    simp_rw [hphase, one_mul]
    rfl
  rw [hr, pinnedHistoryPushforward_integral_eq μ ν d hd hdI keep hkeep τ ht hTi]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hp := packet8_finiteWindow_scalarTest_reanchor w g j φ (x p)
  change G.phase (.inr 1) (x p) * τ (keep p) = τ (x p) at hp
  rw [hphase p, one_mul] at hp
  exact congrArg (fun z : ℂ => z * (d p * ComplexMeasure.rnDeriv μ μ.variation p.1)) hp

/-- The displacement contact of a finite-window scalar row is the mass
of the coincident-source set. The same test is used on its complement. -/
theorem packet8_periodicScalarTest_eq_contact_add_compl
    (s L : ℝ) (φ : (ℝ × ℝ) → ℂ) (μ : VectorMeasure ScalarPos ℂ)
    [IsFiniteMeasure μ.variation]
    (hInt : μ.Integrable fun x =>
      packet8PeriodicShellTest s L φ (x (.inr 0) - x (.inr 1))) :
    let S := {x : ScalarPos | x (.inr 0) = x (.inr 1)}
    let τ (x : ScalarPos) := packet8PeriodicShellTest s L φ (x (.inr 0) - x (.inr 1))
    (∫ᵛ x, τ x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      packet8PeriodicShellTest s L φ 0 * μ S +
        ∫ᵛ x in Sᶜ, τ x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro S τ
  have hS : MeasurableSet S := measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  rw [← VectorMeasure.setIntegral_add_compl hS hInt]
  congr 1
  rw [VectorMeasure.setIntegral_congr_fun (g := fun _ => packet8PeriodicShellTest s L φ 0)
    (show EqOn τ _ S from fun x hx => by simp [τ, (show x (.inr 0) = x (.inr 1) from hx)]),
    VectorMeasure.setIntegral_const]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
