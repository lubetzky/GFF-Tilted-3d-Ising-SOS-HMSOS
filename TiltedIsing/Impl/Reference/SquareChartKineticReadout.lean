-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartKineticBudget
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusProbe
import all TiltedIsing.Impl.Reference.SelectedOrdinaryQuadraticLimit
import Mathlib.Tactic

/-! # Native kinetic readout of a pinned bare quadratic row -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)

/-- The signed second-coordinate native kinetic test of a pinned bare
quadratic row is the displacement mesh in square units times the native
discriminant factor. The two surviving exterior orders have the same
stencil sign. -/
theorem nativeSquareKineticPinnedRead_eq_mesh
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure Quad ℂ) [IsFiniteMeasure μ.variation] :
    let c := packet7InitialRadius D
    let t := c/2
    let T := t*L
    let a : ℂ := ((Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc))⁻¹ : ℝ)
    let read := nativeKineticTestTwo c L
    let good := (β 0 = (true,true) ∧ β 1 = (true,false)) ∨
      (β 0 = (true,false) ∧ β 1 = (true,true))
    (T : ℂ)^2 * (∫ᵛ x, nativeCenteredRetainedRead c L T a read 2 β (x ∘ Sum.inl)
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      if good then (packet7C3Parameters D).sqrtDisc *
        twoPointFourierMeshTwo T (μ.map fun x => x (.inl 1) - x (.inl 0)) else 0 := by
  classical
  intro c t T a read good
  let B := ContinuousLinearMap.mul ℝ ℂ
  let G (x : Quad) := nativeCenteredRetainedRead c L T a read 2 β (x ∘ Sum.inl)
  have hRead (x : Quad) : (T : ℂ)^2 * G x =
      if good then ((packet7C3Parameters D).sqrtDisc : ℂ) *
        nativeKineticPhaseTwo T (pairDisplacement x) else 0 :=
    nativeKineticTestTwo_retainedPair_area D hL hMode β (x ∘ Sum.inl)
  change (T : ℂ)^2 * (∫ᵛ x, G x ∂[B; μ]) = _
  have hArea : (T : ℂ)^2 = (↑(T^2) : ℂ) := (Complex.ofReal_pow _ _).symm
  rw [hArea, ← Complex.real_smul, ← VectorMeasure.integral_fun_smul]
  simp_rw [Complex.real_smul, ← hArea, hRead]
  split_ifs
  · have hFactor := VectorMeasure.integral_fun_smul μ B (packet7C3Parameters D).sqrtDisc
      (nativeKineticPhaseTwo T ∘ pairDisplacement)
    simp only [Complex.real_smul, Function.comp_apply] at hFactor
    exact hFactor.trans (congrArg (((packet7C3Parameters D).sqrtDisc : ℂ) * ·)
      (pairKineticPhase_integral_eq_mesh T μ))
  · exact VectorMeasure.integral_zero

end TiltedIsing.Impl.Reference.Packet7R1
