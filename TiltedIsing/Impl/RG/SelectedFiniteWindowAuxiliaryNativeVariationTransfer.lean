-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeKineticVariation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryMovingMeasures
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass

/-! # Native kinetic tuples under the common variation limit -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Replacing a native periodic input by its plane bare words and the
native periodic kinetic subtraction preserves the signed tuple limit.
The comparison uses quadratic variation at the same physical period. -/
theorem selectedNativeKineticTuple_sub_tendsto_of_commonPlaneVariation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (U : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0)
    (V : ℝ → ∀ l : NativeCenteredZeroIndex, VM (nativeCenteredZeroDegree l) 0)
    (r : ℕ) (p : Fin (r+1) → NativeCenteredZeroIndex) (C : ℝ≥0∞) (hC : C < ⊤) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
    let Side := {L : ℝ // 0 < L}
    let m : Filter Side := comap Subtype.val atTop
    let μ (L : Side) := nativeCenteredC3KineticCoefficient Q t (t*L.val) 0 z a
    let ν (v : ℤˣ) := (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v q))).map
      nativeCenteredKineticPositions
    let F (L : Side) := nativeCenteredZeroMeasure z (g/(Q.discriminant : ℂ)) U (μ L)
    let G := nativeCenteredZeroMeasure z (g/(Q.discriminant : ℂ)) U ν
    let M (L : Side) {d : ℕ} (X : VM d 0) :=
      letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      ∫⁻ y, referenceUV_torusSteinerWeight (t*L.val) 0 y ∂X.variation
    (∀ᶠ L in m, ∀ k, M L (G (p k)) ≤ C) →
    (∀ k, Tendsto (fun L : Side => M L (V L.val (p k) - G (p k))) m (𝓝 0)) →
    Tendsto (fun L : Side =>
      selectedAuxiliaryBareWordKineticRead D L z
        (fun k => nativeCenteredZeroColors (p k)) (fun k => V L.val (p k)) -
      selectedAuxiliaryBareWordKineticRead D L z
        (fun k => nativeCenteredZeroColors (p k)) (fun k => F L (p k))) m (𝓝 0) := by
  intro D c t Q a Side m μ ν F G M hPlane hVar
  let f k := nativeCenteredZeroDegree (p k)
  let β k := nativeCenteredZeroColors (p k)
  have hf (k : Fin (r+1)) : Even (f k) := by
    change Even (nativeCenteredZeroDegree (p k))
    cases p k with
    | inl l => exact l.1.property.2
    | inr _ => exact even_two
  have hp (k : Fin (r+1)) : 0 < f k := by
    change 0 < nativeCenteredZeroDegree (p k)
    cases p k with
    | inl l => exact zero_lt_two.trans_le l.1.property.1
    | inr _ => exact zero_lt_two
  have hKin (k : Fin (r+1)) : Tendsto (fun L : Side => M L (F L (p k) - G (p k))) m (𝓝 0) :=
    nativeCenteredZeroMeasure_withPlaneBare_torusVariation_tendsto D g z U (p k)
  have hGuard : ∀ᶠ L : Side in m, ‖z‖ ≤ 1/2 ∧ 1 ≤ L.val ∧ 2*Real.pi/c ≤ L.val := by
    exact tendsto_comap.eventually
      ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (2*Real.pi/c))) |>.mono
        (fun _ h => ⟨hz,h⟩)
  have hBound (X : Side → ∀ k, VM (f k) 0)
      (hX : ∀ k, Tendsto (fun L : Side => M L (X L k - G (p k))) m (𝓝 0)) :
      ∀ᶠ L : Side in m, ∀ k, M L (X L k) ≤ 1+C ∧ M L (G (p k)) ≤ 1+C := by
    have hSmall : ∀ᶠ L : Side in m, ∀ k, M L (X L k - G (p k)) < 1 :=
      eventually_all.mpr fun k => (hX k).eventually_lt_const (by norm_num)
    filter_upwards [hPlane,hSmall] with L hL hS k
    refine ⟨?_,(hL k).trans (le_add_of_nonneg_left zero_le)⟩
    have hSplit : X L k = (X L k - G (p k)) + G (p k) := by abel
    conv_lhs => rw [hSplit]
    exact ((lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq
      (lintegral_add_measure _ _ _)).trans (add_le_add (hS k).le (hL k))
  have hC' : 1+C < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hC⟩
  have hV := selectedAuxiliaryKineticTuple_sub_tendsto_of_weightedVariation P i hf hp β id
    (fun _ => z) (fun L k => V L.val (p k)) (fun _ k => G (p k))
    (1+C) hC' hGuard (hBound _ hVar) hVar
  have hF := selectedAuxiliaryKineticTuple_sub_tendsto_of_weightedVariation P i hf hp β id
    (fun _ => z) (fun L k => F L (p k)) (fun _ k => G (p k))
    (1+C) hC' hGuard (hBound _ hKin) hKin
  simpa only [id_eq, sub_zero, sub_sub_sub_cancel_right] using hV.sub hF

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
