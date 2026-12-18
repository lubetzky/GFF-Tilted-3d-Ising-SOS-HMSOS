-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointTupleMass
public import TiltedIsing.Impl.RG.SelectedPlaneSeedAndStep
public import TiltedIsing.Impl.Reference.PositionTorusTrimMass
import all TiltedIsing.Impl.Reference.PositionTorusConnectedTrim

/-! # Outgoing Taylor mass for the finite-window contraction families -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Apply the outgoing ratio and the Taylor branches to a family of raw
proper unary or connected coefficients. The incoming engineering bound
is used at the effective degree weight of the actual field divisor.
All three retained source sectors use the same estimate. -/
theorem selectedFiniteWindowTrim_mass_le_of_engineering
    (w : Window) (g κ ρ : ℝ) (j : ℕ) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    {I : Type*} {m : ℕ} (hm : m ≤ 2) (f : I → ℕ)
    (hf : ∀ l, 0 < f l) (he : ∀ l, Even (f l))
    (dirs : ∀ l, Fin (f l) → List (Fin 2)) (U : ∀ l, VM (f l) m)
    (hU : ∀ l, IsFiniteMeasure (U l).variation) :
    let T := packet7InitialRadius w.D / 2 * w.L
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
    let trim (l : I) := nativePositionTrimOfPositiveAtMostTwo (dirs l) (he l) (hf l) hm
    let ζ := 1 + zAt w g (j+1)
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => f l.1)
      T κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
      (nativePositionTrimFamily trim (nativePositionTrimGeometryT T R (by positivity)) ζ U) ≤
      (8 : ℝ≥0∞) * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        (ENNReal.ofReal (4/R^2 * R^m) *
          ∑' l, ENNReal.ofReal ((a*Real.sqrt R)^(f l) * R^(ordinaryJetOrder (dirs l))) *
            ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • x k) ∂(U l).variation) := by
  intro T R trim ζ a
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  exact (nativePositionTrimFamily_torus_mass_le trim hf T κ ρ R hR hκ hρ ζ U hU).trans
    (mul_le_mul' le_rfl (torusPretrim_family_mass_le f he dirs T κ ρ R hρ hR ζ⁻¹ U))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
