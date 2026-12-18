-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRawKineticBudget
public import TiltedIsing.Impl.Reference.PositionKineticRowRead

/-! # Common prices for the undivided kinetic reads -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Reference.TwoBlock

/-- The undivided kinetic stencil spends the degree-two part of the
raw cut price. In particular, the price has no outgoing divisor and
the inverse-square degree reserve is available before selecting it. -/
theorem NativePositionTrim.kinetic_enorm_le_of_reserved_rawPrice
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (R κ a : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1) (hκ : 0 < κ) (ha : 0 < a)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < R * (packet7InitialRadius D / 2 * L))]
    [Fact (0 < (R/2) * (packet7InitialRadius D / 2 * L))]
    (hFine : Real.pi / (packet7InitialRadius D / 2 * L) ≤ R/2/2)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n,hn⟩,(1 : ℤˣ)) ∈
          lowShellModes (packet7InitialRadius D) L j)
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : 0 < f) (he : Even f)
    (trim : NativePositionTrim f 0 dirs) (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] (e : ℝ≥0∞) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Δ := (packet7C3Parameters D).sqrtDisc
    let b : ℂ := ((Real.sqrt ((c/2)^3 * Δ))⁻¹ : ℝ)
    (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂U.variation) < ⊤ →
    nativeJetMass T κ a R R dirs U ≤ e →
    ‖nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T b β dirs U)‖ₑ ≤
      ENNReal.ofReal Δ * (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96) *
        ENNReal.ofReal ((a^2)⁻¹) * e := by
  intro c T Δ b hU he'
  by_cases h : f = 2
  · subst f
    have hMass : nativeJetMass T κ 1 R R dirs U =
        ENNReal.ofReal ((a^2)⁻¹) * nativeJetMass T κ a R R dirs U := by
      unfold nativeJetMass
      have hWeight :
          ENNReal.ofReal (1^2 * (Real.sqrt R)^2 * R^(ordinaryJetOrder dirs + 0) / R^2) =
            ENNReal.ofReal ((a^2)⁻¹) *
              ENNReal.ofReal (a^2 * (Real.sqrt R)^2 * R^(ordinaryJetOrder dirs + 0) / R^2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [one_pow, one_mul]
        field_simp [ha.ne', hR.ne']
      rw [hWeight, mul_assoc]
    refine (trim.kinetic_enorm_le_of_rawMass D hL j R κ hR hR₁ hκ hFine hMode hf he β U hU).trans ?_
    rw [hMass, ← mul_assoc]
    exact mul_le_mul' le_rfl he'
  · rw [nativeKineticTestTwo_pairedJetWord_eq_zero_of_degree_ne c L T j hMode h]
    simp

end TiltedIsing.Impl.Reference.Packet7R1
