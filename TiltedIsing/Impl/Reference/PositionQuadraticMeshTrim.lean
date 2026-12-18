-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshRemainder
public import TiltedIsing.Impl.Reference.PositionQuadraticMeshContact
import Mathlib.Tactic

/-! # Diagonal quadratic mesh of the torus Taylor trim -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Every diagonal quadratic mesh of the Taylor branches has a
common inverse-period bound in the pretrim mass. -/
theorem NativePositionTrim.quadraticMesh_branches_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (κ ρ r : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)] [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*L) ≤ r/2) (hPeriod : Real.pi ≤ L)
    (w : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n, hn⟩, w) ∈
          lowShellModes (packet7InitialRadius D) L j)
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f (0 : Fin 2).val dirs) (geometry : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool) (U : VectorMeasure ((Fin f ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ) ℂ)
    [∀ b, IsFiniteMeasure (trim.measure geometry U b).variation] (s : ℝ) (hs : r/2 ≤ s) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ)
    ‖∑ b, nativePositionQuadraticMeshRead c L w axis (nativeReceivingLowModeProjection c L j
        (nativeSuccessorPairedJetWord c L T a β (trim.directions b) (trim.measure geometry U b)))‖ₑ ≤
      ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T * r * ρ^2))) *
        ∑ b, nativeJetMass T κ ρ s r (trim.directions b) (trim.measure geometry U b) := by
  classical
  intro c T Q a
  by_cases hf : f = 2
  · subst hf
    refine (enorm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have H := nativePositionQuadraticMeshRead_higherJet_le_pretrim D hL j κ ρ r hr hκ hρ hFine hPeriod w axis hMode β
      (trim.directions b) (trim.two_le_order_directions b) (trim.measure geometry U b)
    refine H.trans (mul_le_mul' le_rfl ?_)
    rw [← nativeJetMass_zeroSources]
    have h2 := trim.two_le_order_directions b
    exact nativeJetMass_two_mono_scale (by omega) T κ ρ (r/2) s r (half_pos hr) hs _
  · have hZero (b : trim.Branch) : nativePositionQuadraticMeshRead c L w axis (nativeReceivingLowModeProjection c L j
        (nativeSuccessorPairedJetWord c L T a β (trim.directions b) (trim.measure geometry U b))) =
          0 := by
      rw [nativePositionQuadraticMeshRead_lowModeProjection c L T j w axis hMode]
      exact nativePositionQuadraticMeshRead_pairedJetWord_eq_zero_of_degree_ne c L T j w axis hMode hf a β _ _
    simp [hZero]

end TiltedIsing.Impl.Reference.Packet7R1
