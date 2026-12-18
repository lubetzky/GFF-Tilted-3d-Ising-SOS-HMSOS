-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticBranchSum

/-! # Kinetic mesh error of one untrimmed ordinary row -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- In the undivided field units the four-mode kinetic read differs from
the degree-two Taylor contact by an inverse-period error. This estimate
uses only the trimmed branch weights of the supplied raw row. -/
theorem NativePositionTrim.kinetic_sub_contact_enorm_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < R * (packet7InitialRadius D / 2 * L))]
    [Fact (0 < (R/2) * (packet7InitialRadius D / 2 * L))]
    (hFine : Real.pi / (packet7InitialRadius D / 2 * L) ≤ R/2/2)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n,hn⟩,(1 : ℤˣ)) ∈
          lowShellModes (packet7InitialRadius D) L j)
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : 0 < f)
    (trim : NativePositionTrim f (0 : Fin 2).val dirs)
    (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Δ := (packet7C3Parameters D).sqrtDisc
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Δ))⁻¹ : ℝ)
    let geom := nativePositionTrimGeometryT T R hR
    (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂U.variation) < ⊤ →
    ‖nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a β dirs U) -
      (Δ : ℂ) * (Complex.I * nativePositionContactAmplitude trim geom β 1 U
        (nativePositionKineticLabel true 1))‖ₑ ≤
      ENNReal.ofReal (Δ * (2 * Real.pi / (T * (R/2)))) *
        (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * nativeJetMass T κ 1 (R/2) R dirs U := by
  intro c T Δ a geom hU
  let (b : trim.Branch) : IsFiniteMeasure (trim.measure geom U b).variation :=
    NativePositionTrim.measure_isFiniteMeasure_T trim b hf T κ R hR hκ U hU
  have hSplit := trim.kinetic_T c L T R κ hR hκ j hMode a β U hU (fun _ => inferInstance)
  have hContact := nativePositionContactAtomRead_kinetic D hL j hMode trim geom β 1 U
  have hBranch := trim.kinetic_branches_le D hL j κ 1 (R/2) (half_pos hR) hκ.le one_pos hFine hMode geom β U
    (R/2) (by linarith)
  have hMass := trim.branches_mass_le_T hf T κ 1 R hR hκ zero_le_one U
  simp only at hSplit hContact hBranch
  rw [← nativeKineticTestTwo_lowModeProjection c L j hMode, hSplit, hContact, add_sub_cancel_right]
  simp only [one_pow, mul_one] at hBranch
  exact hBranch.trans ((mul_le_mul' le_rfl hMass).trans_eq (mul_assoc _ _ _).symm)

end TiltedIsing.Impl.Reference.Packet7R1
