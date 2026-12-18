-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedPhysicalFirstStep
public import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
public import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegration
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointAggregate
import Mathlib.Tactic

/-! # Endpoint finiteness for the signed moving first integration -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- The ordinary bulk jet norm is bounded by the initial moment norm, since
the latter keeps the two spatial moments and the nonroot factorial. -/
theorem JetKernel.normAt_le_initialMomentNorm
    {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    U.normAt κ ρ s ≤ U.initialMomentNorm κ ρ s := by
  unfold JetKernel.normAt JetKernel.initialMomentNorm
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  refine (U.degreeNorm_le_initialMomentMass κ s hs n).trans ?_
  apply mul_le_mul_left
  rw [ENNReal.inv_le_inv]
  exact_mod_cast Nat.factorial_le (Nat.le_succ (n + 1))

/-- The physical endpoint norm is computed on the reflected lift.
The reflection preserves both spatial weights and the supremum over roots. -/
theorem movingFirstStepPhysical_endpointNorm_eq_of_reflectedLattice
    [LinearOrder FieldOccurrence] (W : RenormalizedQuasiparticleInteraction)
    (K : Finset FieldOccurrence → ℂ)
    (hW : ∀ n α x, W.lattice.coefficient n α x =
      initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => -x i)))
    (ε : ConditionalRGDegreeParameter) (s κ : {u : ℝ // 0 < u}) :
    conditionalRGInfraredEndpointNorm ε s κ W.kernel =
      conditionalRGInfraredEndpointNorm ε s κ (initialEndpoint_fermiKernel K W.fermiPoint) := by
  have h : W.kernel = coefficientRgTorusFirstStepOrderedBulkKernel K W.fermiPoint := by
    funext n α x
    change W.lattice.coefficient n α x * _ = _
    rw [hW]
    rfl
  rw [h, coefficientRgTorusFirstStepOrderedBulkKernel_endpointNorm]

/-- The ordered endpoint of the actual zero-source moving interaction
inherits the estimate for its signed kernel in the adapted Fermi chart.
This discharges the finiteness field of the physical matching input
with the same outer scale and degree reserve (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgMovingFirstStep_endpoint_of_anchored
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
    {ι : Type} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    (a c r : {u : ℝ // 0 < u}) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (p ω) (p ω'))
    (ε : ConditionalRGDegreeParameter) (s κ : {u : ℝ // 0 < u})
    (η ρ : ℝ) (hs : s.val ≤ 1) (hη : 0 < η)
    (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≠ ⊤) :
    let W := movingFirstStepPhysicalInteraction Q L T K y sites a c r p hp hK
    let B := ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) *
      anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c
    conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤ B ∧
      W.toJetKernel.normAt κ.val ρ s.val ≤ B ∧ W.toJetKernel.FiniteAt κ.val ρ s.val := by
  intro W B
  have hE : conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤ B := by
    rw [movingFirstStepPhysical_endpointNorm_eq_of_reflectedLattice W _ (fun _ _ _ => rfl)]
    exact initialEndpoint_norm_le (movingFirstStepSignedKernel Q K L T 1 sites y) p
        ε s κ η a c hs hη hmargin hc
  have hN := (W.toJetKernel.normAt_le_initialMomentNorm κ.val ρ s.val s.property.le).trans
    ((W.initialMomentNorm_le_endpointNorm ε s κ ρ hρ hρε).trans hE)
  exact ⟨hE, hN, hN.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.lt_top)⟩

end TiltedIsing.Impl.RG
