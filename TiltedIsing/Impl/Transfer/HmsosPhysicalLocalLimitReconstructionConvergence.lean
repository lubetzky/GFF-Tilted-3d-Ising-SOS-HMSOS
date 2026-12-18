-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCouplingConvergence
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationGlue

/-! # The finite-window reconstruction application

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The joint and diagonal statements identify the laws.
The proper-lift result and finite-cylinder support provide the
inputs to the deterministic marked-window realization step.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The positive Palm mass in the exact joint statement is also positive
in the probability-measure convention used by reconstruction. -/
theorem hmsosCommonDiagonalConverges_palm_pos (β θ₁ θ₂ : ℝ)
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (h : HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q) :
    0 < Q (physicalPalmCylinder HmsosCommonDecoration) := by
  have hh : 0 < ((Q (physicalPalmCylinder HmsosCommonDecoration) : NNReal) : ℝ) := by
    simpa only [Measure.real, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.coe_toReal] using h.1
  exact_mod_cast hh

/-- The exact source statements yield one compatible physical coupling to
which every admissible sequence converges on every finite window.
The finite-volume representation includes wrapping atoms. A separate
window-realization premise supplies admissible limiting marks. This is the
convergence portion of the reconstruction application, not its
stationarity and ergodicity portion. -/
theorem hmsosPhysicalLocalLimit_localConvergence_of_joint_and_diagonal
    (hjoint : HmsosJointDiagonalLimitStatement) (hwindow : HmsosJointWindowRealization) (hdiagonal : HmsosDiagonalGffStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ hβ : 0 < β, ∃ μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)),
        ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
          ∀ F : Finset HexCoord,
            Tendsto (fun k => (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
                (hmsosPhysicalPairWindow F)) atTop (𝓝 (μ.map (hmsosPhysicalPairWindow F))) := by
  obtain ⟨βj,hβj,hj⟩ := hjoint θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨βd,hβd,hd⟩ := hdiagonal θ₁ θ₂ hθ₁ hθ₂
  refine ⟨max βj βd, lt_of_lt_of_le hβj (le_max_left _ _), ?_⟩
  intro β hβ
  have hβpos : 0 < β := lt_of_lt_of_le hβj ((le_max_left _ _).trans hβ)
  obtain ⟨observe,ho,Q,hQ,hunique⟩ := hj β ((le_max_left _ _).trans hβ)
  obtain ⟨L,hmix,hL,hρ,hgff⟩ := hd β ((le_max_right _ _).trans hβ)
  let M₀ : PlaneHoneycombMatching := ⟨fun _ => 2,fun _ _ _ => rfl,fun _ => rfl⟩
  refine ⟨hβpos,hmsosDecodedPhysicalCoupling Q,?_⟩
  intro n Θ₁ Θ₂ hw F
  have hconv := hQ.2.2 hβpos n Θ₁ Θ₂ hw
  have hmarg := hmsosPhysicalLocalLimit_referenceMarginal β θ₁ θ₂ hβpos n Θ₁ Θ₂ hw
    (fun k => observe (n k) (Θ₁ k) (Θ₂ k)) Q hconv.1 L hL
  have hvalid := hmsosValidPlanarDiagonalData_ae_of_window_realization
    hwindow β θ₁ θ₂ hβpos hθ₁ hθ₂ n Θ₁ Θ₂ hw observe ho Q hQ.1 hQ.2 M₀ L hmarg
  exact hmsosPhysicalLocalLimit_couplingWindowConvergence observe ho β hβpos n Θ₁ Θ₂ θ₁ θ₂
    hθ₁ hw M₀ Q hvalid L hmarg
    (hmsosCommonDiagonalConverges_palm_pos β θ₁ θ₂ observe Q hQ.2) hconv.2 F

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosCommonDiagonalConverges_palm_pos`

```lean
theorem hmsosCommonDiagonalConverges_palm_pos (β θ₁ θ₂ : ℝ)
 (observe: ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
 (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (h: HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q):
 0 < Q (physicalPalmCylinder HmsosCommonDecoration)
```

### `hmsosPhysicalLocalLimit_localConvergence_of_joint_and_diagonal`

```lean
theorem hmsosPhysicalLocalLimit_localConvergence_of_joint_and_diagonal
 (hjoint: HmsosJointDiagonalLimitStatement) (hwindow: HmsosJointWindowRealization) (hdiagonal: HmsosDiagonalGffStatement)
 (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂):
 ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
 ∃ hβ : 0 < β, ∃ μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)),
 ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
 ∀ F: Finset HexCoord,
 Tendsto (fun k => (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
 (hmsosPhysicalPairWindow F)) atTop (𝓝 (μ.map (hmsosPhysicalPairWindow F)))
```

-/
