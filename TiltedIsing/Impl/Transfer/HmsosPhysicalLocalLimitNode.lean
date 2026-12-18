-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMeanSlopes
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRootedMarginal

/-! # The physical HMSOS local limit, conditional on exact source outputs

Theorem 6.17 [`thm:hmsos-physical-local-limit`]. This helper assembles the physical conclusions from
the named source statements and the deterministic limiting-window realization
needed by the decoder.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Source slopes in the two physical base directions. -/
def hmsosPhysicalSlope (θ₁ θ₂ : ℝ) (i : Fin 2) : ℝ := if i = 0 then θ₁ else θ₂

/-- The source orientation counts identify both physical density ratios. -/
theorem hmsosPhysicalDensity_ratios (L : StationaryErgodicLozengeLaw)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hρ : ∀ i : Fin 3,lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i) :
    (∀ i : Fin 2,lozengeOrientationDensity L i.castSucc/lozengeOrientationDensity L 2 =
      hmsosPhysicalSlope θ₁ θ₂ i) ∧
    lozengeOrientationDensity L 0/lozengeOrientationDensity L 2 = θ₁ ∧
    lozengeOrientationDensity L 1/lozengeOrientationDensity L 2 = θ₂ := by
  have hd : 1+θ₁+θ₂ ≠ 0 := ne_of_gt (by linarith)
  have hzero : lozengeOrientationDensity L 0/lozengeOrientationDensity L 2 = θ₁ := by
    rw [hρ 0,hρ 2]
    simp [physicalFaceDensities,div_div,hd]
  have hone : lozengeOrientationDensity L 1/lozengeOrientationDensity L 2 = θ₂ := by
    rw [hρ 1,hρ 2]
    simp [physicalFaceDensities,div_div,hd]
  refine ⟨?_,hzero,hone⟩
  intro i
  fin_cases i
  · exact hzero
  · exact hone

/-- All conclusions of the source physical local-limit theorem on the
actual common-root pair carrier. The first coordinate is φ and the
second is H. Bounds refer to their common-lift displacement. -/
structure HmsosPhysicalLocalLimitProperties (β θ₁ θ₂ C c c' : ℝ) (Cp : ℝ → ℝ)
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ))) : Prop where
  localLimit : HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ
  rooted_marginal : HmsosPhysicalRootedLocalLimit β θ₁ θ₂ (μ.map hmsosPhysicalRootedHeight)
  stationary : ∀ v : HexCoord,MeasurePreserving (hmsosPhysicalPairShift v)
    (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))
  ergodic : ∀ E : Set ((HexCoord → ℤ) × (HexCoord → ℤ)),MeasurableSet E →
    (∀ v,hmsosPhysicalPairShift v ⁻¹' E = E) → (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) E = 0 ∨ (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) Eᶜ = 0
  reference_root : ∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),p.1 0 = 0
  monotone_and_sorting : ∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),
    (∀ x y : ℤ,p.2 (x,y+1) ≤ p.2 (x,y)) ∧
      tetris 0 (occupiedCubeConfiguration p.2) = occupiedCubeConfiguration p.1
  mean_slopes : ∀ i : Fin 2,
    Integrable (fun p => ((p.1 (physicalSlopeBaseStep i)-p.1 0 : ℤ) : ℝ)) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) ∧
    Integrable (fun p => ((p.2 (physicalSlopeBaseStep i)-p.2 0 : ℤ) : ℝ)) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) ∧
    (∫ p, ((p.1 (physicalSlopeBaseStep i)-p.1 0 : ℤ) : ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) = -hmsosPhysicalSlope θ₁ θ₂ i ∧
    (∫ p, ((p.2 (physicalSlopeBaseStep i)-p.2 0 : ℤ) : ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) = -hmsosPhysicalSlope θ₁ θ₂ i
  displacement_bounds : HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp
  displacement_bounds_all_sites : ∀ z : HexCoord,HmsosLimitingDisplacementBounds β
    (μ.map (fun p => hmsosTransferDisplacement p z)) C c c' Cp
  logarithmic : ∃ K : ℝ,0 < K ∧ ∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),
    ∃ B : ℕ,∀ z : HexCoord,|((hmsosTransferDisplacement p z : ℤ) : ℝ)| ≤
      B+K*Real.log (2+physicalBaseRadius z)
  planes : ∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),
    HmsosUniformPhysicalPlaneField θ₁ θ₂ p.1 ∧ HmsosUniformPhysicalPlaneField θ₁ θ₂ p.2

/-- The unique stationary ergodic physical HMSOS local limit, conditional
on the joint, moment, and diagonal-reference statements and window realization.
Physical self-rooted marginal convergence is the compiled consequence
`hmsosPhysicalJointLocalLimit_rootedMarginal` of `localLimit`; its finite
law is exactly `hmsosPhysicalRootedHeightMeasure`.
-/
theorem hmsosPhysicalLocalLimit_of_source_statements
    (hjoint : HmsosJointDiagonalLimitStatement) (hwindow : HmsosJointWindowRealization)
    (hmoments : HmsosJointExponentialLimitingMomentsStatement)
    (hdiagonal : HmsosDiagonalGffStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ C c c' : ℝ,∃ Cp : ℝ → ℝ,
      0 < β₀ ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧ (∀ p : ℝ,0 < p → 0 < Cp p) ∧
      ∀ β : ℝ,β₀ ≤ β → ∃! μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)),
        HmsosPhysicalLocalLimitProperties β θ₁ θ₂ C c c' Cp μ := by
  obtain ⟨βa,hβa,ha⟩ := hmsosPhysicalLocalLimit_apply_reconstruction_of_statements hjoint hwindow hdiagonal θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨βm,C,c,c',Cp,hβm,hC,hc,hc',hCp,hm⟩ := hmoments θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨n,Θ₁,Θ₂,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  refine ⟨max βa βm,C,c,c',Cp,lt_of_lt_of_le hβa (le_max_left _ _),hC,hc,hc',hCp,?_⟩
  intro β hβ
  have hβpos : 0 < β := lt_of_lt_of_le hβa ((le_max_left _ _).trans hβ)
  obtain ⟨L,hmix,hL,hρ,μ,hμ,hunique⟩ := ha β ((le_max_left _ _).trans hβ)
  obtain ⟨hlocal,hstat,herg,hroot,hsort,hPalm⟩ := hμ
  have hb := (hm β ((le_max_right _ _).trans hβ) n Θ₁ Θ₂ hw).2
    (hmsosPhysicalCouplingDisplacementLaw μ)
    (hmsosPhysicalCouplingDisplacementLaw_subsequentialLimit β hβpos n Θ₁ Θ₂ μ
      (hlocal hβpos n Θ₁ Θ₂ hw {0}))
  let a := min (c*β) (c*witnessBudget β)
  have hapos : 0 < a := lt_min (mul_pos hc hβpos) (mul_pos hc (hmsosWitnessBudget_pos hβpos))
  let K := 4/a
  have hK : 0 < K := div_pos (by norm_num) hapos
  have hlog : ∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),∃ B : ℕ,∀ z : HexCoord,
      |((hmsosTransferDisplacement p z : ℤ) : ℝ)| ≤ B+K*Real.log (2+physicalBaseRadius z) :=
    hmsosIntegerField_logarithmic_of_tail (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) hmsosTransferDisplacement
      hmsosTransferDisplacement_measurable (max 1 (2*C)) a K
      (le_trans (by norm_num) (le_max_left _ _)) hapos
      (div_lt_div_of_pos_right (by norm_num) hapos)
      (hmsosPhysicalCoupling_real_tail_at_site β hβpos μ hstat C c c' Cp hC hc hb)
  have hrat := hmsosPhysicalDensity_ratios L θ₁ θ₂ hθ₁ hθ₂ hρ
  have hφplane := hmsosPhysicalCoupling_reference_plane L μ hPalm
  rw [hrat.2.1,hrat.2.2] at hφplane
  have hHplane := physical_reconstruction_plane_transfer_of_logarithmic_displacement
    (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) => fun z => ((hmsosTransferDisplacement p z : ℤ) : ℝ))
    (fun z p => (p.1 z : ℝ)) (fun z p => (p.2 z : ℝ)) θ₁ θ₂
    (by intro z p; simp only [hmsosTransferDisplacement,Int.cast_sub]; ring)
    (hmsosPhysicalCoupling_logarithmic_form μ K hK.le hlog) hφplane
  refine ⟨μ,⟨hlocal,hmsosPhysicalJointLocalLimit_rootedMarginal β θ₁ θ₂ μ hlocal,
    hstat,herg,hroot,hsort,?_,hb,?_,⟨K,hK,hlog⟩,?_⟩,?_⟩
  · intro i
    have hh := hmsosPhysicalCoupling_mean_slopes L μ hPalm hstat β C c c' Cp hb i
    simpa only [neg_div,hrat.1 i] using hh
  · intro z
    rw [hmsosPhysicalCoupling_displacement_site_law μ hstat z]
    exact hb
  · filter_upwards [hφplane,hHplane] with p hφ hH
    exact ⟨hφ,hH⟩
  · intro ν hν
    exact hmsosPhysicalJointLocalLimit_unique β θ₁ θ₂ hβpos hθ₁ hθ₂ ν μ hν.localLimit hlocal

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

### `hmsosPhysicalDensity_ratios`

```lean
theorem hmsosPhysicalDensity_ratios (L: StationaryErgodicLozengeLaw)
 (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
 (hρ : ∀ i: Fin 3,lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i):
 (∀ i: Fin 2,lozengeOrientationDensity L i.castSucc/lozengeOrientationDensity L 2 =
 hmsosPhysicalSlope θ₁ θ₂ i) ∧
 lozengeOrientationDensity L 0/lozengeOrientationDensity L 2 = θ₁ ∧
 lozengeOrientationDensity L 1/lozengeOrientationDensity L 2 = θ₂
```

### `hmsosPhysicalLocalLimit_of_source_statements`

```lean
theorem hmsosPhysicalLocalLimit_of_source_statements
 (hjoint: HmsosJointDiagonalLimitStatement) (hwindow: HmsosJointWindowRealization)
 (hmoments: HmsosJointExponentialLimitingMomentsStatement)
 (hdiagonal: HmsosDiagonalGffStatement)
 (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂):
 ∃ β₀ C c c' : ℝ,∃ Cp: ℝ → ℝ,
 0 < β₀ ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧ (∀ p: ℝ,0 < p → 0 < Cp p) ∧
 ∀ β : ℝ,β₀ ≤ β → ∃! μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)),
 HmsosPhysicalLocalLimitProperties β θ₁ θ₂ C c c' Cp μ
```

-/

/-!
## Source-clause statement — physical local-limit parent

This is the helper conditional on `HmsosJointDiagonalLimitStatement`,
`HmsosJointExponentialLimitingMomentsStatement`, and
`HmsosDiagonalGffStatement`, not an unconditional node registration.
No extra reconstruction premise is present.

Verbatim conclusion carrier:

```lean
structure HmsosPhysicalLocalLimitProperties (β θ₁ θ₂ C c c' : ℝ) (Cp : ℝ → ℝ)
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ))) : Prop where
  localLimit : HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ
  rooted_marginal : HmsosPhysicalRootedLocalLimit β θ₁ θ₂ (μ.map hmsosPhysicalRootedHeight)
  stationary : ∀ v : HexCoord,MeasurePreserving (hmsosPhysicalPairShift v)
    (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))
  ergodic : ∀ E : Set ((HexCoord → ℤ) × (HexCoord → ℤ)),MeasurableSet E →
    (∀ v,hmsosPhysicalPairShift v ⁻¹' E = E) → (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) E = 0 ∨ (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) Eᶜ = 0
  reference_root : ∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),p.1 0 = 0
  monotone_and_sorting : ∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),
    (∀ x y : ℤ,p.2 (x,y+1) ≤ p.2 (x,y)) ∧
      tetris 0 (occupiedCubeConfiguration p.2) = occupiedCubeConfiguration p.1
  mean_slopes : ∀ i : Fin 2,
    Integrable (fun p => ((p.1 (physicalSlopeBaseStep i)-p.1 0 : ℤ) : ℝ)) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) ∧
    Integrable (fun p => ((p.2 (physicalSlopeBaseStep i)-p.2 0 : ℤ) : ℝ)) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) ∧
    (∫ p, ((p.1 (physicalSlopeBaseStep i)-p.1 0 : ℤ) : ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) = -hmsosPhysicalSlope θ₁ θ₂ i ∧
    (∫ p, ((p.2 (physicalSlopeBaseStep i)-p.2 0 : ℤ) : ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) = -hmsosPhysicalSlope θ₁ θ₂ i
  displacement_bounds : HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp
  displacement_bounds_all_sites : ∀ z : HexCoord,HmsosLimitingDisplacementBounds β
    (μ.map (fun p => hmsosTransferDisplacement p z)) C c c' Cp
  logarithmic : ∃ K : ℝ,0 < K ∧ ∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),
    ∃ B : ℕ,∀ z : HexCoord,|((hmsosTransferDisplacement p z : ℤ) : ℝ)| ≤
      B+K*Real.log (2+physicalBaseRadius z)
  planes : ∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),
    HmsosUniformPhysicalPlaneField θ₁ θ₂ p.1 ∧ HmsosUniformPhysicalPlaneField θ₁ θ₂ p.2
```

* Theorem 6.17 [`thm:hmsos-physical-local-limit`]: positive slopes are `θ₁`, `θ₂`, `hθ₁`, `hθ₂`.
* Theorem 6.17 [`thm:hmsos-physical-local-limit`]: sufficiently large β is `∃ β₀`, `0 < β₀`, `∀ β`, `β₀ ≤ β`.
* Theorem 6.17 [`thm:hmsos-physical-local-limit`]: every admissible sequence and every finite physical window are `localLimit`; `reference_root` is φ(0)=0 in the common lift.
* Theorem 6.17 [`thm:hmsos-physical-local-limit`]: the same limit and its uniqueness are `∃! μ`, proved by all finite windows.
* Theorem 6.17 [`thm:hmsos-physical-local-limit`]: common-rerooted physical stationarity and ergodicity are `stationary` and `ergodic`, for `hmsosPhysicalPairShift`.
* Theorem 6.17 [`thm:hmsos-physical-local-limit`]: H−H(0) is `rooted_marginal`; `hmsosPhysicalCommonRootMeasure_rootedHeight` identifies its finite laws with the original physical Gibbs measure. `hmsosPhysicalRootedLocalLimit_unique` proves uniqueness as a whole field law.
* eq. (6.25) [`eq:physical-limit-slopes`]: both integrable gradients and their expectations −θᵢ are `mean_slopes`.
* Theorem 6.17 [`thm:hmsos-physical-local-limit`]: the exact exponential tail and every positive Lᵖ bound are `displacement_bounds`; `displacement_bounds_all_sites` supplies the same constants at every square.
* eq. (6.26) [`eq:physical-displacement-logarithmic`]: `logarithmic` has deterministic K at fixed β and a sample-dependent additive integer B; it is the displayed bound with the physical max norm.
* Theorem 6.17 [`thm:hmsos-physical-local-limit`]: `planes` is the uniform-on-balls limiting plane −θ₁z₁−θ₂z₂ for both fields.
* Theorem 6.17 [`thm:hmsos-physical-local-limit`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]: `monotone_and_sorting` retains the HMSOS height constraint and the whole-configuration T₁H=φ identity. Graph occupancy represents physical heights exactly.
* the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]: the sorting support comes from entire realized finite defects and complete column charge, without a weak-limit passage of infinite sums.

The constants C,c,c′,Cp are chosen before β and the approximating sequence.
The named source statements and deterministic window realization appear in
the helper hypotheses. β-dependent K is scoped at fixed temperature.
-/
