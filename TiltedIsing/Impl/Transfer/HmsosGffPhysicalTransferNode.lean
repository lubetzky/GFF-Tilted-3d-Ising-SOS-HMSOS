-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferCoordinate
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferMomentInput
public import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiTheorem
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMeanSlopes
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRootedMarginal

/-! # The physical HMSOS GFF transfer, conditional on exact source statements

§6.1 [`sec:quantitative-coordinate-change`]. The Palm, slope, coordinate and coupling
identities use the named source laws and separate marked-window
realization. Logarithmic variance gives the reference height moment.
The finite-test height transfer is no longer a premise: it is
`hmsosPhysicalHeightTransferFidi` (the diagonal binder is the
finite-test part `hgff.1` ).
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Physical transfer for the actual sequence-independent common-root
limit, conditional on the source statements and limiting-window realization.
The variance input is required for the actual reference law. -/
theorem hmsosGffPhysicalTransfer_of_source_statements
    (hjoint : HmsosJointDiagonalLimitStatement) (hwindow : HmsosJointWindowRealization)
    (hmoments : HmsosJointExponentialLimitingMomentsStatement)
    (hdiagonal : HmsosDiagonalGffStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ,0 < β₀ ∧ ∀ β : ℝ,β₀ ≤ β →
      ∃ (L : StationaryErgodicLozengeLaw)
        (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ))),
        HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ ∧
        HmsosDiagonalReferenceLimit β θ₁ θ₂ L ∧
        (∀ i : Fin 3,lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i) ∧
        ∃ (aStar : ℝ) (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
          HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw L) aStar AD Ld ∧
          (LogarithmicHeightVarianceInput L →
            TiltedIsing.HasGFFScalingLimit (μ.map Prod.fst)
              (Real.sqrt (aStar/|LinearMap.det AD.toLinearMap|)/lozengeOrientationDensity L 2)
              ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld) ∧
            TiltedIsing.HasGFFScalingLimit (μ.map Prod.snd)
              (Real.sqrt (aStar/|LinearMap.det AD.toLinearMap|)/lozengeOrientationDensity L 2)
              ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld)) := by
  obtain ⟨βj,hβj,hj⟩ := hjoint θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨βd,hβd,hd⟩ := hdiagonal θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨βm,C,c,c',Cp,hβm,hC,hc,hc',hCp,hmb⟩ := hmoments θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨n,Θ₁,Θ₂,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  refine ⟨max βj (max βd βm),lt_of_lt_of_le hβj (le_max_left _ _),?_⟩
  intro β hβ
  have hjβ := (le_max_left βj (max βd βm)).trans hβ
  have hdβ := (le_max_left βd βm).trans ((le_max_right βj (max βd βm)).trans hβ)
  have hmβ := (le_max_right βd βm).trans ((le_max_right βj (max βd βm)).trans hβ)
  have hβpos : 0 < β := lt_of_lt_of_le hβj hjβ
  obtain ⟨observe,ho,Q,hQ,hunique⟩ := hj β hjβ
  obtain ⟨L,hmix,hL,hρ,aStar,AD,Ld,hparams,hgff⟩ := hd β hdβ
  let M₀ : PlaneHoneycombMatching := ⟨fun _ => 2,fun _ _ _ => rfl,fun _ => rfl⟩
  have hconv := hQ.2.2 hβpos n Θ₁ Θ₂ hw
  have hmarg := hmsosPhysicalLocalLimit_referenceMarginal β θ₁ θ₂ hβpos n Θ₁ Θ₂ hw
    (fun k => observe (n k) (Θ₁ k) (Θ₂ k)) Q hconv.1 L hL
  have hvalid := hmsosValidPlanarDiagonalData_ae_of_window_realization
    hwindow β θ₁ θ₂ hβpos hθ₁ hθ₂ n Θ₁ Θ₂ hw observe ho Q hQ.1 hQ.2 M₀ L hmarg
  have hpos := hmsosCommonDiagonalConverges_palm_pos β θ₁ θ₂ observe Q hQ.2
  let μ := hmsosDecodedPhysicalCoupling Q
  have hlocal : HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ := by
    intro hβ' n' Θ₁' Θ₂' hw' F
    exact hmsosPhysicalLocalLimit_couplingWindowConvergence observe ho β hβ' n' Θ₁' Θ₂' θ₁ θ₂
      hθ₁ hw' M₀ Q hvalid L hmarg hpos (hQ.2.2 hβ' n' Θ₁' Θ₂' hw').2 F
  have hPalm := hmsosDecodedPhysicalCoupling_referenceLaw M₀ Q hvalid L hmarg hpos
  have hstat := hmsosPhysicalLocalLimit_stationary_of_windowConvergence β hβpos n Θ₁ Θ₂ μ
    (hlocal hβpos n Θ₁ Θ₂ hw)
  have herg := hmsosDecodedPhysicalCoupling_ergodic M₀ Q hQ.1 hvalid L hmarg hpos
  have hb := (hmb β hmβ n Θ₁ Θ₂ hw).2 (hmsosPhysicalCouplingDisplacementLaw μ)
    (hmsosPhysicalCouplingDisplacementLaw_subsequentialLimit β hβpos n Θ₁ Θ₂ μ
      (hlocal hβpos n Θ₁ Θ₂ hw {0}))
  refine ⟨L,μ,hlocal,hL,hρ,aStar,AD,Ld,hparams,?_⟩
  intro hvariance
  have hgrad : ∀ i : Fin 2,
      Integrable (fun φ => ((φ (physicalSlopeBaseStep i)-φ 0 : ℤ) : ℝ))
        (μ.map Prod.fst : Measure (HexCoord → ℤ)) ∧
      (∫ φ, ((φ (physicalSlopeBaseStep i)-φ 0 : ℤ) : ℝ)
        ∂(μ.map Prod.fst : Measure (HexCoord → ℤ))) =
          -lozengeOrientationDensity L i.castSucc/lozengeOrientationDensity L 2 := by
    intro i
    have hPalmP : (μ.map Prod.fst : Measure (HexCoord → ℤ)) =
        (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := hPalm
    rw [hPalmP]
    exact hmsosPalmReference_mean_slopes L i
  have ht := hmsosPhysicalHeightTransferFidi L hmix
    (hmsosGffPhysicalTransfer_heightMoment_of_logarithmicVariance L hvariance)
    (hmsosDiagonalHeightLaw L) (μ.map Prod.fst) rfl hPalm hgrad
    _ Ld (hmsosPhysicalCoordinateEquiv L) (hmsosPhysicalCoordinateEquiv_formula L) hgff.1
  exact ⟨ht.1,ht.2 μ rfl (hmsosPhysicalCoupling_stationaryErgodicDisplacement μ hstat herg)
    (hmsosPhysicalCoupling_square_integrable β μ C c c' Cp hb)⟩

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

### `hmsosGffPhysicalTransfer_of_source_statements`

```lean
theorem hmsosGffPhysicalTransfer_of_source_statements
 (hjoint: HmsosJointDiagonalLimitStatement) (hwindow: HmsosJointWindowRealization)
 (hmoments: HmsosJointExponentialLimitingMomentsStatement)
 (hdiagonal: HmsosDiagonalGffStatement)
 (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂):
 ∃ β₀ : ℝ,0 < β₀ ∧ ∀ β : ℝ,β₀ ≤ β →
 ∃ (L: StationaryErgodicLozengeLaw)
 (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ))),
 HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ ∧
 HmsosDiagonalReferenceLimit β θ₁ θ₂ L ∧
 (∀ i: Fin 3,lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i) ∧
 ∃ (aStar: ℝ) (AD Ld: EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
 HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw L) aStar AD Ld ∧
 (LogarithmicHeightVarianceInput L →
 TiltedIsing.HasGFFScalingLimit (μ.map Prod.fst)
 (Real.sqrt (aStar/|LinearMap.det AD.toLinearMap|)/lozengeOrientationDensity L 2)
 ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld) ∧
 TiltedIsing.HasGFFScalingLimit (μ.map Prod.snd)
 (Real.sqrt (aStar/|LinearMap.det AD.toLinearMap|)/lozengeOrientationDensity L 2)
 ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld))
```

-/

/-!
## Source-clause statement — physical GFF transfer

*: the actual common-root physical limiting law is μ, with `HmsosPhysicalJointLocalLimit`; it is the same unique law as the physical parent by `hmsosPhysicalJointLocalLimit_unique`.
* §6.1 [`sec:quantitative-coordinate-change`]: stationarity, ergodicity and the L² displacement are discharged by the constructed coupling and its exact limiting-moments law, not hypotheses in the conclusion.
* §6.1 [`sec:quantitative-coordinate-change`]: the source coordinate map is `hmsosPhysicalCoordinateEquiv L`; its formula and inverse are proved, not assumed.
* §6.1 [`sec:quantitative-coordinate-change`]: the amplitude is `sqrt(aStar/|det AD|)/ρ₃`, and the coordinate is `A.symm.trans Ld`. `HmsosDiagonalCovarianceParameters` ties these to the diagonal covariance output.
* The physical reference and HMSOS conclusions are both finite-dimensional `HasGFFScalingLimit` statements.
* The source's physical Palm marginal and both mean-gradient requirements are discharged internally by `hmsosDecodedPhysicalCoupling_referenceLaw` and `hmsosPalmReference_mean_slopes`.
* Four source statements and the deterministic marked-window realization appear as helper premises. `LogarithmicHeightVarianceInput L` discharges the second-moment requirement at fixed temperature.
* Positive slopes, the β threshold, and covariance witnesses retain their printed quantifier order. No independent choice of physical coupling is a premise.

This is the transfer helper conditional on those exact statements
and the variance input, not an unconditional theorem.
-/
