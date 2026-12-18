-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferFields
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMoments
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionTransportSlopes

/-! # Physical height transfer statements

Lean forms of the transfer statement of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`].
Their hypotheses differ from those of Proposition 6.6 in the ways listed at
`HmsosPhysicalHeightTransferStatement`.
The two probability height laws are identified with the actual diagonal
and horizontal-face-conditioned pushforwards. This module asserts no
unconditional transfer theorem.

`HmsosPhysicalHeightTransferFidiStatement` below records the finite-test
conclusions of Proposition 6.6. Its diagonal binder is only the finite-test limit
`HasGFFScalingLimit μd σd Ld`, and it is proved unconditionally by
`hmsosPhysicalHeightTransferFidi` in `HmsosPhysicalHeightTransferFidiTheorem.lean`.
`HmsosPhysicalHeightTransferStatement` is a helper with weaker Sobolev thresholds than
Proposition 6.6: it assumes diagonal convergence in local H⁻ˢ for every s > 1 and
concludes physical convergence for every s > 2, whereas Proposition 6.6 and the
paragraph after Theorem 1 [`thm:gff-limits`] use every s > 0. It is a statement only;
no theorem of this release proves it. The local H⁻ˢ conclusions of Proposition 6.6 for
every s > 0 are stated as `HmsosPhysicalHeightTransferLocalStatement` and proved as
`hmsosPhysicalHeightTransferLocal`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers

noncomputable section

/-- Translation of a displacement field without rerooting its values. -/
def hmsosDisplacementShift (z : ℤ × ℤ) (R : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  fun x => R (x + z)

/-- Stationarity and ergodicity of the entire displacement field, as in
§6.1 [`sec:quantitative-coordinate-change`]. No independence from the reference is imposed. -/
def HmsosStationaryErgodicDisplacement (ν : Measure (ℤ × ℤ → ℤ)) : Prop :=
  (∀ z : ℤ × ℤ, MeasurePreserving (hmsosDisplacementShift z) ν ν) ∧
  ∀ E : Set (ℤ × ℤ → ℤ), MeasurableSet E →
    (∀ z : ℤ × ℤ, hmsosDisplacementShift z ⁻¹' E = E) →
      ν E = 0 ∨ ν Eᶜ = 0

/-- Mixing of the diagonal matching law in all directions at infinity.
Proposition 6.6 [`prop:physical-height-transfer`] assumes only a stationary ergodic law with positive
densities, as in Lemma 6.5 [`lem:positive-density-proper-lift`]; the laws to which it is applied are mixing
(Theorem 5.1 [`thm:coefficient-rg`], Corollary 6.14 [`cor:history-joint-diagonal`]). -/
def HmsosMixingLozengeLaw (L : StationaryErgodicLozengeLaw) : Prop :=
  ∀ E F : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching, MeasurableSet E → MeasurableSet F →
    Tendsto (fun z : HexCoord =>
      L.measure.real (E ∩ TiltedIsing.Impl.Dimers.translatePlaneMatching z ⁻¹' F)) cofinite
      (𝓝 (L.measure.real E * L.measure.real F))

/-- The reference-coordinate matrix `A=I-eαᵀ` in Euclidean coordinates,
§6.1 [`sec:quantitative-coordinate-change`]. An equivalence satisfying this formula is just the
source's matrix; this predicate does not replace it by an arbitrary map. -/
def HmsosPhysicalCoordinateMap (L : StationaryErgodicLozengeLaw)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x i, A x i = x i -
    (lozengeOrientationDensity L 0 * x 0 + lozengeOrientationDensity L 1 * x 1)

/-- The actual horizontal-face-conditioned matching measure. The density
is strictly positive on `StationaryErgodicLozengeLaw`, so this is the
ordinary normalized restriction, with no default conditioning branch. -/
def hmsosTransferPalmMeasure (L : StationaryErgodicLozengeLaw) :
    Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  (L.measure {M | M.val (TiltedIsing.Impl.Lozenge.blackVertex 0) = 2})⁻¹ •
    L.measure.restrict {M | M.val (TiltedIsing.Impl.Lozenge.blackVertex 0) = 2}

/-- The common-lift displacement of a joint `(φ, H)` sample. -/
def hmsosTransferDisplacement (p : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)) : ℤ × ℤ → ℤ :=
  fun z => p.2 z - p.1 z

/-- A form of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`],
with weaker Sobolev thresholds: it assumes diagonal convergence in local H⁻ˢ for every
s > 1 and concludes physical convergence for every s > 2, whereas Proposition 6.6 uses
every s > 0. The local conclusions for every s > 0 are
`HmsosPhysicalHeightTransferLocalStatement`; the finite-test version below is proved as
`hmsosPhysicalHeightTransferFidi`.
`μd` and `μφ` are the actual diagonal-height and Palm reference-height
laws, identified by equalities with their pushforwards. These equalities
express the source objects, rather than assumptions about an auxiliary
coordinate error. The hypotheses differ from those of Proposition 6.6 as follows. The mixing
hypothesis `HmsosMixingLozengeLaw` is not assumed in Proposition 6.6. The moment condition
`HmsosDiagonalHeightSecondMoment` expands the paper's bound at lattice vertices to every real
diagonal point (see its docstring). The mean gradients are assumed only at the origin,
`E[φ(eᵢ) - φ(0)] = -ρᵢ/ρ₃` under the horizontal-face law `μφ`, whereas Proposition 6.6 assumes
`E∇ᵢφ(z) = -θᵢ` for all `z`. The diagonal input is a GFF limit of the diagonal height law,
`HmsosHasLocalSobolevGffLimit μd σd Ld 1`, whereas Proposition 6.6 transfers an arbitrary limit `Y`
of the affine diagonal fields in local H⁻ˢ modulo constants, giving `ρ₃⁻¹ Y ∘ A⁻¹`. The almost sure
comparison eq. (6.6) [`eq:reference-coordinate-change`] is not part of this statement. The displacement
hypotheses on the common-lift height are those of Proposition 6.6.

The joint law `Q` allows every correlated common-lift height `H=φ+R`;
only its reference marginal, displacement stationarity/ergodicity, and
finite second moment are required. Its physical marginal is `Q.map snd`.
-/
def HmsosPhysicalHeightTransferStatement : Prop :=
  ∀ L : StationaryErgodicLozengeLaw,
    HmsosMixingLozengeLaw L → HmsosDiagonalHeightSecondMoment L →
    ∀ μd μφ : ProbabilityMeasure (ℤ × ℤ → ℤ),
      (μd : Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight →
      (μφ : Measure (ℤ × ℤ → ℤ)) =
        (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight →
      (∀ i : Fin 2,
        Integrable (fun φ => ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ))
          (μφ : Measure (ℤ × ℤ → ℤ)) ∧
        (∫ φ, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)
          ∂(μφ : Measure (ℤ × ℤ → ℤ))) =
          -lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2) →
      ∀ (σd : ℝ)
        (Ld A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
        HmsosPhysicalCoordinateMap L A →
        HmsosHasLocalSobolevGffLimit μd σd Ld 1 →
          HmsosHasLocalSobolevGffLimit μφ
            (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) 2 ∧
          ∀ Q : ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)),
            (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst =
              (μφ : Measure (ℤ × ℤ → ℤ)) →
            HmsosStationaryErgodicDisplacement
              ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map hmsosTransferDisplacement) →
            Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2)
              (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))) →
            HmsosHasLocalSobolevGffLimit (Q.map Prod.snd)
              (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) 2

/-- The finite-dimensional smooth-test form of Proposition 6.6 [`prop:physical-height-transfer`],
§6.1 [`sec:quantitative-coordinate-change`].
Its hypotheses agree with those of `HmsosPhysicalHeightTransferStatement` above, and so differ
from those of Proposition 6.6 in the ways listed there, except for the
diagonal binder, which is weakened from
`HmsosHasLocalSobolevGffLimit μd σd Ld 1` to `TiltedIsing.HasGFFScalingLimit μd σd Ld`,
i.e. to joint convergence for each finite family of smooth compactly supported
integral-zero tests (the first component of the Sobolev hypothesis). The two
conclusions are likewise reduced to `TiltedIsing.HasGFFScalingLimit`. The local H⁻ˢ
conclusions for every s > 0 are `HmsosPhysicalHeightTransferLocalStatement`.
-/
def HmsosPhysicalHeightTransferFidiStatement : Prop :=
  ∀ L : StationaryErgodicLozengeLaw,
    HmsosMixingLozengeLaw L → HmsosDiagonalHeightSecondMoment L →
    ∀ μd μφ : ProbabilityMeasure (ℤ × ℤ → ℤ),
      (μd : Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight →
      (μφ : Measure (ℤ × ℤ → ℤ)) =
        (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight →
      (∀ i : Fin 2,
        Integrable (fun φ => ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ))
          (μφ : Measure (ℤ × ℤ → ℤ)) ∧
        (∫ φ, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)
          ∂(μφ : Measure (ℤ × ℤ → ℤ))) =
          -lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2) →
      ∀ (σd : ℝ)
        (Ld A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
        HmsosPhysicalCoordinateMap L A →
        TiltedIsing.HasGFFScalingLimit μd σd Ld →
          TiltedIsing.HasGFFScalingLimit μφ
            (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) ∧
          ∀ Q : ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)),
            (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst =
              (μφ : Measure (ℤ × ℤ → ℤ)) →
            HmsosStationaryErgodicDisplacement
              ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map hmsosTransferDisplacement) →
            Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2)
              (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))) →
            TiltedIsing.HasGFFScalingLimit (Q.map Prod.snd)
              (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement — HmsosPhysicalHeightTransferStatement (weaker Sobolev thresholds than Proposition 6.6)

Lean statement, verbatim:

```lean
def HmsosPhysicalHeightTransferStatement: Prop :=
 ∀ L: StationaryErgodicLozengeLaw,
 HmsosMixingLozengeLaw L → HmsosDiagonalHeightSecondMoment L →
 ∀ μd μφ : ProbabilityMeasure (ℤ × ℤ → ℤ),
 (μd: Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight →
 (μφ : Measure (ℤ × ℤ → ℤ)) =
 (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight →
 (∀ i: Fin 2,
 Integrable (fun φ => ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ): ℝ))
 (μφ : Measure (ℤ × ℤ → ℤ)) ∧
 (∫ φ, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ): ℝ)
 ∂(μφ : Measure (ℤ × ℤ → ℤ))) =
 -lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2) →
 ∀ (σd: ℝ)
 (Ld A: EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
 HmsosPhysicalCoordinateMap L A →
 HmsosHasLocalSobolevGffLimit μd σd Ld 1 →
 HmsosHasLocalSobolevGffLimit μφ
 (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) 2 ∧
 ∀ Q: ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)),
 (Q: Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst =
 (μφ : Measure (ℤ × ℤ → ℤ)) →
 HmsosStationaryErgodicDisplacement
 ((Q: Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map hmsosTransferDisplacement) →
 Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ): ℝ) ^ 2)
 (Q: Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))) →
 HmsosHasLocalSobolevGffLimit (Q.map Prod.snd)
 (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) 2
```

* Lemma 6.5 [`lem:positive-density-proper-lift`], assumed in Proposition 6.6 [`prop:physical-height-transfer`], stationary ergodic diagonal law with positive densities: `L` (stationarity, ergodicity, positive densities). The binder `HmsosMixingLozengeLaw L` is a Lean hypothesis that Proposition 6.6 does not assume; the laws to which the paper applies it are mixing.
* §6.1 [`sec:quantitative-coordinate-change`], diagonal height moment: Proposition 6.6 assumes `E|g(x)|² ≤ C log(2+|x|)` at lattice vertices. `HmsosDiagonalHeightSecondMoment L` is an expanded Lean condition: the bound at every real diagonal point (which the proof of Proposition 6.6 [`prop:physical-height-transfer`] derives by affine interpolation and convexity), with integrability and the square-root consequence.
* §6.1 [`sec:quantitative-coordinate-change`], horizontal-face Palm coupling: `μφ` equals the reference-height pushforward of the normalized restriction at orientation 2. `μd` is the diagonal matching-height pushforward of the same `L`.
* §6.1 [`sec:quantitative-coordinate-change`], physical mean gradients: the `∀ i: Fin 2` integrability and equality clause; θ_i is ρ_i/ρ_3.
* §6.1 [`sec:quantitative-coordinate-change`], A=I-eαᵀ: `HmsosPhysicalCoordinateMap L A`. Invertibility is the type of `A`; its formula is imposed exactly.
* §6.1 [`sec:quantitative-coordinate-change`], arbitrary diagonal GFF amplitude and linear map and convergence for every s>1 (Proposition 6.6 uses every s>0): `σd`, `Ld`, and `HmsosHasLocalSobolevGffLimit μd σd Ld 1`.
* §6.1 [`sec:quantitative-coordinate-change`], reference conclusion: the first conjunct, amplitude `σd / lozengeOrientationDensity L 2`, coordinate `(A.symm.trans Ld)`, threshold 2.
* §6.1 [`sec:quantitative-coordinate-change`], any common-lift height φ+R with stationary ergodic L² displacement: `Q`, its `Prod.fst` marginal, its displacement pushforward, and the integrable square. The second marginal is H and the displacement is identically H−φ.
* §6.1 [`sec:quantitative-coordinate-change`], both test and local spectral convergences for every s>2 (Proposition 6.6 gives every s>0): both conclusions use `HmsosHasLocalSobolevGffLimit ... 2`.
* This is a statement with weaker Sobolev thresholds than Proposition 6.6 [`prop:physical-height-transfer`]; it states the transfer and does not prove it.
-/

/-
## Statement — HmsosPhysicalHeightTransferFidiStatement (transfer target)

Lean statement, verbatim:

```lean
def HmsosPhysicalHeightTransferFidiStatement: Prop :=
 ∀ L: StationaryErgodicLozengeLaw,
 HmsosMixingLozengeLaw L → HmsosDiagonalHeightSecondMoment L →
 ∀ μd μφ : ProbabilityMeasure (ℤ × ℤ → ℤ),
 (μd: Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight →
 (μφ : Measure (ℤ × ℤ → ℤ)) =
 (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight →
 (∀ i: Fin 2,
 Integrable (fun φ => ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ): ℝ))
 (μφ : Measure (ℤ × ℤ → ℤ)) ∧
 (∫ φ, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ): ℝ)
 ∂(μφ : Measure (ℤ × ℤ → ℤ))) =
 -lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2) →
 ∀ (σd: ℝ)
 (Ld A: EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
 HmsosPhysicalCoordinateMap L A →
 TiltedIsing.HasGFFScalingLimit μd σd Ld →
 TiltedIsing.HasGFFScalingLimit μφ
 (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) ∧
 ∀ Q: ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)),
 (Q: Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst =
 (μφ : Measure (ℤ × ℤ → ℤ)) →
 HmsosStationaryErgodicDisplacement
 ((Q: Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map hmsosTransferDisplacement) →
 Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ): ℝ) ^ 2)
 (Q: Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))) →
 TiltedIsing.HasGFFScalingLimit (Q.map Prod.snd)
 (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld)
```

* §6.1 [`sec:quantitative-coordinate-change`], source law, Palm pushforwards and mean gradients, together with the Lean mixing hypothesis (not assumed by Proposition 6.6 [`prop:physical-height-transfer`]) and the expanded moment condition: the binders `L`, `HmsosMixingLozengeLaw L`, `HmsosDiagonalHeightSecondMoment L`, `μd`, `μφ`, both pushforward equalities, and the `∀ i: Fin 2` gradient clause are the same as in `HmsosPhysicalHeightTransferStatement`.
* §6.1 [`sec:quantitative-coordinate-change`], source coordinate map `A=I-eαᵀ` with `det A=ρ₃>0`: `HmsosPhysicalCoordinateMap L A`; invertibility is expressed by the linear equivalence type.
* §6.1 [`sec:quantitative-coordinate-change`], diagonal GFF input: `σd`, `Ld`, and the diagonal binder, weakened from `HmsosHasLocalSobolevGffLimit μd σd Ld 1` to its finite-test part `TiltedIsing.HasGFFScalingLimit μd σd Ld`; the conclusions below are likewise finite-test.
* §6.1 [`sec:quantitative-coordinate-change`], reference-height conclusion: first conjunct, `TiltedIsing.HasGFFScalingLimit μφ ...`, with the same amplitude and coordinate map.
* §6.1 [`sec:quantitative-coordinate-change`], arbitrary common-lift law with stationary ergodic square-integrable displacement: `Q`, its first marginal, displacement pushforward, and integrable square are unchanged.
* §6.1 [`sec:quantitative-coordinate-change`], common-lift conclusion: second conjunct, `TiltedIsing.HasGFFScalingLimit (Q.map Prod.snd) ...`, with the same amplitude and coordinate map.
* The finite-test `HasGFFScalingLimit` conclusions are stated here; the local H⁻ˢ conclusions of Proposition 6.6 for every s>0 are `HmsosPhysicalHeightTransferLocalStatement`.
* This specifies the target statement. It is proved by `hmsosPhysicalHeightTransferFidi` (`HmsosPhysicalHeightTransferFidiTheorem.lean`), not by this module.
-/
