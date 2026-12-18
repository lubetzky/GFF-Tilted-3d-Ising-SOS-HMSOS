-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.RG.DefsAnalytic
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement

/-!
# Source-level child statements for `thm:coefficient-rg`

The declarations in this file are Props, not proofs of the analytic results.
They use the finite completion, exact-sector, local-convergence, mixing,
source-functional, and frozen /GFF carriers already established above.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

local instance coefficientRgChildMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- Source moment generating function for a finite set of plane edge marks,
evaluated under the positive canonical completion on a torus. Edge marks
are reduced through the quotient map, Theorem 5.39 [`thm:canonical-local-limit`]. -/
noncomputable def coefficientRgCanonicalSourceMgf
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) : ℂ := by
  classical
  let P := coefficientRgCanonicalLaw F hβ hξ T hT w hne
  exact ∑ M : RGTorusPerfectEdgeMatching T,
    Complex.ofReal (P M).toReal * Complex.exp
      (∑ e : {e : CoefficientRgEdge // e ∈ E},
        A e * (if rgTorusPerfectMatchingOrientationAt M
          (quotientHex (rgPeriodLattice T.basis) (blackVertex e.1.1)) = e.1.2
          then 1 else 0))

/-- A nonempty compact set of positive slopes with the neighborhood condition. -/
def NearDomain (F : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  ∃ K : Set (ℝ × ℝ), CompactPositiveSlopes K ∧ K.Nonempty ∧
    K ⊆ F.parameterRange ∧ CoefficientRgContainsDiagonalTori F K

/-- The compact-uniform canonical estimate at rate `κ` (Theorem 5.39 [`thm:canonical-local-limit`]). The constants are chosen before the temperature and
the weight in the compact set. -/
def CanonicalAtRate (F : TemperatureIndexedFamily (ℝ × ℝ)) (κ : ℝ) : Prop :=
  ∀ W : CoefficientRgCompactLiquidWeightSet,
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
    ∃ rE CE : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < rE E) ∧ (∀ E, 0 < CE E) ∧
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (hβ : β ∈ (F.slice β).betaRange) →
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange),
      ∀ w ∈ W.weights,
      ∃ ν : StationaryErgodicLozengeLaw,
        HmsosMixingLozengeLaw ν ∧
        CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
          (coefficientRgMemSliceParameterRange F hξ β) w ν ∧
        ∃ response : CoefficientRgBulkSourceResponseData ν,
          response.C ≤ Cr ∧ s₀ ≤ response.s₀ ∧
          ∀ E : Finset CoefficientRgEdge,
            rE E ≤ (response.sourceFunctional E).radius ∧
            ∀ (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ (F.slice β).tori),
              Tendsto (fun k : ℕ+ => ((T k).scale : ℕ)) atTop atTop →
              ∃ hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)),
                (∀ (S : Finset HexVertex)
                    (η : {v : HexVertex // v ∈ S} → Fin 3),
                  Tendsto (fun k : ℕ+ =>
                    coefficientRgCanonicalCylinderMass
                      (coefficientRgCanonicalLaw (F.slice β) hβ
                        (coefficientRgMemSliceParameterRange F hξ β) (T k) (hT k) w (hne k))
                      S η) atTop
                    (𝓝 (ν.measure.real {M : PlaneHoneycombMatching |
                      ∀ v : {v : HexVertex // v ∈ S}, M.val v.1 = η v}))) ∧
                ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ rE E →
                  ∀ k : ℕ+,
                    ‖coefficientRgCanonicalSourceMgf (F.slice β) hβ
                        (coefficientRgMemSliceParameterRange F hξ β) (T k)
                        (hT k) w (hne k) E A -
                      Complex.exp ((response.sourceFunctional E).limit A)‖ ≤
                      CE E * Real.rpow ((T k).scale : ℝ) (-κ)

/-- The scoped canonical target at the rate needed for the source's
one-fifth Hölder estimate (§5.5.2 [`sec:finite-volume-sources`]). -/
def CanonicalHalfNear : Prop :=
  ∀ F, NearDomain F → CanonicalAtRate F (1 / 2)

/-- The normalized density-simplex point determined by two positive winding
slopes, Theorem 5.44 [`thm:fixed-sector-limit`]. -/
noncomputable def coefficientRgOpenDensityOfSlopes (θ₁ θ₂ : ℝ)
    (hθ : 0 < θ₁ ∧ 0 < θ₂) : OpenDensitySimplex := by
  let d : ℝ := 1 + θ₁ + θ₂
  have hd : 0 < d := by dsimp [d]; linarith
  refine ⟨coefficientRgDensity θ₁ θ₂, ?_⟩
  constructor
  · intro i
    fin_cases i
    · simpa [coefficientRgDensity, d] using div_pos hθ.1 hd
    · simpa [coefficientRgDensity, d] using div_pos hθ.2 hd
    · simpa [coefficientRgDensity, d] using div_pos zero_lt_one hd
  · have hsum : (∑ i : Fin 3, coefficientRgDensity θ₁ θ₂ i) = 1 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [coefficientRgDensity]
      have hden : 1 + θ₁ + θ₂ ≠ 0 := ne_of_gt (by linarith)
      field_simp [hden]
      ring
    exact hsum

/-- The source temperature scale from Lemma 5.27 [`lem:moving-first-integration`]: `dβ = C exp(-c β^(2/5))`. -/
def coefficientRgMovingScale (C c β : ℝ) : ℝ :=
  C * Real.exp (-c * Real.rpow β (2 / 5 : ℝ))

/-- Theorem 5.44 [`thm:fixed-sector-limit`]. The unique limiting law is
chosen before the approximating windings, making it independent of the
sequence. Its density is the normalized slope, and it is a canonical law
with log weights within `C dβ` of the free ratios; its edge cumulants are
the bulk source coefficients. The family is temperature indexed and contains
the diagonal tori under consideration (`def:rg-admissible`). -/
def CoefficientRgFixedSectorLimitStatement
    (F : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  ∀ (K : Set (ℝ × ℝ))
      (hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
      (hKrange : K ⊆ F.parameterRange),
    CoefficientRgContainsDiagonalTori F K →
    ∃ C₀ c₀ C₁ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
    ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
        ∃! ν : StationaryErgodicLozengeLaw,
          HmsosMixingLozengeLaw ν ∧
          (∀ i : Fin 3,
            lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) ∧
          CoefficientRgPrescribedSectorLocalLimit (F.slice β) hβ θ₁ θ₂
            (coefficientRgSlopeMemSlice hKrange hθ β) ν ∧
          ∃ w : LiquidHoneycombWeights,
            CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
              (coefficientRgSlopeMemSlice hKrange hθ β) w ν ∧
            (let ρ := coefficientRgOpenDensityOfSlopes θ₁ θ₂
                (hK.2 (θ₁, θ₂) hθ)
             ∀ i j : Fin 3,
               |Real.log (coefficientRgLiquidEdgeWeight w i /
                     coefficientRgLiquidEdgeWeight w j) -
                   Real.log (freeWeights ρ i / freeWeights ρ j)| ≤
                 C₁ * coefficientRgMovingScale C₀ c₀ β) ∧
            ∃ response : CoefficientRgBulkSourceResponseData ν,
              response.C ≤ Cr ∧ s₀ ≤ response.s₀

/-- Centered height at a lattice coordinate in a probability law on rooted
height functions. -/
noncomputable def coefficientRgCenteredHeight
    (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (x : ℤ × ℤ)
    (h : ℤ × ℤ → ℤ) : ℝ :=
  (h x : ℝ) - ∫ g, (g x : ℝ) ∂(μ : Measure (ℤ × ℤ → ℤ))

/-- Logarithmic variance clause of Corollary 5.57 [`cor:height-covariance-limit`]. -/
def CoefficientRgLogHeightVariance
    (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (aStar : ℝ)
    (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℤ × ℤ,
    Integrable (fun h => (coefficientRgCenteredHeight μ x h) ^ 2)
      (μ : Measure (ℤ × ℤ → ℤ)) ∧
    |(∫ h, (coefficientRgCenteredHeight μ x h) ^ 2
          ∂(μ : Measure (ℤ × ℤ → ℤ))) -
      aStar / (Real.pi * |LinearMap.det AD.toLinearMap|) *
        Real.log (2 + ‖Ld (WithLp.toLp 2
          (fun i => if i = 0 then (x.1 : ℝ) else (x.2 : ℝ)))‖)| ≤ C

/-- Tightness of centered rescaled heights in the local topology modulo
constants, without asserting a Gaussian limit, Corollary 5.57 [`cor:height-covariance-limit`]. -/
def CoefficientRgCenteredHeightTightness
    (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) : Prop :=
  ∀ s : ℝ, 1 < s → ∀ η : HmsosUnitTest,
    ∃ X : ℕ+ → (ℤ × ℤ → ℤ) → HmsosLocalSobolevField s η,
      (∀ k h, HmsosRealizesTestPairing (μ : Measure _) k h (X k h)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ K : Set (HmsosLocalSobolevField s η), IsCompact K ∧
          ∀ k : ℕ+,
            (μ.map (X k) : Measure (HmsosLocalSobolevField s η)) Kᶜ ≤
              ENNReal.ofReal ε

/-- A weaker form of Corollary 5.57 [`cor:height-covariance-limit`]: logarithmic variance,
the exact smooth integral-zero test covariance, the inverse-transpose matrix
identification, positive `a_*`, and local tightness only for `s > 1` (the corollary gives
tightness in `H^{-s}_loc` for every `s > 0`). The
matrix `A_D` is the matched linear dispersion at the canonical weights of
the law (every matched dispersion, §5.4.3 [`sec:physical-matching`]; §5.7.2 [`sec:height-covariance`]). -/
def CoefficientRgHeightCovarianceLimitStatement : Prop :=
  ∀ (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
      (_hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
      (hKrange : K ⊆ F.parameterRange),
    CoefficientRgContainsDiagonalTori F K →
    ∀ MP : CoefficientRgMatchedFlowParameters,
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (hβ : β ∈ (F.slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
        ∀ ν : StationaryErgodicLozengeLaw,
          HmsosMixingLozengeLaw ν →
          CoefficientRgPrescribedSectorLocalLimit (F.slice β) hβ θ₁ θ₂
            (coefficientRgSlopeMemSlice hKrange hθ β) ν →
          ∀ w : LiquidHoneycombWeights,
          CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
            (coefficientRgSlopeMemSlice hKrange hθ β) w ν →
          ∀ dispersion : CoefficientRgMatchedLinearDispersion,
          CoefficientRgMatchedDispersionAt (F.slice β) β hβ θ₁ θ₂
            (coefficientRgSlopeMemSlice hKrange hθ β) MP w dispersion →
          ∃ (aStar : ℝ)
            (Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
            HmsosDiagonalCovarianceParameters
              (hmsosDiagonalHeightLaw ν) aStar dispersion.AD Ld ∧
            CoefficientRgLogHeightVariance
              (hmsosDiagonalHeightLaw ν) aStar dispersion.AD Ld ∧
            CoefficientRgCenteredHeightTightness (hmsosDiagonalHeightLaw ν)

/-- A weaker form of Theorem 5.58 [`thm:dimer-height-gff`]: the fixed-sector dimer law
at every positive slope has the GFF limit with the covariance normalization
from Corollary 5.57 [`cor:height-covariance-limit`], jointly on smooth zero-integral tests
and in local `H^{-s}` modulo constants only for `s > 1` (Theorem 5.58 gives every `s > 0`).
The matrix `A_D` is
the matched linear dispersion at the canonical weights of the law. -/
def CoefficientRgDimerHeightGffStatement : Prop :=
  ∀ (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
      (_hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
      (hKrange : K ⊆ F.parameterRange),
    CoefficientRgContainsDiagonalTori F K →
    ∀ MP : CoefficientRgMatchedFlowParameters,
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (hβ : β ∈ (F.slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
        ∀ ν : StationaryErgodicLozengeLaw,
          HmsosMixingLozengeLaw ν →
          (∀ i : Fin 3,
            lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) →
          CoefficientRgPrescribedSectorLocalLimit (F.slice β) hβ θ₁ θ₂
            (coefficientRgSlopeMemSlice hKrange hθ β) ν →
          ∀ w : LiquidHoneycombWeights,
          CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
            (coefficientRgSlopeMemSlice hKrange hθ β) w ν →
          ∀ dispersion : CoefficientRgMatchedLinearDispersion,
          CoefficientRgMatchedDispersionAt (F.slice β) β hβ θ₁ θ₂
            (coefficientRgSlopeMemSlice hKrange hθ β) MP w dispersion →
          ∃ (aStar : ℝ)
            (Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
            HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw ν)
              aStar dispersion.AD Ld ∧
            TiltedIsing.HasGFFScalingLimit
              (hmsosDiagonalHeightLaw ν)
              (Real.sqrt (aStar / |LinearMap.det dispersion.AD.toLinearMap|)) Ld ∧
            CoefficientRgCenteredHeightTightness (hmsosDiagonalHeightLaw ν) ∧
            HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw ν)
              (Real.sqrt (aStar / |LinearMap.det dispersion.AD.toLinearMap|)) Ld 1

/-- The two witness-tail bounds of `thm:interacting-witness-tail` at one
temperature slice with a prescribed right-hand side `bound s`: the expected
marked witness count under the canonical completion at every slope of `K`
and every weight of the compact set `W`, and the marked event probability
under the exact-sector laws, for all tori of period at least `n₀`, all
roots and all `s ≥ 1` (Theorem 5.48 [`thm:interacting-witness-tail`]). -/
def CoefficientRgWitnessTailBoundAt
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    (K : Set (ℝ × ℝ)) (hKrange : K ⊆ F.parameterRange)
    (W : CoefficientRgCompactLiquidWeightSet)
    (marked : RGMarkedWitnessBounds F) (bound : ℕ → ℝ) (n₀ : ℕ) : Prop :=
  (∀ T (hT : T ∈ F.tori), n₀ ≤ (T.scale : ℕ) →
    ∀ θ : ℝ × ℝ, (hθ : θ ∈ K) →
    ∀ w ∈ W.weights,
      ∃ hne : Nonempty (RGTorusPerfectEdgeMatching T),
        ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
          ∀ s : ℕ, 1 ≤ s →
            ∑ M : RGTorusPerfectEdgeMatching T,
              ((coefficientRgCanonicalLaw F hβ (hKrange hθ) T hT w hne M).toReal) *
                interactingWitnessCount (marked.marked β θ T hT) x s M.1 ≤ bound s) ∧
  (∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
    (hθ : (((Θ₁ : ℕ) : ℝ) / (n : ℕ),
      ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K) →
    (hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori) →
    let θ : ℝ × ℝ := (((Θ₁ : ℕ) : ℝ) / (n : ℕ),
      ((Θ₂ : ℕ) : ℝ) / (n : ℕ))
    let hξ : θ ∈ F.parameterRange := hKrange hθ
    let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
    ∃ hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M =
        coefficientRgDiagonalCounts n Θ₁ Θ₂,
      ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
        ∀ s : ℕ, 1 ≤ s →
          coefficientRgPMFEventMass
            (coefficientRgSectorLaw F hβ hξ T
              (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag)
              (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk)
            (fun M => coefficientRgMarkedTailEvent marked hβ hξ T
              (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag)
              x s M) ≤ bound s)

/-- Theorem 5.48 [`thm:interacting-witness-tail`]. The compact slope set,
the fixed compact set of liquid weights and the marked family precede the
constants; the torus threshold `n₀ = n₀(β, K)` follows `β`. The
polynomial consequence has constants `C_q` uniform in `β`. Both retain all
`x, s` and the marked family, including zero-activity and noncontractible
witnesses. -/
def CoefficientRgInteractingWitnessTailStatement
    (F : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  ∀ (K : Set (ℝ × ℝ))
      (_hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
      (hKrange : K ⊆ F.parameterRange)
      (W : CoefficientRgCompactLiquidWeightSet)
      (marked : CoefficientRgMarkedFamily F),
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧
        (∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
          ∃ n₀ : ℕ,
            CoefficientRgWitnessTailBoundAt (F.slice β) hβ K
              (fun _ hp => coefficientRgSlopeMemSlice hKrange hp β) W (marked.slice β)
              (fun s => C * Real.exp (-c * max (s : ℝ) ((F.slice β).fatSize β))) n₀) ∧
        ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧
          ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
            ∃ n₀ : ℕ,
              CoefficientRgWitnessTailBoundAt (F.slice β) hβ K
                (fun _ hp => coefficientRgSlopeMemSlice hKrange hp β) W (marked.slice β)
                (fun s => Cq * Real.rpow (1 + (s : ℝ)) (-q)) n₀

end

end TiltedIsing.Impl.RG

/-! ## Statements

The verbatim Lean statements follow (copied from the declarations above; the
declarations are the source of truth).

#### Verbatim: `CoefficientRgFixedSectorLimitStatement`

```lean
def CoefficientRgFixedSectorLimitStatement
 (F: TemperatureIndexedFamily (ℝ × ℝ)): Prop :=
 ∀ (K: Set (ℝ × ℝ))
 (hK: TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
 (hKrange: K ⊆ F.parameterRange),
 CoefficientRgContainsDiagonalTori F K →
 ∃ C₀ c₀ C₁ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧
 ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
 ∃ β₀ : ℝ, 0 < β₀ ∧
 ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
 ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
 ∃! ν : StationaryErgodicLozengeLaw,
 HmsosMixingLozengeLaw ν ∧
 (∀ i: Fin 3,
 lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) ∧
 CoefficientRgPrescribedSectorLocalLimit (F.slice β) hβ θ₁ θ₂
 (coefficientRgSlopeMemSlice hKrange hθ β) ν ∧
 ∃ w: LiquidHoneycombWeights,
 CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
 (coefficientRgSlopeMemSlice hKrange hθ β) w ν ∧
 (let ρ := coefficientRgOpenDensityOfSlopes θ₁ θ₂
 (hK.2 (θ₁, θ₂) hθ)
 ∀ i j: Fin 3,
 |Real.log (coefficientRgLiquidEdgeWeight w i /
 coefficientRgLiquidEdgeWeight w j) -
 Real.log (freeWeights ρ i / freeWeights ρ j)| ≤
 C₁ * coefficientRgMovingScale C₀ c₀ β) ∧
 ∃ response: CoefficientRgBulkSourceResponseData ν,
 response.C ≤ Cr ∧ s₀ ≤ response.s₀
```

#### Verbatim: `CoefficientRgHeightCovarianceLimitStatement`

```lean
def CoefficientRgHeightCovarianceLimitStatement: Prop :=
 ∀ (F: TemperatureIndexedFamily (ℝ × ℝ)) (K: Set (ℝ × ℝ))
 (_hK: TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
 (hKrange: K ⊆ F.parameterRange),
 CoefficientRgContainsDiagonalTori F K →
 ∀ MP: CoefficientRgMatchedFlowParameters,
 ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
 (hβ : β ∈ (F.slice β).betaRange) →
 ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
 ∀ ν : StationaryErgodicLozengeLaw,
 HmsosMixingLozengeLaw ν →
 CoefficientRgPrescribedSectorLocalLimit (F.slice β) hβ θ₁ θ₂
 (coefficientRgSlopeMemSlice hKrange hθ β) ν →
 ∀ w: LiquidHoneycombWeights,
 CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
 (coefficientRgSlopeMemSlice hKrange hθ β) w ν →
 ∀ dispersion: CoefficientRgMatchedLinearDispersion,
 CoefficientRgMatchedDispersionAt (F.slice β) β hβ θ₁ θ₂
 (coefficientRgSlopeMemSlice hKrange hθ β) MP w dispersion →
 ∃ (aStar: ℝ)
 (Ld: EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
 HmsosDiagonalCovarianceParameters
 (hmsosDiagonalHeightLaw ν) aStar dispersion.AD Ld ∧
 CoefficientRgLogHeightVariance
 (hmsosDiagonalHeightLaw ν) aStar dispersion.AD Ld ∧
 CoefficientRgCenteredHeightTightness (hmsosDiagonalHeightLaw ν)
```

#### Verbatim: `CoefficientRgDimerHeightGffStatement`

```lean
def CoefficientRgDimerHeightGffStatement: Prop :=
 ∀ (F: TemperatureIndexedFamily (ℝ × ℝ)) (K: Set (ℝ × ℝ))
 (_hK: TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
 (hKrange: K ⊆ F.parameterRange),
 CoefficientRgContainsDiagonalTori F K →
 ∀ MP: CoefficientRgMatchedFlowParameters,
 ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
 (hβ : β ∈ (F.slice β).betaRange) →
 ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
 ∀ ν : StationaryErgodicLozengeLaw,
 HmsosMixingLozengeLaw ν →
 (∀ i: Fin 3,
 lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) →
 CoefficientRgPrescribedSectorLocalLimit (F.slice β) hβ θ₁ θ₂
 (coefficientRgSlopeMemSlice hKrange hθ β) ν →
 ∀ w: LiquidHoneycombWeights,
 CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
 (coefficientRgSlopeMemSlice hKrange hθ β) w ν →
 ∀ dispersion: CoefficientRgMatchedLinearDispersion,
 CoefficientRgMatchedDispersionAt (F.slice β) β hβ θ₁ θ₂
 (coefficientRgSlopeMemSlice hKrange hθ β) MP w dispersion →
 ∃ (aStar: ℝ)
 (Ld: EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
 HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw ν)
 aStar dispersion.AD Ld ∧
 TiltedIsing.HasGFFScalingLimit
 (hmsosDiagonalHeightLaw ν)
 (Real.sqrt (aStar / |LinearMap.det dispersion.AD.toLinearMap|)) Ld ∧
 CoefficientRgCenteredHeightTightness (hmsosDiagonalHeightLaw ν) ∧
 HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw ν)
 (Real.sqrt (aStar / |LinearMap.det dispersion.AD.toLinearMap|)) Ld 1
```

#### Verbatim: `CoefficientRgWitnessTailBoundAt`

```lean
def CoefficientRgWitnessTailBoundAt
 (F: RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
 (K: Set (ℝ × ℝ)) (hKrange: K ⊆ F.parameterRange)
 (W: CoefficientRgCompactLiquidWeightSet)
 (marked: RGMarkedWitnessBounds F) (bound: ℕ → ℝ) (n₀ : ℕ): Prop :=
 (∀ T (hT: T ∈ F.tori), n₀ ≤ (T.scale: ℕ) →
 ∀ θ : ℝ × ℝ, (hθ : θ ∈ K) →
 ∀ w ∈ W.weights,
 ∃ hne: Nonempty (RGTorusPerfectEdgeMatching T),
 ∀ x: QuotientHexVertex (rgPeriodLattice T.basis),
 ∀ s: ℕ, 1 ≤ s →
 ∑ M: RGTorusPerfectEdgeMatching T,
 ((coefficientRgCanonicalLaw F hβ (hKrange hθ) T hT w hne M).toReal) *
 interactingWitnessCount (marked.marked β θ T hT) x s M.1 ≤ bound s) ∧
 (∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 (hθ : (((Θ₁ : ℕ): ℝ) / (n: ℕ),
 ((Θ₂ : ℕ): ℝ) / (n: ℕ)) ∈ K) →
 (hdiag: (n, Θ₁, Θ₂) ∈ F.diagonalTori) →
 let θ : ℝ × ℝ := (((Θ₁ : ℕ): ℝ) / (n: ℕ),
 ((Θ₂ : ℕ): ℝ) / (n: ℕ))
 let hξ : θ ∈ F.parameterRange := hKrange hθ
 let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
 ∃ hk: ∃ M: RGTorusPerfectEdgeMatching T,
 rgTorusPerfectMatchingOrientationCounts M =
 coefficientRgDiagonalCounts n Θ₁ Θ₂,
 ∀ x: QuotientHexVertex (rgPeriodLattice T.basis),
 ∀ s: ℕ, 1 ≤ s →
 coefficientRgPMFEventMass
 (coefficientRgSectorLaw F hβ hξ T
 (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag)
 (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk)
 (fun M => coefficientRgMarkedTailEvent marked hβ hξ T
 (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag)
 x s M) ≤ bound s)
```

#### Verbatim: `CoefficientRgInteractingWitnessTailStatement`

```lean
def CoefficientRgInteractingWitnessTailStatement
 (F: TemperatureIndexedFamily (ℝ × ℝ)): Prop :=
 ∀ (K: Set (ℝ × ℝ))
 (_hK: TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
 (hKrange: K ⊆ F.parameterRange)
 (W: CoefficientRgCompactLiquidWeightSet)
 (marked: CoefficientRgMarkedFamily F),
 ∃ C c: ℝ, 0 < C ∧ 0 < c ∧
 ∃ β₀ : ℝ, 0 < β₀ ∧
 (∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
 ∃ n₀ : ℕ,
 CoefficientRgWitnessTailBoundAt (F.slice β) hβ K
 (fun _ hp => coefficientRgSlopeMemSlice hKrange hp β) W (marked.slice β)
 (fun s => C * Real.exp (-c * max (s: ℝ) ((F.slice β).fatSize β))) n₀) ∧
 ∀ q: ℝ, 0 < q → ∃ Cq: ℝ, 0 < Cq ∧
 ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
 ∃ n₀ : ℕ,
 CoefficientRgWitnessTailBoundAt (F.slice β) hβ K
 (fun _ hp => coefficientRgSlopeMemSlice hKrange hp β) W (marked.slice β)
 (fun s => Cq * Real.rpow (1 + (s: ℝ)) (-q)) n₀

end
```

### `CoefficientRgFixedSectorLimitStatement` — Theorem 5.44 [`thm:fixed-sector-limit`]

* Temperature-indexed family; compact positive slope set inside its range;
 the source premise that the family contains the diagonal tori under
 consideration.
* Uniform constants and temperature scale `C₀, c₀, C₁, β₀` precede `β, θ`.
* The unique law precedes the winding sequences, which are quantified inside
 `CoefficientRgPrescribedSectorLocalLimit` (independence of the windings).
 The former redundant outer quantification over sequences is removed.
* Density, canonical representation, log-weight distance `C₁ dβ` to the
 free ratios, and the source response are explicit.
* "at some `u`
 within `C d_β` of the logarithmic free weight RATIOS" (Theorem 5.44 [`thm:fixed-sector-limit`]) is
 `∀ i j, |log(w_i/w_j) − log(ω̄_i/ω̄_j)| ≤ C₁ dβ`, independent of the two
 normalizations (`LiquidHoneycombWeights`: max = 1; `freeWeights ρ`:
 `ω̄_0 = 1`). The former coordinatewise comparison of `log w_i` with
 `log ω̄_i` was unsatisfiable when a free ratio exceeds one. In the log
 coordinates `u = coefficientRgLogLiquidCoordinates w = (log(w.b/w.a),
 log(w.c/w.a))` this is `‖u − ū(ρ)‖ ≤ C₁ dβ` for the pairs `(1,2)`, `(0,2)`
 (edge index `0 ↦ c`, `1 ↦ b`, `2 ↦ a`, `coefficientRgLiquidEdgeWeight`).

### `CoefficientRgHeightCovarianceLimitStatement` — weaker form of Corollary 5.57 [`cor:height-covariance-limit`]

* Temperature-indexed family, compact slope set, diagonal-tori premise,
 uniform `β₀`, slope; the law with its mixing and fixed-sector limit.
* `A_D` is not an existential matrix
 but the matched linear dispersion at the canonical weights `w` of the law,
 for every matched dispersion (`CoefficientRgMatchedDispersionAt`; the
 matched dispersion need not be unique). The matched flow is tied to the coefficients of `F.slice β` at `(β, (θ₁, θ₂))`.
* Outputs: `a_*` and `L = A_D^{-T}` (in `HmsosDiagonalCovarianceParameters`),
 the logarithmic variance formula, the smooth-test covariance limit and
 local tightness modulo constants only for `s > 1` (the corollary gives every `s > 0`).

### `CoefficientRgDimerHeightGffStatement` — weaker form of Theorem 5.58 [`thm:dimer-height-gff`]

* As the covariance statement, with the density premise; outputs
 `HasGFFScalingLimit` (joint smooth integral-zero tests) and the local
 `H^{-s}` limit only for `s > 1` (`HmsosHasLocalSobolevGffLimit … 1`; Theorem 5.58 gives every
 `s > 0`), with
 `A_D` the matched dispersion at the law's canonical weights.

### `CoefficientRgInteractingWitnessTailStatement` — Theorem 5.48 [`thm:interacting-witness-tail`]

* Compact slope set, its range inclusion, a fixed compact set `W` of liquid
 weights (universal: Theorem 5.48 [`thm:interacting-witness-tail`] takes weights in a compact liquid
 set) and
 the marked family precede `C, c, β₀`.
* `∃ n₀` follows `∀ β` (`n₀ = n₀(β, K)`): Theorem 5.48 [`thm:interacting-witness-tail`] holds for
 all sufficiently large tori.
* The canonical clause bounds the expected witness count, the sector clause
 the marked event probability (`CoefficientRgWitnessTailBoundAt`).
* "In particular … `C_q(1+s)^{-q}` for every q > 0": `C_q` precedes `β`.
-/

end
