-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVFourierProbes
public import TiltedIsing.Impl.Reference.GMT20UVGaussianTransfer
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarSmoothing

/-! # Continuum UV input for the native density comparison

Manuscript Lemma 5.49 [`lem:gaussian-uv-input`]. The position coefficients are the signed
relative-position measures of the connected logarithm in canonical units.
The upper Fourier carrier is used for the entire band, and one occurrence
is pinned before taking total variation. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The periodization of the normalized Gaussian of width `w`. -/
noncomputable def nativeUVTorusPotential (L w : ℝ) (hL : 0 < L) (hw : 0 < w) :
    ReferenceUVSquareTorus L → ℂ :=
  fun z => referencePlanar_widthTorusPotential (L / w) w (div_pos hL hw) hw
    (cast (congrArg ReferenceUVSquareTorus (mul_div_cancel₀ L hw.ne').symm) z)

/-- The `u^r` coefficient of the `(f,m)` ordered kernel. The bottom scale is
`h`, the top scale is `M`, and the two source species are indexed by `Bool`. -/
noncomputable def nativeUVCoefficient {f m : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (w : ℝ) (hw : 0 < w)
    (h M r : ℕ) (χ : Fin m → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin m) : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ :=
  referenceUV_torusCoefficient (r := r) L hL (nativeUVTorusPotential L w hL hw)
    χ α M h (M - h) j

/-- The shortest spanning-tree length using only the observed sites. -/
noncomputable def nativeUVTreeLength {X : Type*} [PseudoMetricSpace X] (s : Finset X) : ℝ :=
  sInf {t | ∃ T : SimpleGraph {x // x ∈ s},
    T.IsTree ∧ t = referenceUV_steinerTreeCost s T}

/-- The weight in Lemma 5.49 [`lem:gaussian-uv-input`], with line cost equal to the square
root of the metric distance and with coincident occurrences counted once. -/
noncomputable def nativeUVWeight {I X : Type*} [Fintype I] [PseudoMetricSpace X]
    (c : ℝ) (x : I → X) : ℝ≥0∞ := by
  classical
  let s := Finset.univ.image x
  exact ENNReal.ofReal ((1 + Metric.diam (s : Set X))^2 *
    Real.exp (c * nativeUVTreeLength s))

/-- Weighted variation summed over the ordered chirality and field labels. -/
noncomputable def nativeUVFamilyMass {f m : ℕ}
    (weight : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℝ≥0∞)
    (W : (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ∑ χ, ∑ α, ∫⁻ x, weight x ∂(W χ α).variation

/-- The zero-source vacuum logarithm per unit translation area. -/
noncomputable def nativeUVVacuumCoefficient (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (h M r : ℕ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * grassmannScalarPart _
    (diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL h M M]
      (referenceDensityTorusInteraction L hL M 1
        (referenceUV_potentialFourier L (nativeUVTorusPotential L w hL hw))) r)

/-- Variation of a scalar shell increment. The zero-source case uses
the signed vacuum increment divided by the torus area. -/
noncomputable def nativeUVScalarShellMass (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (c : ℝ) (h M m r : ℕ) : ℝ≥0∞ :=
  if hm : 0 < m then
    let j : Fin 0 ⊕ Fin m := .inr ⟨0, hm⟩
    nativeUVFamilyMass (fun x => nativeUVWeight c (referenceUV_toSquareTorus L ∘ x))
      (fun χ α => nativeUVCoefficient L hL w hw (h - 1) M r χ α j -
        nativeUVCoefficient L hL w hw h M r χ α j)
  else
    ‖nativeUVVacuumCoefficient L w hL hw (h - 1) M r -
      nativeUVVacuumCoefficient L w hL hw h M r‖ₑ

/-- The signed quadratic scalar convolved in one variable with the same
Gaussian. The output is lifted to the centered relative-position cell. -/
noncomputable def nativeUVSmoothed (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (M r : ℕ) (χ : Fin 2 → Bool) :
    VectorMeasure (ℝ × ℝ) ℂ :=
  let v := nativeUVTorusPotential L w hL hw
  let μ := (nativeUVCoefficient L hL w hw 0 M r χ Fin.elim0 (.inr 1)).map
    (referenceUV_torusScalarDisplacement L)
  (volume.withDensityᵥ (referenceUV_torusSmoothScalarMeasure L v μ)).map
    (referenceUV_squareCellLift L)

/-- The bare-unit canonical parameters on the same project cutoff profile. -/
noncomputable def nativeUVParameters : GMT20Parameters :=
  gmt20ProjectParameters 1 0 0 1 1 (by norm_num) zero_lt_one

/-- The ordinary source-free endpoint, tested on the retained native
exterior word using the signed antiperiodic Haar restoration. -/
noncomputable def nativeUVRestartPairing (L : ℝ) [Fact (0 < L)]
    (S : Finset (Fin (4 * irDim 2 L)))
    (W : (Fin S.card → Bool × Bool) →
      VectorMeasure ((Fin S.card ⊕ Fin 0) → ℝ × ℝ) ℂ) : ℂ :=
  ∑ α, ∫ᵛ y, (∫ a : ReferenceUVSquareTorus L,
    let p := (a, y)
    (basis _).coord S (ExteriorAlgebra.ιMulti ℂ S.card (fun i =>
      gmt20NativeUVRetainedPositionProbe nativeUVParameters L (α i)
        (referenceUV_restoreLift L p (.inl i)))) *
      referenceUV_liftSign (referenceUV_restoreLiftImages L p))
      ∂[ContinuousLinearMap.mul ℝ ℂ; W α]

/-- The fixed-period limit and the local infinite-period limit of a
coefficient series. The measures are compared on the same lifted
relative-position space, including the collision diagonals. -/
def NativeUVIteratedLimit {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [Zero X]
    (γ : ℝ) (w₀ : (L : ℝ) → 8 ≤ L → X → ℝ≥0∞) (wPlane : X → ℝ≥0∞)
    (W : (L : ℝ) → 8 ≤ L → ℕ → ℕ → VectorMeasure X ℂ) : Prop :=
  ∃ (U : (L : ℝ) → 8 ≤ L → ℕ → VectorMeasure X ℂ) (V : ℕ → VectorMeasure X ℂ),
    (∀ L hL, Tendsto (fun M => ∑' r, ENNReal.ofReal (γ^r) *
      ∫⁻ x, w₀ L hL x ∂(W L hL M r - U L hL r).variation) atTop (𝓝 0)) ∧
    ∀ R : ℝ, 0 < R → ∀ η : ℝ≥0∞, 0 < η → ∃ L₀ : ℝ, ∀ L (hL : 8 ≤ L), L₀ ≤ L →
      (∑' r, ENNReal.ofReal (γ^r) * ∫⁻ x in Metric.closedBall 0 R,
        wPlane x ∂(U L hL r - V r).variation) < η

/-- Lemma 5.49 [`lem:gaussian-uv-input`] in canonical units. The final projection identifies the
source-free endpoint with the actual native start. The subsequent
`gmt20NativePotential` steps apply `gmt20NativeShellInput` to that start
and `gmt20NativeQuartic` reads the normalized quartic of the same run. -/
def NativeUVInputStatement (w : ℝ) (hw : 0 < w) : Prop :=
  ∀ a : ℝ, 0 < a →
    ∃ b γ c C b' γ' c' : ℝ,
      0 < b' ∧ b' < b ∧ 0 < γ' ∧ γ' < γ ∧ 0 < c' ∧ c' < c ∧ 0 < C ∧
      (∀ (L : ℝ) (hL : 8 ≤ L) (M : ℕ),
        let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
        letI : Fact (0 < L) := ⟨hp⟩
        let A (d : ℝ) (f m r : ℕ) : ℝ≥0∞ :=
          if hf : 2 ≤ f then nativeUVFamilyMass
            (fun x => nativeUVWeight d (referenceUV_toSquareTorus L ∘ x))
            (fun (χ : Fin m → Bool) (α : Fin f → Bool × Bool) =>
              nativeUVCoefficient L hp w hw 0 M r χ α (.inl ⟨0, by omega⟩))
          else 0
        (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f * b^m) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) * A c f m r) ≤ ENNReal.ofReal C ∧
        (∀ u : ℂ, ‖u‖ ≤ γ' →
          (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal ((a/2)^f * b'^m) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A c' f m (r+1)) ≤
            ENNReal.ofReal (C * ‖u‖)) ∧
        ∀ h m : ℕ, 1 ≤ h → h ≤ M →
          (∑' r : ℕ, ENNReal.ofReal (γ^r) * nativeUVScalarShellMass L w hp hw c h M m r) ≤
            ENNReal.ofReal (C * b⁻¹^m * (2 : ℝ)^((h : ℤ) * (2 - (m : ℤ))))) ∧
      (∀ (h f m : ℕ) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin m),
        (2 ≤ f ∨ f = 0 ∧ 3 ≤ m) →
        NativeUVIteratedLimit γ'
          (fun L hL x =>
            letI : Fact (0 < L) := ⟨lt_of_lt_of_le (by norm_num) hL⟩
            nativeUVWeight c' (referenceUV_toSquareTorus L ∘ x))
          (nativeUVWeight c')
          (fun L hL M r =>
            let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
            letI : Fact (0 < L) := ⟨hp⟩
            nativeUVCoefficient L hp w hw h (max h M) r χ α j)) ∧
      (∀ χ : Fin 2 → Bool,
        NativeUVIteratedLimit γ'
          (fun L _ x => ENNReal.ofReal (referenceUV_edgeWeight (c'/2) ‖x‖))
          (fun x => ENNReal.ofReal (referenceUV_edgeWeight (c'/2) ‖x‖))
          (fun L hL M r =>
            let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
            letI : Fact (0 < L) := ⟨hp⟩
            nativeUVSmoothed L w hp hw M r χ)) ∧
      ∀ (L : ℝ) (hL : 8 ≤ L) (u : ℂ), ‖u‖ ≤ γ' →
        let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
        letI : Fact (0 < L) := ⟨hp⟩
        ∀ (S : Finset (Fin (4 * irDim 2 L))) (hS : 2 ≤ S.card),
          (basis _).coord S (gmt20NativeUVRestart nativeUVParameters gmt20ProjectNativeUVProfile
            2 (gmt20NativeUVWidthGaussian w hw) u L) =
            ∑' r : ℕ, u^(r+1) * limUnder atTop (fun M : ℕ =>
              nativeUVRestartPairing L S (fun α =>
                nativeUVCoefficient L hp w hw 0 M (r+1) Fin.elim0 α (.inl ⟨0, by omega⟩)))

end TiltedIsing.Impl.Reference
