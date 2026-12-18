-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputStatement
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellGram
public import TiltedIsing.Impl.Reference.C3NativeRun

/-! # Continuum UV input with the Appendix C.3 regulator

Lemma 5.49 [`lem:gaussian-uv-input`] in canonical units. The Fourier and occurrence bands
use the same cumulative cutoff at both endpoints. The output measures
retain all ordered field and source positions, including coincident marks.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The Appendix C.3 covariance multiplier of the band `(h,M]`
at a common retained Fourier label. -/
noncomputable def nativeUVC3BandMultiplier (L : ℝ) (h M : ℤ) (ω : Bool)
    (n : ℤ × ℤ) : ℂ :=
  ((nativeUVC3ScaleCutoff L M n - nativeUVC3ScaleCutoff L h n : ℝ) : ℂ) /
    referenceDensityShellDispersion ω (referenceDensityShellMomentum L n)

/-- The same band in Fourier-generator units. -/
noncomputable def nativeUVC3BandCovariance (L : ℝ) (hL : 0 < L)
    (h M : ℤ) (N : ℕ) :
    Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) ℂ :=
  Matrix.diagonal fun i =>
    let n := referenceDensityTorusDecode L hL N i
    (L : ℂ)^2 * nativeUVC3BandMultiplier L h M n.1 n.2.1

/-- The band on pinned position occurrences, with the native Fourier sign. -/
noncomputable def nativeUVC3SpatialBand (L : ℝ) (hL : 0 < L) (h : ℤ)
    (M : ℕ) (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * ∑ n : ReferenceDensityRetainedMode L hL M,
    nativeUVC3BandMultiplier L h M ω n.1 *
      Complex.exp (referenceDensityTorusRawFourierPhase L n.1 x)

/-- The signed position band in the black–white occurrence matrix. -/
noncomputable def nativeUVC3OccurrenceCovariance {q : ℕ}
    (L : ℝ) (hL : 0 < L) (h : ℤ) (M : ℕ)
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j =>
    if χ i = χ' j then -nativeUVC3SpatialBand L hL h M (χ i) (x i - y j) else 0

/-- The ordered coefficient on the same labelled selections as the canonical
UV tree expansion, with the Appendix C.3 contraction at each occurrence. -/
noncomputable def nativeUVC3OrderedCoefficient {r f m : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (h : ℤ) (M : ℕ) (χ : Fin m → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin m) : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ := by
  classical
  exact (((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹) •
    ∑ i ∈ Finset.univ.filter
        (fun s : {s // s ∈ referenceUV_bareSelections r m f} =>
          referenceUV_bareRetainedWord χ s = α),
      let a := referenceUV_bareSelectedCoefficient L v χ i j
      let F x := (monomialBasis a.probeSize).coord a.monomial
        (gaussianCovarianceJointCumulant
          (nativeUVC3OccurrenceCovariance L hL h M a.blackChirality a.whiteChirality
            (a.blackPosition x) (a.whitePosition x))
          (a.occurrences.insertion (gaussianPhysicalSourceVectors id id (a.retainedProbes x))))
      (a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map
        (referenceUV_reanchor j ∘ a.positions)

/-- The symmetrized signed `u^r` coefficient of the Appendix C.3 band. -/
noncomputable def nativeUVC3Coefficient {f m : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (w : ℝ) (hw : 0 < w)
    (h M r : ℕ) (χ : Fin m → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin m) : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient
    (nativeUVC3OrderedCoefficient (r := r) L hL (nativeUVTorusPotential L w hL hw) h M) χ α j

/-- The zero-source vacuum logarithm per unit translation area. -/
noncomputable def nativeUVC3VacuumCoefficient (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (h M r : ℕ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * grassmannScalarPart _
    (diracSuccessiveConnectedCoefficient [-nativeUVC3BandCovariance L hL h M M]
      (referenceDensityTorusInteraction L hL M 1
        (referenceUV_potentialFourier L (nativeUVTorusPotential L w hL hw))) r)

/-- Variation of a scalar shell increment. The zero-source case uses
the signed vacuum increment divided by the torus area. -/
noncomputable def nativeUVC3ScalarShellMass (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (c : ℝ) (h M m r : ℕ) : ℝ≥0∞ :=
  if hm : 0 < m then
    let j : Fin 0 ⊕ Fin m := .inr ⟨0, hm⟩
    nativeUVFamilyMass (fun x => nativeUVWeight c (referenceUV_toSquareTorus L ∘ x))
      (fun χ α => nativeUVC3Coefficient L hL w hw (h - 1) M r χ α j -
        nativeUVC3Coefficient L hL w hw h M r χ α j)
  else
    ‖nativeUVC3VacuumCoefficient L w hL hw (h - 1) M r -
      nativeUVC3VacuumCoefficient L w hL hw h M r‖ₑ

/-- The signed quadratic scalar convolved in one variable with the same
Gaussian. The output is lifted to the centered relative-position cell. -/
noncomputable def nativeUVC3Smoothed (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (M r : ℕ) (χ : Fin 2 → Bool) :
    VectorMeasure (ℝ × ℝ) ℂ :=
  let v := nativeUVTorusPotential L w hL hw
  let μ := (nativeUVC3Coefficient L hL w hw 0 M r χ Fin.elim0 (.inr 1)).map
    (referenceUV_torusScalarDisplacement L)
  (volume.withDensityᵥ (referenceUV_torusSmoothScalarMeasure L v μ)).map
    (referenceUV_squareCellLift L)

/-- The bare-unit canonical parameters on the normalized Appendix C.3 profile. -/
noncomputable def nativeUVC3Parameters : GMT20Parameters :=
  { nativeUVParameters with chi := GMT17Native.chartProfile }

/-- The ordinary source-free endpoint, tested on the retained native
exterior word using the signed antiperiodic Haar restoration. -/
noncomputable def nativeUVC3RestartPairing (L : ℝ) [Fact (0 < L)]
    (S : Finset (Fin (4 * irDim 2 L)))
    (W : (Fin S.card → Bool × Bool) →
      VectorMeasure ((Fin S.card ⊕ Fin 0) → ℝ × ℝ) ℂ) : ℂ :=
  ∑ α, ∫ᵛ y, (∫ a : ReferenceUVSquareTorus L,
    let p := (a, y)
    (basis _).coord S (ExteriorAlgebra.ιMulti ℂ S.card (fun i =>
      gmt20NativeUVRetainedPositionProbe nativeUVC3Parameters L (α i)
        (referenceUV_restoreLift L p (.inl i)))) *
      referenceUV_liftSign (referenceUV_restoreLiftImages L p))
      ∂[ContinuousLinearMap.mul ℝ ℂ; W α]

/-- Lemma 5.49 [`lem:gaussian-uv-input`] in canonical units. The final projection identifies the
source-free endpoint with the actual native start. The subsequent
`gmt20NativePotential` steps apply `gmt20NativeShellInput` to that start
and `gmt20NativeQuartic` reads the normalized quartic of the same run. -/
def NativeUVC3InputStatement (w : ℝ) (hw : 0 < w) : Prop :=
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
              nativeUVC3Coefficient L hp w hw 0 M r χ α (.inl ⟨0, by omega⟩))
          else 0
        (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f * b^m) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) * A c f m r) ≤ ENNReal.ofReal C ∧
        (∀ u : ℂ, ‖u‖ ≤ γ' →
          (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal ((a/2)^f * b'^m) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A c' f m (r+1)) ≤
            ENNReal.ofReal (C * ‖u‖)) ∧
        ∀ h m : ℕ, 1 ≤ h → h ≤ M →
          (∑' r : ℕ, ENNReal.ofReal (γ^r) * nativeUVC3ScalarShellMass L w hp hw c h M m r) ≤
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
            nativeUVC3Coefficient L hp w hw h (max h M) r χ α j)) ∧
      (∀ χ : Fin 2 → Bool,
        NativeUVIteratedLimit γ'
          (fun L _ x => ENNReal.ofReal (referenceUV_edgeWeight (c'/2) ‖x‖))
          (fun x => ENNReal.ofReal (referenceUV_edgeWeight (c'/2) ‖x‖))
          (fun L hL M r =>
            let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
            letI : Fact (0 < L) := ⟨hp⟩
            nativeUVC3Smoothed L w hp hw M r χ)) ∧
      ∀ (L : ℝ) (hL : 8 ≤ L) (u : ℂ), ‖u‖ ≤ γ' →
        let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
        letI : Fact (0 < L) := ⟨hp⟩
        ∀ (S : Finset (Fin (4 * irDim 2 L))) (hS : 2 ≤ S.card),
          (basis _).coord S (gmt20NativeUVRestart nativeUVC3Parameters packet7C3UVProfile
            2 (gmt20NativeUVWidthGaussian w hw) u L) =
            ∑' r : ℕ, u^(r+1) * limUnder atTop (fun M : ℕ =>
              nativeUVC3RestartPairing L S (fun α =>
                nativeUVC3Coefficient L hp w hw 0 M (r+1) Fin.elim0 α (.inl ⟨0, by omega⟩)))

end TiltedIsing.Impl.Reference
