-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCutoff

/-! # Appendix C.3 UV input in fixed length units, uniformly in the Gaussian width

Lemma 5.49 [`lem:gaussian-uv-input`]. The first lower plateau is the unit disk. The upper cutoff
keeps the real dilation induced by the same change of units. The endpoint
bounds and the two cutoff limits use constants uniform on the prescribed
compact set of widths and on the entire upper transition interval.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The band from the canonical lower cutoff to the exact transported top. -/
noncomputable def nativeUVC3TopBandMultiplier (L : ℝ) (t : NativeUVC3TopDilation)
    (h : ℤ) (M : ℕ) (ω : Bool) (n : ℤ × ℤ) : ℂ :=
  ((nativeUVC3TopCutoff L t M n - nativeUVC3ScaleCutoff L h n : ℝ) : ℂ) /
    referenceDensityShellDispersion ω (referenceDensityShellMomentum L n)

/-- The upper band in Fourier-generator units on the carrier for `M+1`. -/
noncomputable def nativeUVC3TopBandCovariance (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) :
    Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1)))) ℂ :=
  Matrix.diagonal fun i =>
    let n := referenceDensityTorusDecode L hL (M+1) i
    (L : ℂ)^2 * nativeUVC3TopBandMultiplier L t h M n.1 n.2.1

/-- The upper band on position occurrences. The carrier contains the
support of the full transported multiplier throughout the transition interval. -/
noncomputable def nativeUVC3TopSpatialBand (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * ∑ n : ReferenceDensityRetainedMode L hL (M+1),
    nativeUVC3TopBandMultiplier L t h M ω n.1 *
      Complex.exp (referenceDensityTorusRawFourierPhase L n.1 x)

/-- The signed occurrence matrix of that band. -/
noncomputable def nativeUVC3TopOccurrenceCovariance {q : ℕ}
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j =>
    if χ i = χ' j then -nativeUVC3TopSpatialBand L hL t h M (χ i) (x i - y j) else 0

/-- The ordered coefficient with the exact transported top. Field and
source positions, factorials and signs are those of the canonical band. -/
noncomputable def nativeUVC3TopOrderedCoefficient {r f m : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin m) :
    VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ := by
  classical
  exact (((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹) •
    ∑ i ∈ Finset.univ.filter
        (fun s : {s // s ∈ referenceUV_bareSelections r m f} =>
          referenceUV_bareRetainedWord χ s = α),
      let a := referenceUV_bareSelectedCoefficient L v χ i j
      let F x := (monomialBasis a.probeSize).coord a.monomial
        (gaussianCovarianceJointCumulant
          (nativeUVC3TopOccurrenceCovariance L hL t h M a.blackChirality a.whiteChirality
            (a.blackPosition x) (a.whitePosition x))
          (a.occurrences.insertion (gaussianPhysicalSourceVectors id id (a.retainedProbes x))))
      (a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map
        (referenceUV_reanchor j ∘ a.positions)

/-- The symmetrized signed coefficient at the transported Gaussian width. -/
noncomputable def nativeUVC3TopCoefficient {f m : ℕ}
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (t : NativeUVC3TopDilation) (h M r : ℕ)
    (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin m) :
    VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient
    (nativeUVC3TopOrderedCoefficient (r := r) L hL (nativeUVTorusPotential L w hL hw)
      t h M) χ α j

/-- The zero-source vacuum coefficient per unit area. -/
noncomputable def nativeUVC3TopVacuumCoefficient (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (t : NativeUVC3TopDilation) (h M r : ℕ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * grassmannScalarPart _
    (diracSuccessiveConnectedCoefficient [-nativeUVC3TopBandCovariance L hL t h M]
      (referenceDensityTorusInteraction L hL (M+1) 1
        (referenceUV_potentialFourier L (nativeUVTorusPotential L w hL hw))) r)

/-- The weighted scalar shell increment with the same transported top
on both sides of the step, including the per-area vacuum when `m = 0`. -/
noncomputable def nativeUVC3TopScalarShellMass (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (t : NativeUVC3TopDilation) (c : ℝ)
    (h M m r : ℕ) : ℝ≥0∞ :=
  let upper : NativeUVC3TopDilation := if h = M + 1 then ⟨1, by norm_num⟩ else t
  let retained := min h M
  if hm : 0 < m then
    let j : Fin 0 ⊕ Fin m := .inr ⟨0, hm⟩
    nativeUVFamilyMass (fun x => nativeUVWeight c (referenceUV_toSquareTorus L ∘ x))
      (fun χ α => nativeUVC3TopCoefficient L w hL hw t (h - 1) M r χ α j -
        nativeUVC3TopCoefficient L w hL hw upper retained M r χ α j)
  else
    ‖nativeUVC3TopVacuumCoefficient L w hL hw t (h - 1) M r -
      nativeUVC3TopVacuumCoefficient L w hL hw upper retained M r‖ₑ

/-- The quadratic scalar with one Gaussian convolution at the transported
width. Its relative position is lifted to the centered cell. -/
noncomputable def nativeUVC3TopSmoothed (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (t : NativeUVC3TopDilation)
    (M r : ℕ) (χ : Fin 2 → Bool) : VectorMeasure (ℝ × ℝ) ℂ :=
  let v := nativeUVTorusPotential L w hL hw
  let μ := (nativeUVC3TopCoefficient L w hL hw t 0 M r χ Fin.elim0 (.inr 1)).map
    (referenceUV_torusScalarDisplacement L)
  (volume.withDensityᵥ (referenceUV_torusSmoothScalarMeasure L v μ)).map
    (referenceUV_squareCellLift L)

/-- UV convergence at each fixed period, followed by local convergence as
the period tends to infinity. The limiting measures may depend on the width.
The UV limit is independent of the real upper dilation, and both error bounds
are uniform in the width. -/
def NativeUVC3UniformIteratedLimit {Width X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [Zero X]
    (γ : ℝ) (w₀ : (L : ℝ) → 8 ≤ L → X → ℝ≥0∞) (wPlane : X → ℝ≥0∞)
    (W : Width → NativeUVC3TopDilation → (L : ℝ) → 8 ≤ L → ℕ → ℕ →
      VectorMeasure X ℂ) : Prop :=
  ∃ (U : Width → (L : ℝ) → 8 ≤ L → ℕ → VectorMeasure X ℂ)
    (V : Width → ℕ → VectorMeasure X ℂ),
    (∀ L hL (η : ℝ≥0∞), 0 < η → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ w t,
      (∑' r, ENNReal.ofReal (γ^r) *
        ∫⁻ x, w₀ L hL x ∂(W w t L hL M r - U w L hL r).variation) < η) ∧
    ∀ R : ℝ, 0 < R → ∀ η : ℝ≥0∞, 0 < η → ∃ L₀ : ℝ, ∀ L (hL : 8 ≤ L), L₀ ≤ L →
      ∀ w, (∑' r, ENNReal.ofReal (γ^r) * ∫⁻ x in Metric.closedBall 0 R,
        wPlane x ∂(U w L hL r - V w r).variation) < η

/-- Lemma 5.49 [`lem:gaussian-uv-input`] after putting the first IR plateau radius at one.
The endpoint and shell constants are chosen after the width set and the
fermion weight, before the width, upper dilation, period, cutoff and source
order. The last clause binds the common UV limit to the native source-free
restart in the fixed length units. -/
def NativeUVC3CompactInputStatement (K : Set ℝ) : Prop :=
  IsCompact K → (hK : K ⊆ Ioi 0) →
  ∀ a : ℝ, 0 < a →
    ∃ b γ c C b' γ' c' : ℝ,
      0 < b' ∧ b' < b ∧ 0 < γ' ∧ γ' < γ ∧ 0 < c' ∧ c' < c ∧ 0 < C ∧
      (∀ (w : K) (t : NativeUVC3TopDilation) (L : ℝ) (hL : 8 ≤ L) (M : ℕ),
        let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
        letI : Fact (0 < L) := ⟨hp⟩
        let A (d : ℝ) (f m r : ℕ) : ℝ≥0∞ :=
          if hf : 2 ≤ f then nativeUVFamilyMass
            (fun x => nativeUVWeight d (referenceUV_toSquareTorus L ∘ x))
            (fun (χ : Fin m → Bool) (α : Fin f → Bool × Bool) =>
              nativeUVC3TopCoefficient L w hp (hK w.property) t 0 M r χ α
                (.inl ⟨0, by omega⟩))
          else 0
        (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f * b^m) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) * A c f m r) ≤ ENNReal.ofReal C ∧
        (∀ u : ℂ, ‖u‖ ≤ γ' →
          (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal ((a/2)^f * b'^m) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A c' f m (r+1)) ≤
            ENNReal.ofReal (C * ‖u‖)) ∧
        ∀ h m : ℕ, 1 ≤ h → h ≤ M + 1 →
          (∑' r : ℕ, ENNReal.ofReal (γ^r) *
            nativeUVC3TopScalarShellMass L w hp (hK w.property) t c h M m r) ≤
            ENNReal.ofReal (C * b⁻¹^m * (2 : ℝ)^((h : ℤ) * (2 - (m : ℤ))))) ∧
      (∀ (h f m : ℕ) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin m),
        (2 ≤ f ∨ f = 0 ∧ 3 ≤ m) →
        NativeUVC3UniformIteratedLimit (Width := K) γ'
          (fun L hL x =>
            letI : Fact (0 < L) := ⟨lt_of_lt_of_le (by norm_num) hL⟩
            nativeUVWeight c' (referenceUV_toSquareTorus L ∘ x))
          (nativeUVWeight c')
          (fun w t L hL M r =>
            let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
            letI : Fact (0 < L) := ⟨hp⟩
            nativeUVC3TopCoefficient L w hp (hK w.property) t h (max h M) r χ α j)) ∧
      (∀ χ : Fin 2 → Bool,
        NativeUVC3UniformIteratedLimit (Width := K) γ'
          (fun _ _ x => ENNReal.ofReal (referenceUV_edgeWeight (c'/2) ‖x‖))
          (fun x => ENNReal.ofReal (referenceUV_edgeWeight (c'/2) ‖x‖))
          (fun w t L hL M r =>
            let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
            letI : Fact (0 < L) := ⟨hp⟩
            nativeUVC3TopSmoothed L w hp (hK w.property) t M r χ)) ∧
      ∀ (w : K) (t : NativeUVC3TopDilation) (L : ℝ) (hL : 8 ≤ L) (u : ℂ), ‖u‖ ≤ γ' →
        let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
        letI : Fact (0 < L) := ⟨hp⟩
        ∀ (S : Finset (Fin (4 * irDim 2 L))) (hS : 2 ≤ S.card),
          (basis _).coord S (gmt20NativeUVRestart nativeUVC3Parameters packet7C3UVProfile
            2 (gmt20NativeUVWidthGaussian w (hK w.property)) u L) =
            ∑' r : ℕ, u^(r+1) * limUnder atTop (fun M : ℕ =>
              nativeUVC3RestartPairing L S (fun α =>
                nativeUVC3TopCoefficient L w hp (hK w.property) t 0 M (r+1) Fin.elim0 α
                  (.inl ⟨0, by omega⟩)))

end TiltedIsing.Impl.Reference
