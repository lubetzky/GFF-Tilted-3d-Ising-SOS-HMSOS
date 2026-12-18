-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosMilestoneBLeaves
import TiltedIsing.Impl.Transfer.HmsosLeafScalarBorel

/-! # Unique finite-dimensional envelope on the physical HMSOS families -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Height
open Filter MeasureTheory

/-- The unique canonical finite-test envelope at the given compact-domain
constants and matched parameters (Theorem 5.1 [`thm:coefficient-rg`]; §5.4.3 [`sec:physical-matching`]). -/
def HmsosCanonicalEnvelopeFidiAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (Cr s₀ : ℝ) (MP : CoefficientRgMatchedFlowParameters) : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
        ∃! ν : StationaryErgodicLozengeLaw,
          ∃ (w : LiquidHoneycombWeights) (D : AdaptedInfraredCutoffData)
            (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
            HmsosCanonicalMatchedSectorAt K hK hβ hθ MP ν w D O ∧
            (∀ i : Fin 3, lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) ∧
            (∃ response : CoefficientRgBulkSourceResponseData ν,
              response.C ≤ Cr ∧ s₀ ≤ response.s₀) ∧
            ∃ (aStar : ℝ)
              (Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
              HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw ν)
                aStar O.dispersion.AD Ld ∧
              HasGFFScalingLimit (hmsosDiagonalHeightLaw ν)
                (Real.sqrt (aStar / |LinearMap.det O.dispersion.AD.toLinearMap|)) Ld

/-- Clauses (i)–(ii) on the enlarged physical family, with finite-test GFF
convergence and a genuine matched member at the canonical weights
(Theorem 5.1 [`thm:coefficient-rg`]; §5.4.3 [`sec:physical-matching`]). The matched member is returned
explicitly so the spectral and Gaussian conclusions use the same dispersion.
Uniqueness is for the law. The compact constants and `MP` precede temperature. -/
def HmsosCanonicalEnvelopeFidiStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
      ∃ MP : CoefficientRgMatchedFlowParameters, HmsosCanonicalEnvelopeFidiAt K hK Cr s₀ MP

/-- A canonical finite-test envelope and a companion at its selected `MP`. -/
def HmsosCanonicalEnvelopeFidiWith
    (P : ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K → CoefficientRgMatchedFlowParameters → Prop) :
    Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
      ∃ MP : CoefficientRgMatchedFlowParameters, HmsosCanonicalEnvelopeFidiAt K hK Cr s₀ MP ∧ P K hK MP

/-- Forget the additional property of the selected matched parameters. -/
theorem HmsosCanonicalEnvelopeFidiWith.toEnvelope
    {P : ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K → CoefficientRgMatchedFlowParameters → Prop}
    (h : HmsosCanonicalEnvelopeFidiWith P) : HmsosCanonicalEnvelopeFidiStatement := by
  intro K hK
  obtain ⟨Cr, s₀, hCr, hs₀, MP, henv, _⟩ := h K hK
  exact ⟨Cr, s₀, hCr, hs₀, MP, henv⟩

/-- Transfer a companion to another property at the same matched setup. -/
theorem HmsosCanonicalEnvelopeFidiWith.imp
    {P Q : ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K → CoefficientRgMatchedFlowParameters → Prop}
    (h : HmsosCanonicalEnvelopeFidiWith P)
    (hPQ : ∀ K hK MP, P K hK MP → Q K hK MP) : HmsosCanonicalEnvelopeFidiWith Q := by
  intro K hK
  obtain ⟨Cr, s₀, hCr, hs₀, MP, henv, hP⟩ := h K hK
  exact ⟨Cr, s₀, hCr, hs₀, MP, henv, hPQ K hK MP hP⟩

/-- Prescribed-sector uniqueness on the physical cofinal sequences.
The admitted RG limits transport to all physical winding sequences, one
of which identifies the two reference probability measures. -/
theorem hmsosPrescribedSectorLimit_unique
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {β : ℝ} (hb : β ∈ ((FH K hK).slice β).betaRange)
    {θ₁ θ₂ : ℝ} (hθ : (θ₁, θ₂) ∈ K)
    {ν ν' : StationaryErgodicLozengeLaw}
    (hν : CoefficientRgPrescribedSectorLocalLimit ((FH K hK).slice β) hb θ₁ θ₂
      (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) ν)
    (hν' : CoefficientRgPrescribedSectorLocalLimit ((FH K hK).slice β) hb θ₁ θ₂
      (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) ν') :
    ν = ν' := by
  have hi := (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2 hθ
  have hβ : 0 < β := ((FH K hK).slice β).beta_positive β hb
  exact hmsosDiagonalReferenceLimit_unique hβ (hK.2 _ hθ).1 (hK.2 _ hθ).2
    (hmsosDiagonalReferenceLimit_of_prescribedSector (expandedSlopes_positive K hK) hb hi ν hν)
    (hmsosDiagonalReferenceLimit_of_prescribedSector (expandedSlopes_positive K hK) hb hi ν' hν')

/-- The production E supplies the physical finite-dimensional envelope.
The proof recovers uniqueness from the prescribed-sector limits. -/
theorem hmsosCanonicalEnvelopeFidi_of_envelope (h : CoefficientRgEnvelopeStatement) :
    HmsosCanonicalEnvelopeFidiStatement := by
  intro K hK
  obtain ⟨Cr, s₀, hCr, hs₀, MP, β₀, h₀, hL⟩ := HmsosClausesPort K hK h
  refine ⟨Cr, s₀, hCr, hs₀, MP, β₀, h₀, fun β hge hb θ₁ θ₂ hθ => ?_⟩
  obtain ⟨ν, hm, hρ, hp, w, hc, hr, aStar, dispersion, Ld, hdisp, hcov, hG, _⟩ :=
    (hL β hge hb θ₁ θ₂ hθ).exists
  obtain ⟨D, O, rfl, _, hO⟩ := hdisp
  refine ⟨ν, ⟨w, D, O, ⟨hm, hp, hc, hO⟩, hρ, hr, aStar, Ld, hcov, hG⟩, ?_⟩
  intro ν' hν'
  obtain ⟨_, _, _, hν', _⟩ := hν'
  exact hmsosPrescribedSectorLimit_unique K hK hb hθ hν'.2.1 hp

/-- Physical finite-test envelope together with the scalar spectral input
at exactly the matched parameters selected for the envelope. -/
theorem hmsosCanonicalEnvelopeFidiWithSpectrum_of_milestoneBLeaves (h : HmsosMilestoneBLeaves) :
    HmsosCanonicalEnvelopeFidiWith HmsosScalarSpectralDensityAt := by
  intro K hK
  obtain ⟨Cr, s₀, hCr, hs₀, MP, ⟨hspectral, hfidi⟩, βM, hβM, hM⟩ :=
    hmsosCanonicalMatchedSector_of_fixedSector_and_heightInputs
      h.localLeaves.fixedSector h.heightInputs K hK
  refine ⟨Cr, s₀, hCr, hs₀, MP, ?_, hspectral⟩
  obtain ⟨_, _, _, βS, _, _, _, _, hS⟩ := hspectral
  obtain ⟨βG, _, hG⟩ := hfidi
  refine ⟨max (max βM βS) βG,
    hβM.trans_le ((le_max_left βM βS).trans (le_max_left _ _)),
    fun β hge hb θ₁ θ₂ hθ => ?_⟩
  have hMS := (le_max_left (max βM βS) βG).trans hge
  obtain ⟨ν, w, D, O, hO, hρ, hr⟩ := hM β ((le_max_left _ _).trans hMS) hb θ₁ θ₂ hθ
  obtain ⟨aStar, density, hm, hs, _⟩ := hS β ((le_max_right _ _).trans hMS) hb θ₁ θ₂ hθ ν w D O hO
  obtain ⟨Ld, hLd⟩ := exists_hmsosInverseTranspose O.dispersion.AD
  have hcov := hmsosDiagonalCovarianceParameters_of_measurable_scalarSpectralDensity hs hm hLd
  have hg := hG β ((le_max_right _ _).trans hge) hb θ₁ θ₂ hθ ν w D O hO aStar density Ld hs hLd
  refine ⟨ν, ⟨w, D, O, hO, hρ, hr, aStar, Ld, hcov, hg⟩, ?_⟩
  intro ν' hν'
  obtain ⟨_, _, _, hν', _⟩ := hν'
  exact hmsosPrescribedSectorLimit_unique K hK hb hθ hν'.2.1 hO.2.1

/-- Physical finite-test clauses (i)–(ii), the marked envelope bound,
and covariance for every fixed-zero eligible member at the envelope's
selected matched parameters. -/
theorem hmsosEnvelopeAndCovarianceFidi_of_milestoneBLeaves (h : HmsosMilestoneBLeaves) :
    HmsosCanonicalEnvelopeFidiStatement ∧ HmsosEnvelopeWitnessTailLeaf ∧
      HmsosCanonicalEnvelopeFidiWith HmsosEveryMatchedCovarianceFidiAt :=
  let henv := hmsosCanonicalEnvelopeFidiWithSpectrum_of_milestoneBLeaves h
  ⟨henv.toEnvelope, h.localLeaves.envelopeWitnessTail,
    henv.imp fun _ _ _ => hmsosEveryMatchedCovarianceFidiAt_of_spectrum⟩

/-- A canonical envelope gives the universal finite-test GFF leaf. The
prescribed-sector law is the same for any eligible matched member, and
the finite-scale covariance limits identify the Gaussian matrix for
each finite test family. -/
theorem hmsosDimerHeightFidiLeaf_of_canonicalEnvelopeFidi
    (h : HmsosCanonicalEnvelopeFidiStatement) : HmsosDimerHeightFidiLeaf := by
  intro K hK MP
  obtain ⟨_, _, _, _, _, β₀, h₀, henv⟩ := h K hK
  refine ⟨β₀, h₀, fun β hge hb x y hθ ν w D O hO a d L hspec hL => ?_⟩
  obtain ⟨ν', w', D', O', hO', _, _, a', L', hcov', hgff⟩ :=
    (henv β hge hb x y hθ).exists
  have hlaw := hmsosPrescribedSectorLimit_unique K hK hb hθ hO'.2.1 hO.2.1
  subst ν'
  obtain ⟨_, hmeas, _, hspec'⟩ := exists_borel_scalarSpectralDensity_of_scalarSpectralDensity hspec
  have hcov := hmsosDiagonalCovarianceParameters_of_measurable_scalarSpectralDensity hspec' hmeas hL
  intro m f hf
  have hmatrix :
      (Matrix.of fun i j => gffCovariance
        (Real.sqrt (a / |LinearMap.det O.dispersion.AD.toLinearMap|)) L (f i) (f j)) =
      (Matrix.of fun i j => gffCovariance
        (Real.sqrt (a' / |LinearMap.det O'.dispersion.AD.toLinearMap|)) L' (f i) (f j)) := by
    ext i j
    exact tendsto_nhds_unique
      (hcov.2.2 ⟨f i, (hf i).1, (hf i).2.1⟩ ⟨f j, (hf j).1, (hf j).2.1⟩
        (hf i).2.2 (hf j).2.2).2
      (hcov'.2.2 ⟨f i, (hf i).1, (hf i).2.1⟩ ⟨f j, (hf j).1, (hf j).2.1⟩
        (hf i).2.2 (hf j).2.2).2
  let μ := hmsosDiagonalHeightLaw ν
  let HasLimit (Γ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
    Γ.PosSemidef ∧
      TendstoInDistribution
        (fun (k : ℕ+) (h : ℤ × ℤ → ℤ) =>
          (WithLp.toLp 2 (fun j => testPairing μ k (f j) h) : EuclideanSpace ℝ (Fin m)))
        atTop id (fun _ => (μ : Measure (ℤ × ℤ → ℤ)))
        (ProbabilityTheory.multivariateGaussian 0 Γ)
  exact (congrArg HasLimit hmatrix).mpr (hgff m f hf)

end TiltedIsing.Impl.Transfer

end
