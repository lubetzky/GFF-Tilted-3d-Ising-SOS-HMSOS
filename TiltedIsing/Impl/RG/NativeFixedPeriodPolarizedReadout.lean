-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusCoefficient
public import TiltedIsing.Impl.RG.PlaneShellCard
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
public import TiltedIsing.Impl.RG.ReferenceDensityScalarCumulantComparison
public import TiltedIsing.Impl.Reference.C3WardSpatialSource
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import TiltedIsing.Impl.Reference.C3WardProfileInsertion
import TiltedIsing.Impl.RG.ReferenceRunFourSource
import Mathlib.Tactic

/-! # Labelled cumulant readout of the reference polarized coefficient -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FourierTransform SchwartzMap
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

/-- The reference polarized coefficient is its labelled Gaussian cumulant,
with the interaction factorial retained explicitly. -/
theorem referenceDensityTorusPolarizedCoefficient_eq_labelledCumulant
    (L : ℝ) (hL : 0 < L) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)
    {m : ℕ} (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) :
    let K := referenceDensityTorusFullKernel L hL N
    let E := gaussianExpectationLinearMap K
      (referenceDensityTorusFullKernelDet_ne_zero L hL N)
    let X : Fin m ⊕ₗ Fin r → _ := Sum.elim
      (fun i => referenceDensityTorusSourceInsertion L hL N (J i))
      (fun _ : Fin r => referenceDensityTorusInteraction L hL N 1 vHat)
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      (r.factorial : ℂ)⁻¹ * firstSourceCumulantMultilinear E X := by
  classical
  intro K E X
  have hE : E 1 = 1 := by
    dsimp only [E]
    rw [gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  change (r.factorial : ℂ)⁻¹ *
      (firstSourceExternalLogMomentPolynomial
        (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))) = _
  rw [referenceDensityLog_apply E hE X]

/-- The reference polarized coefficient is the empty-coordinate readout of
the full-covariance labelled cumulant, with only the interaction factorial. -/
theorem referenceDensityTorusPolarizedCoefficient_eq_emptyCoordinate
    (L : ℝ) (hL : 0 < L) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)
    {m : ℕ} (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) :
    let n := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let C := referenceDensityTorusFullCovariance L hL N
    let X : Fin m ⊕ₗ Fin r → Grassmann.Algebra n := Sum.elim
      (fun i => referenceDensityTorusSourceInsertion L hL N (J i))
      (fun _ : Fin r => referenceDensityTorusInteraction L hL N 1 vHat)
    let ι := ExteriorAlgebra.map
      (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace 0))
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      (r.factorial : ℂ)⁻¹ *
        (monomialBasis 0).coord ∅
          (gaussianCovarianceJointCumulant C (ι ∘ X)) := by
  classical
  intro n C X ι
  have hC : gaussianCovarianceFunctional C =
      gaussianExpectationLinearMap
        (referenceDensityTorusFullKernel L hL N)
        (referenceDensityTorusFullKernelDet_ne_zero L hL N) := by
    rw [show C =
      (referenceDensityTorusFullKernel L hL N)⁻¹.transpose by
        dsimp only [C, referenceDensityTorusFullKernel]
        exact (referenceDensityTorusFullKernel_inv_transpose L hL N).symm]
    exact gaussianCovarianceFunctional_eq_gaussianExpectation _ _
  have hread := referenceDensityCumulant_coord_empty_eq_scalar
    (d := 0) C X
  rw [hC] at hread
  calc
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
        (r.factorial : ℂ)⁻¹ *
          firstSourceCumulantMultilinear
            (gaussianExpectationLinearMap
              (referenceDensityTorusFullKernel L hL N)
              (referenceDensityTorusFullKernelDet_ne_zero L hL N)) X := by
      exact referenceDensityTorusPolarizedCoefficient_eq_labelledCumulant
        L hL N vHat J r
    _ = (r.factorial : ℂ)⁻¹ *
          (monomialBasis 0).coord ∅
            (gaussianCovarianceJointCumulant C (ι ∘ X)) := by
      rw [← hread]

/-- A finite Ward spatial profile inserts exactly its own finite torus
Fourier source on the common Grassmann carrier. -/
theorem packet7C3WardSpatialProfile_integral_eq_referenceSourceInsertion
    (T : ℝ) [hT : Fact (0 < T)] (M : ℕ) (ω : Bool)
    (S : Finset (ℤ × ℤ)) (a : (ℤ × ℤ) → ℂ) :
    let J := TiltedIsing.Impl.Reference.packet7C3WardSpatialProfile T S a
    let D := referenceDensityTorusDifferenceSet T hT.out (M + 1)
    let F : ReferenceDensityTorusSource := D.image fun p =>
      ⟨ω, p, referenceUV_potentialFourier T J p⟩
    (∫ z : ReferenceUVSquareTorus T,
        J z • referenceUV_densityOnTorus T hT.out (M + 1) ω z) =
      referenceDensityTorusSourceInsertion T hT.out (M + 1) F := by
  classical
  intro J D F
  have hJ : Continuous J :=
    TiltedIsing.Impl.Reference.packet7C3WardSpatialProfile_continuous T S a
  rw [referenceUV_sourceInsertion_integral_eq_fourier T (M + 1) ω J hJ]
  unfold referenceDensityTorusSourceInsertion
  rw [Finset.sum_image (fun p _ q _ hpq => by
    have h := congrArg (fun x : ReferenceDensityTorusSourceTerm => x.momentum) hpq
    exact h)]

namespace Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- A periodized test at the frozen real coupling is the corresponding
single-chirality bare profile insertion. -/
theorem packet9Packet7C3WardTestedDensity_eq_chiralBareProfileInsertion
    (D : AdaptedInfraredCutoffData) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (i : Fin m)
    (u L : ℝ) (hL : 0 < L) (N : ℤ) (ω : ℤˣ) :
    let Jhat (q : ℝ × ℝ) :=
      𝓕 (J i (decide (ω = 1)) : ReferenceSamplingPlane → ℂ)
        ((2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![q.1, q.2] : ReferenceSamplingPlane))
    TiltedIsing.Impl.Reference.packet7C3WardTestedDensity D (u : ℂ) L N ω
        (TiltedIsing.Impl.Reference.packet7C3WardPeriodizedFourier D L Jhat) =
      gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
        (fun w q => if w = ω then
          packet9BareProfileFourier J (packet9InitialDensity D u) i w q else 0) := by
  classical
  intro Jhat
  let P := packet7C3Parameters D
  let n := packet9InitialDensity D u ω
  let U : ℤˣ → ℝ × ℝ → ℂ := fun w q => if w = ω then Jhat q else 0
  let B : ℤˣ → ℝ × ℝ → ℂ := fun w q =>
    if w = ω then packet9BareProfileFourier J (packet9InitialDensity D u) i w q else 0
  have hcal : TiltedIsing.Impl.Reference.packet7C3WardInitialDensity D (u : ℂ) ω = n := by
    rw [packet7C3WardInitialDensity_real]
    rfl
  have hprofile : B = fun w q => n⁻¹ * U w q := by
    funext w q
    by_cases hw : w = ω
    · subst w
      simp [B, U, n, packet9BareProfileFourier, packet9InitialDensity, Jhat]
    · simp [B, U, hw]
  rw [TiltedIsing.Impl.Reference.packet7C3WardTestedDensity_eq_normalizedProfileInsertion
    D (u : ℂ) L hL N ω Jhat,
    hcal]
  change n⁻¹ • gmt20NativeProfileInsertion P packet7C3UVProfile L N U =
    gmt20NativeProfileInsertion P packet7C3UVProfile L N B
  rw [hprofile]
  have hlin := gmt20NativeProfileInsertion_lin P packet7C3UVProfile L N n⁻¹ 0 U 0
  have harg : (fun w q => n⁻¹ * U w q + 0 * (0 : ℤˣ → ℝ × ℝ → ℂ) w q) =
      (fun w q => n⁻¹ * U w q) := by
    funext w q
    simp
  rw [harg] at hlin
  simpa only [zero_smul, add_zero] using hlin.symm

end Weak51

#print referenceDensityTorusPolarizedCoefficient_eq_labelledCumulant
#print referenceDensityTorusPolarizedCoefficient_eq_emptyCoordinate
#print packet7C3WardSpatialProfile_integral_eq_referenceSourceInsertion
#print Weak51.packet9Packet7C3WardTestedDensity_eq_chiralBareProfileInsertion

end TiltedIsing.Impl.RG
