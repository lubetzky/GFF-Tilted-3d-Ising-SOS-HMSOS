-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularPinning
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusCoupling
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedFourier
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import Mathlib.MeasureTheory.Group.Integral

/-! # Haar pinning with the surviving Fourier phase -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The phase of the surviving Fourier word for moving the second point
to the origin in central-cell coordinates. -/
@[expose] noncomputable def packet7C3MarkPinPhase (L : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (M : ℕ)
    (u : Finset (Fin (2*Fintype.card (ReferenceDensityTorusFieldMode L hL M))))
    (z : ReferenceUVSquareTorus L) : ℂ :=
  ∏ i ∈ u, packet7C3TranslationWeight L hL M (-referenceUV_squareCellLift L z) i

private theorem packet7C3TwoMarkCumulant_continuous
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (v : (ℤ × ℤ) → ℂ)
    (c : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) → ℂ) (ω : Fin 2 → Bool) :
    Continuous (packet7C3TwoMarkCumulant r L hL M v c ω) := by
  unfold packet7C3TwoMarkCumulant
  apply referenceUV_gaussianCumulant_continuous_of_words
  intro i
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  letI fieldAddGroup : IsTopologicalAddGroup (Algebra n) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI externalAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra n n) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI fieldSMul : ContinuousSMul ℂ (Algebra n) := algebraContinuousSMul _
  letI externalSMul : ContinuousSMul ℂ (GaussianExternalAlgebra n n) := algebraContinuousSMul _
  let F : Algebra n →ₐ[ℂ] GaussianExternalAlgebra n n :=
    referenceUV_externalSubstitution LinearMap.id
  apply F.toLinearMap.continuous_of_finiteDimensional.comp
  let Y (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) : Fin (r+2) → Algebra n :=
    Fin.addCases (fun _ : Fin r => referenceDensityTorusInteraction L hL M 1 v)
      (fun a : Fin 2 => referenceUV_densityOnTorus L hL M (ω a) (![z.1, z.2] a))
  change Continuous (fun z => Y z i)
  refine Fin.addCases (motive := fun j => Continuous (fun z => Y z j)) ?_ ?_ i
  · intro j
    simp only [Y, Fin.addCases_left]
    exact continuous_const
  · intro a
    fin_cases a
    · simpa [Y, Function.comp_def] using
        (referenceUV_densityOnTorus_continuous L hL M (ω 0)).comp
          (continuous_fst : Continuous (Prod.fst : ReferenceUVSquareTorus L ×
            ReferenceUVSquareTorus L → ReferenceUVSquareTorus L))
    · simpa [Y, Function.comp_def] using
        (referenceUV_densityOnTorus_continuous L hL M (ω 1)).comp
          (continuous_snd : Continuous (Prod.snd : ReferenceUVSquareTorus L ×
            ReferenceUVSquareTorus L → ReferenceUVSquareTorus L))

/-- A joint torus test of the two labelled densities, corrected by the
surviving Fourier phase, is the corresponding relative-position test
with the second mark at zero. The free translation contributes exactly
the torus area. -/
theorem packet7C3_twoMarkCumulant_pair_pin
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (v : (ℤ × ℤ) → ℂ)
    (c : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) → ℂ)
    (ω : Fin 2 → Bool) (u : Finset (Fin (2*Fintype.card (ReferenceDensityTorusFieldMode L hL M))))
    (ψ : ReferenceUVSquareTorus L → ℂ) (hψ : Continuous ψ) :
    let T := ReferenceUVSquareTorus L
    let K := fun z => (monomialBasis _).coord u (packet7C3TwoMarkCumulant r L hL M v c ω z)
    (∫ z : T × T, ψ (z.1-z.2) * packet7C3MarkPinPhase L hL M u z.2 * K z) =
      (L : ℂ)^2 * ∫ x : T, ψ x * K (x, 0) := by
  intro T K
  let F (x : T) := ψ x * K (x, 0)
  have hpin (z : T × T) : K (z.1-z.2, 0) = packet7C3MarkPinPhase L hL M u z.2 * K z := by
    let y := referenceUV_squareCellLift L z.2
    have hy : referenceUV_toSquareTorus L (-y) = -z.2 := by
      rw [← referenceUV_squareCellLift_quotient L z.2]
      exact Prod.ext (AddCircle.coe_neg L) (AddCircle.coe_neg L)
    have h := packet7C3_twoMarkCumulant_translate r L hL M v c ω z (-y)
    rw [hy, ← sub_eq_add_neg, add_neg_cancel] at h
    unfold K packet7C3MarkPinPhase
    rw [h, packet7C3Translation, initialEndpoint_diagonal_coordinate]
  have hpair (z : T × T) : ψ (z.1-z.2) * packet7C3MarkPinPhase L hL M u z.2 * K z =
      F (z.1-z.2) := by
    rw [mul_assoc, ← hpin]
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  letI fieldAddGroup : IsTopologicalAddGroup (Algebra n) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI fieldSMul : ContinuousSMul ℂ (Algebra n) := algebraContinuousSMul _
  have hK : Continuous K :=
    ((monomialBasis n).coord u).continuous_of_finiteDimensional.comp
      (packet7C3TwoMarkCumulant_continuous r L hL M v c ω)
  have hF : Continuous F := hψ.mul (hK.comp (continuous_id.prodMk continuous_const))
  have hi : Integrable (fun z : T × T => F (z.1-z.2)) :=
    (hF.comp (continuous_fst.sub continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  haveI : (volume : Measure T).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  simp_rw [hpair]
  change (∫ z : T × T, F (z.1-z.2) ∂(volume : Measure T).prod volume) =
    (L : ℂ)^2 * ∫ x : T, F x
  rw [integral_prod_symm _ hi]
  simp_rw [integral_sub_right_eq_self F]
  rw [integral_const, measureReal_def, referenceUV_squareTorus_haarArea L hL,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Complex.real_smul, Complex.ofReal_pow, F]

end TiltedIsing.Impl.Reference
