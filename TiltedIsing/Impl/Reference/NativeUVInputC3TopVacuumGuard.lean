-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3RestartVacuumSum
import all TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import all TiltedIsing.Impl.Reference.GMT20UVVacuumTrace
import all TiltedIsing.Impl.Reference.C3WardNativeAddition
import all TiltedIsing.Impl.Reference.GMT20UVRealVacuum
import TiltedIsing.Impl.Grassmann.ExpAdd
import Mathlib.Tactic

/-! # Vacuum nonvanishing with the transported upper multiplier

The compact-width cluster bound controls the scalar logarithm on the
carrier at scale (M+1), which contains the actual top at dilation (t).
-/

public section

open Set

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock

/-- The finite band vacuum is nonzero uniformly over a compact set of
Gaussian widths, with the actual residual top multiplier on the
enlarged canonical mode carrier. -/
theorem nativeUVC3TopVacuum_ne_zero_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (w : K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (t : NativeUVC3TopDilation) (M : ℕ) (u : ℂ), ‖u‖ ≤ γ →
        let C := -nativeUVC3TopBandCovariance L hL t 0 M
        let V := referenceDensityTorusInteraction L hL (M+1) u
          (referenceUV_potentialFourier L (nativeUVTorusPotential L w hL (hpos w.property)))
        gaussianCovarianceFunctional C (IsNilpotent.exp V) ≠ 0 := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have he : Real.sqrt 1000 * ε ≤ 1 / 64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨γ, hγ, H⟩ := nativeUVC3TopVacuumCoefficient_summable_on_compact K hK hpos ε hε he
  refine ⟨γ, hγ, ?_⟩
  intro w L _ hL hside t M u hu C V
  let m := Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))
  let c (i : Fin m) := C i i
  let E := ExteriorAlgebra.map (gmt20NativeUVExternalGen m)
  let Y := E V
  have hC : Matrix.diagonal c = C := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [c]
    · simp [C, nativeUVC3TopBandCovariance, hij]
  have hV : grassmannScalarPart m V = 0 :=
    (referenceDensityTorusInteraction_even_zeroScalar L hL (M+1) u _).2
  have hE₀ (X : Algebra m) : scalarPart (E X) = grassmannScalarPart m X := by
    simp only [E, scalarPart_eq_algebraMapInv, ← AlgHom.comp_apply,
      augmentation_comp_exteriorMap, grassmannScalarPart_eq_augmentation, AlgHom.toLinearMap_apply]
  have hY : scalarPart Y = 0 := (hE₀ V).trans hV
  have hsub : scalarPart (substitute Y) = 0 := (scalarPart_substitute Y).trans hY
  have hscale : V = u • referenceDensityTorusInteraction L hL (M+1) 1
      (referenceUV_potentialFourier L (nativeUVTorusPotential L w hL (hpos w.property))) := by
    unfold V referenceDensityTorusInteraction
    simp only [Finset.smul_sum, smul_smul, one_mul, mul_assoc]
  have hlog (r : ℕ) :
      scalarPart (stepLogCoefficient c (substitute Y) r) =
        (L : ℂ)^2 * (u^r * nativeUVC3TopVacuumCoefficient L w hL (hpos w.property) t 0 M r) := by
    have h := nativeUVStepLog_eq_colourConnected c V r
    dsimp only at h
    rw [hC] at h
    change stepLogCoefficient c (substitute Y) r = E (diracSuccessiveConnectedCoefficient [C] V r) at h
    rw [h, hE₀, hscale,
      referencePlanar_successiveConnected_smul, map_smul, smul_eq_mul]
    have hL' : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
    simp only [C, nativeUVC3TopVacuumCoefficient, ← mul_assoc, mul_right_comm ((L : ℂ)^2) (u^r),
      mul_inv_cancel₀ hL', one_mul, Nat.cast_zero]
    rfl
  have hs : Summable fun r => ‖scalarPart (stepLogCoefficient c (substitute Y) r)‖ := by
    refine ((H w L hL hside t M u hu).mul_left ‖(L : ℂ)^2‖).congr fun r => ?_
    simp only [hlog, norm_mul]
  have hne := projectedVacuum_nonzero_of_summable (LinearMap.id : Gen m →ₗ[ℂ] Gen m) c
    (substitute Y) hsub (by simpa only [ExteriorAlgebra.map_id, AlgHom.id_apply] using hs)
  simp only [ExteriorAlgebra.map_id, AlgHom.id_apply] at hne
  have hE : expTrunc Y = E (IsNilpotent.exp V) := by
    rw [expTrunc_eq_exp hY]
    have hn := grassmannEven_zeroScalar_isNilpotent V
      (referenceDensityTorusInteraction_even_zeroScalar L hL (M+1) u _).1 hV
    exact (hn.map_exp E).symm
  have hsubExp : expTrunc (substitute Y) = substitute (expTrunc Y) := by
    simp only [expTrunc, map_sum, map_smul, map_pow]
  rwa [hsubExp, hE, nativeVacuum_after_substitute, hC] at hne

end TiltedIsing.Impl.Reference
