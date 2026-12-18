-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceR1Candidate
public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-!
# The native scale-zero connected logarithm on the restricted carrier

At a finite period and UV cutoff the restricted normalized logarithm
is the restriction of the connected cumulant series, with its scalar
coefficient removed. The conversion also supplies the finite vacuum
guard from absolute summability of the same Wick cumulants.
-/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem scalarPart_restrictModes (b c L : ℝ) (W : Alg (irDim b L)) :
    scalarPart (gmt20NativeRestrictModes b c L W) = scalarPart W := by
  have h : (ExteriorAlgebra.algebraMapInv : Alg (irDim c L) →ₐ[ℂ] ℂ).comp
      (gmt20NativeRestrictModes b c L) = ExteriorAlgebra.algebraMapInv := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    unfold gmt20NativeRestrictModes
    simp [ExteriorAlgebra.algebraMapInv]
  simp only [scalarPart_apply, ← AlgHom.comp_apply, h]

private theorem normalizedLog_eq_sum_range {d : ℕ} (W : Alg d) (hW : scalarPart W ≠ 0)
    {n : ℕ} (hn : 4 * d + 2 ≤ n) :
    logNormalized W = ∑ k ∈ Finset.range n,
      ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) • ((scalarPart W)⁻¹ • W - 1) ^ (k + 1) := by
  have h0 : scalarPart ((scalarPart W)⁻¹ • W - 1) = 0 := by
    rw [map_sub, map_smul, scalarPart_one, smul_eq_mul, inv_mul_cancel₀ hW, sub_self]
  unfold logNormalized
  refine Finset.sum_subset (Finset.range_mono hn) fun k _ hk => ?_
  rw [pow_eq_zero_of_scalarPart_eq_zero_of_le h0 (by simp only [Finset.mem_range, not_lt] at hk; omega),
    smul_zero]

private theorem logNormalized_restrictModes (b c L : ℝ) (W : Alg (irDim b L))
    (hW : scalarPart W ≠ 0) :
    logNormalized (gmt20NativeRestrictModes b c L W) =
      gmt20NativeRestrictModes b c L (logNormalized W) := by
  let n := max (4 * irDim b L + 2) (4 * irDim c L + 2)
  have hRW : scalarPart (gmt20NativeRestrictModes b c L W) ≠ 0 := by
    rwa [scalarPart_restrictModes]
  rw [normalizedLog_eq_sum_range _ hRW (n := n) (le_max_right _ _),
    normalizedLog_eq_sum_range _ hW (n := n) (le_max_left _ _)]
  simp only [map_sum, map_smul, map_pow, map_sub, map_one, scalarPart_restrictModes]

private theorem scalarPart_nativeUVExponent (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ) :
    scalarPart (substitute (gmt20NativeUVVertex P χ v g L N)) = 0 := by
  have h (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      scalarPart (if χ.cutoff P L N n = 0 then (0 : Alg (irDim (gmt20NativeUVRadius N) L))
        else phiMode (gmt20NativeUVRadius N) L p n w) = 0 := by
    split_ifs <;> simp [scalarPart_phiMode]
  simp only [scalarPart_substitute, gmt20NativeUVVertex, map_smul, map_sum, scalarPart_mul, h,
    zero_mul, mul_zero, smul_zero, Finset.sum_const_zero]

/-- For the actual native finite UV weight, absolute summability of the
unrestricted connected cumulant coefficients gives a nonzero vacuum and
the exact normalized logarithm on the retained carrier. -/
theorem gmt20NativeUVLog_eq_connected_of_summable
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ)
    (hSum : ∀ S, Summable fun r => ‖(basis _).coord S (stepLogCoefficient
      (gmt20NativeUVCovariance P χ c L N) (substitute (gmt20NativeUVVertex P χ v g L N)) r)‖) :
    let b := gmt20NativeUVRadius N
    let C := gmt20NativeUVCovariance P χ c L N
    let X := substitute (gmt20NativeUVVertex P χ v g L N)
    let A := stepLogSum C X
    scalarPart (gmt20NativeUVWeight P χ c v g L N) = Complex.exp (scalarPart A) ∧
      scalarPart (gmt20NativeUVWeight P χ c v g L N) ≠ 0 ∧
      logNormalized (gmt20NativeUVWeight P χ c v g L N) =
        gmt20NativeRestrictModes b c L (A - algebraMap ℂ (Alg (irDim b L)) (scalarPart A)) := by
  intro b C X A
  have hs : scalarPart X = 0 := scalarPart_nativeUVExponent P χ v g L N
  obtain ⟨hW, hLog⟩ := partialWick_expTrunc_of_summable C hs hSum
  have hNZ : scalarPart (partialWick C (expTrunc X)) ≠ 0 := by
    rw [hW]
    exact Complex.exp_ne_zero _
  change scalarPart (gmt20NativeRestrictModes b c L (partialWick C (expTrunc X))) = _ ∧
    scalarPart (gmt20NativeRestrictModes b c L (partialWick C (expTrunc X))) ≠ 0 ∧
    logNormalized (gmt20NativeRestrictModes b c L (partialWick C (expTrunc X))) = _
  rw [scalarPart_restrictModes, logNormalized_restrictModes _ _ _ _ hNZ, hLog]
  exact ⟨hW, hNZ, rfl⟩

/-- The connected coefficient at a specified order for the same finite
weight is the ordered Wick cumulant divided by the coupling factorial. -/
theorem gmt20NativeUV_stepLogCoefficient_eq_cumulant
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ) (r : ℕ) :
    let C := gmt20NativeUVCovariance P χ c L N
    let X := substitute (gmt20NativeUVVertex P χ v g L N)
    gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L (stepLogCoefficient C X r) =
      ((r.factorial : ℂ)⁻¹) •
        gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
          (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun _ : Fin r => splitAlg X))) := by
  intro C X
  rw [stepLogCoefficient_eq_cumulant, map_smul, map_smul]

end TiltedIsing.Impl.Reference

