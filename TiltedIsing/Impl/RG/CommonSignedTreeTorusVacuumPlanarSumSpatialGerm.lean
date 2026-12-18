-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMatrixAbsorption
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumCutoffGerm
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEffectiveGaussian
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-! # The normalized vacuum on a finite set of spatial jet generators -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Transfer
open scoped Topology

/-- The determinant from quadratic absorption cancels at each cutoff
on a common finite generator space, including for non-diagonal
covariances and compensators. -/
theorem vacuumPlanarSpatialGerm_eq_absorbed_of_nonzero
    {X : Type*} [TopologicalSpace X] (x₀ : X) {n m : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (B W : Fin n → Fin m → ℂ)
    (C H J : Matrix (Fin m) (Fin m) ℂ) (Z : X → Algebra n)
    (hZ : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x)) :
    let C' (j : Fin 2) := if j = 0 then C else C + H
    let A j := 1 + J.transpose * C' j
    let K j := C' j * (A j)⁻¹
    let site (j : Fin 2) (x : X) := gaussianCovarianceFunctional
      (fast + Matrix.of (fun i k => ∑ a, ∑ b, B i a * K j a b * W k b)) (Z x)
    let Y x := finiteVolumeShellMoment fast LinearMap.id
      (firstStepGaussianLinearGeneratorMap B W) (Z x) * bilinearExp m J
    let V x := finiteVolumeShellMoment C LinearMap.id LinearMap.id (Y x)
    let ratio x := gaussianCovarianceFunctional H
      (IsNilpotent.exp (finiteVolumeConnectedInteraction ((grassmannScalarPart m (V x))⁻¹ • V x)))
    (∀ j, (A j).det ≠ 0) →
    (∀ j, ContinuousAt (site j) x₀) → (∀ j, site j x₀ ≠ 0) →
    (fun x => Complex.log (ratio x / ratio x₀)) =ᶠ[𝓝 x₀]
      fun x => Complex.log (site 1 x / site 1 x₀) - Complex.log (site 0 x / site 0 x₀) := by
  intro C' A K site Y V ratio hdet hcont hn
  let lift := firstStepGaussianLinearGeneratorMap B W
  have hY (j : Fin 2) (x : X) :
      gaussianCovarianceFunctional (C' j) (Y x) = (A j).det * site j x := by
    have h := vacuumPlanarMatrixAbsorption (C' j) J
      (finiteVolumeShellMoment fast LinearMap.id lift (Z x)) (hdet j)
    change _ = (A j).det *
      gaussianCovarianceFunctional (K j) (finiteVolumeShellMoment fast LinearMap.id lift (Z x)) at h
    rw [h]
    congr 1
    have hs := physicalTorusLiftedSiteVacuum_eq_add_covariance fast (K j) lift LinearMap.id
      B W (LinearMap.id_comp lift) (Z x)
    simpa only [ExteriorAlgebra.map_id, AlgHom.id_apply, finiteVolumeShellMoment] using hs
  have hc (j : Fin 2) : ContinuousAt (fun x => gaussianCovarianceFunctional (C' j) (Y x)) x₀ := by
    simp_rw [hY]
    exact (hcont j).const_mul _
  have hz (j : Fin 2) : gaussianCovarianceFunctional (C' j) (Y x₀) ≠ 0 :=
    (hY j x₀).trans_ne (mul_ne_zero (hdet j) (hn j))
  have hC₀ : C' 0 = C := by simp only [C', ite_true]
  have hC₁ : C' 1 = C + H := by
    exact if_neg (by decide : (1 : Fin 2) ≠ 0)
  have hEven : GrassmannEven (bilinearExp m J) := by
    have hnil : IsNilpotent (bilinearForm m J) := ⟨_, bilinearForm_pow_eq_zero J⟩
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, grassmannEven_iff_parityMap,
      IsNilpotent.map_exp hnil, (grassmannEven_iff_parityMap _).mp (bilinearForm_even J)]
  have hg := vacuumCutoffIncrement_basedLog_eq_windowBasedLogs_of_nonzero x₀ fast lift C H Z
    (bilinearExp m J) hZ hEven (hC₀ ▸ hc 0) (hC₁ ▸ hc 1) (hC₀ ▸ hz 0) (hC₁ ▸ hz 1)
  change (fun x => Complex.log (ratio x / ratio x₀)) =ᶠ[𝓝 x₀] _ at hg
  filter_upwards [hg] with x hx
  rw [hx]
  change Complex.log (gaussianCovarianceFunctional (C + H) (Y x) /
      gaussianCovarianceFunctional (C + H) (Y x₀)) -
      Complex.log (gaussianCovarianceFunctional C (Y x) /
        gaussianCovarianceFunctional C (Y x₀)) = _
  rw [← hC₁, ← hC₀]
  simp only [hY, mul_div_mul_left _ _ (hdet 1), mul_div_mul_left _ _ (hdet 0)]

end TiltedIsing.Impl.RG.Packet3

