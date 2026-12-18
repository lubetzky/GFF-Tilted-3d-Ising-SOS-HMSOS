-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeFixedWordLimit
public import TiltedIsing.Impl.Reference.GMT17NativeQuarticLocalization
public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowGeometry
public import TiltedIsing.Impl.Reference.GMT17NativeBareRooted
import all TiltedIsing.Impl.Reference.GMT17NativeBareRooted
import Mathlib.Tactic

/-! # Stabilization of the native factors on fixed lifted placements

Every fixed proper contour eventually uses the plane coefficient.
For fixed external displacements the seam interpolation weights
eventually equal one. These equalities hold before any sum over
internal positions or contour lengths.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter Topology TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- A fixed contour length is eventually strictly less than the period. -/
theorem contourActivity_eventually_eq_plane (k : ℕ) (α : ℂ) :
    ∀ᶠ n : ℕ in atTop, contourActivity n k α = α ^ (k - 1) := by
  filter_upwards [eventually_ge_atTop k] with n hn
  have h : k < side n := by unfold side; omega
  rw [contourActivity_eq, ite_eq_right h.ne]

/-- Both centered-lift weights of any fixed displacement eventually
equal one, and the displacement lies in the summation cell. -/
theorem relativePositions_eventually_interior (x : Position) :
    ∀ᶠ n : ℕ in atTop, x ∈ relativePositions n ∧ liftWeight n x = 1 := by
  filter_upwards [eventually_ge_atTop (max x.1.natAbs x.2.natAbs)] with n hn
  have h₁ : |x.1| < (n : ℤ) + 2 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show x.1.natAbs < n + 2 from
      (le_max_left ..).trans_lt (hn.trans_lt (by omega)))
  have h₂ : |x.2| < (n : ℤ) + 2 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show x.2.natAbs < n + 2 from
      (le_max_right ..).trans_lt (hn.trans_lt (by omega)))
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp h₁.le),
    Finset.mem_Icc.mpr (abs_le.mp h₂.le)⟩, ?_⟩
  simp [liftWeight, h₁.ne, h₂.ne]

/-- The seam-restored evaluation of a phased site field agrees exactly
with its plane evaluation when both sites are in the fixed box. -/
theorem liftedSiteEvaluation_eq_plane_in_box (n D : ℕ) (hD : D < n + 2)
    (x y : Position) (hx : |x.1| ≤ (D : ℤ) ∧ |x.2| ≤ (D : ℤ))
    (hy : |y.1| ≤ (D : ℤ) ∧ |y.2| ≤ (D : ℤ)) (a : Fin 4) :
    seamSign n y * siteVector n x (fieldIndex (reduceSite n y) a) =
      if x = y then constantSiteVector x a else 0 := by
  classical
  change liftedEvaluation n x y a = _
  rw [liftedEvaluation_eq]
  have he : reduceSite n x = reduceSite n y ↔ x = y :=
    ⟨fun h => reduceSite_injOn_box n D hD hx hy h, congrArg (reduceSite n)⟩
  simp only [he]
  split_ifs with h
  · subst y
    have hs : seamSign n x * seamSign n x = 1 := by unfold seamSign; split_ifs <;> norm_num
    rw [← mul_assoc, hs, one_mul]
  · rfl

/-- The phase-stripped kernel of a plane word at a fixed placement.
Each row corresponds to one of the plaquette or proper contour sites. -/
noncomputable def planeBareWordKernel {k : ℕ} (p : Fin k → Position) (w : Fin k → Leg) : ℂ := by
  classical
  exact ((k.factorial : ℂ)⁻¹ * ∏ i, (fermiPhase (w i).2 (w i).1)⁻¹) *
    (Matrix.of fun i j => if p i = (w j).1 then constantSiteVector (p i) (w j).2 else 0).det

/-- Exact signed identification of the native finite word kernel with
the plane word kernel on the common window. -/
theorem phaseStrippedKernel_bareWord_eq_plane_in_box (n D : ℕ) (hD : D < n + 2)
    {k : ℕ} (p : Fin k → Position) (w : Fin k → Leg)
    (hp : ∀ i, |(p i).1| ≤ (D : ℤ) ∧ |(p i).2| ≤ (D : ℤ))
    (hw : ∀ j, |(w j).1.1| ≤ (D : ℤ) ∧ |(w j).1.2| ≤ (D : ℤ)) :
    phaseStrippedKernel n (ExteriorAlgebra.ιMulti ℂ k (fun i => siteVector n (p i))) w =
      planeBareWordKernel p w := by
  classical
  rw [phaseStrippedKernel_ιMulti]
  unfold planeBareWordKernel
  let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j =>
    siteVector n (p i) (fieldIndex (reduceSite n (w j).1) (w j).2)
  have hA : (Matrix.of fun i j =>
      if p i = (w j).1 then constantSiteVector (p i) (w j).2 else 0) =
      Matrix.of fun i j => seamSign n (w j).1 * A i j := by
    apply Matrix.ext
    intro i j
    exact (liftedSiteEvaluation_eq_plane_in_box n D hD _ _ (hp i) (hw j) (w j).2).symm
  rw [hA, Matrix.det_mul_row]
  simp only [A, div_eq_mul_inv, Finset.prod_mul_distrib]
  ring

/-- On a fixed contour placement, the regulated contour activity and
the prescribed lifts can be included before taking the signed
coefficient limit. The insertion slots retain their order. -/
theorem nativeContourLiftCumulant_tendsto_plane {d e r : ℕ}
    (j : ℕ) (a : Fin d → Leg) (V : Fin r → GaussianExternalAlgebra d e)
    (S : Finset (Fin (2 * e))) (K : Fin r → ℕ) (x : Fin r → Position) (α : ℂ)
    {u : ℕ → ℂ} {z : ℂ} (hu : Tendsto u atTop (𝓝 z)) (hz : ‖z‖ < 1) :
    Tendsto (fun n => (∏ i, contourActivity n (K i) α * liftWeight n (x i)) *
      (monomialBasis e).coord S
        (gaussianCovarianceJointCumulant
          (nativeChargedCovariance n (finiteCovariance n j (u n)))
          (fun i => ExteriorAlgebra.map
            ((firstStepGaussianLinearGeneratorMap (nativeChargedLiftProbes n a)
              (nativeChargedLiftProbes n a)).prodMap
                (LinearMap.id : GeneratorSpace e →ₗ[ℂ] GeneratorSpace e)) (V i)))) atTop
      (𝓝 ((∏ i, α ^ (K i - 1)) * (monomialBasis e).coord S
        (gaussianCovarianceJointCumulant
          (Matrix.of fun s t => planeCovariance j z (a s) (a t) / 2) V))) := by
  have h (i : Fin r) : ∀ᶠ n : ℕ in atTop,
      contourActivity n (K i) α * liftWeight n (x i) = α ^ (K i - 1) := by
    filter_upwards [contourActivity_eventually_eq_plane (K i) α,
      relativePositions_eventually_interior (x i)] with n hn hnx
    rw [hn, hnx.2, mul_one]
  have hprod : ∀ᶠ n : ℕ in atTop,
      (∏ i, contourActivity n (K i) α * liftWeight n (x i)) = ∏ i, α ^ (K i - 1) := by
    filter_upwards [eventually_all.mpr h] with n hn
    exact Finset.prod_congr rfl (fun i _ => hn i)
  exact ((nativeChargedLiftCumulant_tendsto_plane j a V S hu hz).const_mul
    (∏ i, α ^ (K i - 1))).congr' (hprod.mono fun n hn => by dsimp only; rw [hn])

end TiltedIsing.Impl.Reference.GMT17Native
