-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneRunningRatio
public import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
public import TiltedIsing.Impl.Reference.GMT17NativeFiniteStep
public import TiltedIsing.Impl.Reference.GMT17NativeChargedRows
import TiltedIsing.Impl.Reference.GMT17NativeCovariancePeriods
import TiltedIsing.Impl.Reference.GMT17NativeTwistedLifts
import Mathlib.Tactic

/-! # Period limits of finite native Wick data

At a fixed placement there are finitely many covariance entries.
The native skew Wick recursion and the charged determinant cumulant
are continuous in these entries. This supplies the pointwise part of
the fixed-scale connected limit on a fixed finite set of lifted sites.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter Topology TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

private theorem wickMoment_tendsto_of_entries {ι : Type*} {F : Filter ι}
    {C : ι → Leg → Leg → ℂ} {D : Leg → Leg → ℂ}
    (h : ∀ a b, Tendsto (fun i => C i a b) F (𝓝 (D a b))) (k : ℕ) (w : List Leg) :
    Tendsto (fun i => wickMoment (C i) k w) F (𝓝 (wickMoment D k w)) := by
  induction k generalizing w with
  | zero =>
    cases w <;> simpa only [wickMoment] using tendsto_const_nhds
  | succ k ih =>
    cases w with
    | nil => simpa only [wickMoment] using tendsto_const_nhds
    | cons a w =>
      simp only [wickMoment]
      exact tendsto_finsetSum _ (fun t _ => ((h a (w.get t)).const_mul _).mul (ih _))

/-- The native signed Wick moment of any fixed lifted word converges
to the corresponding plane moment along a convergent incoming ratio. -/
theorem wickMoment_finite_tendsto_plane (j k : ℕ) (w : List Leg)
    {u : ℕ → ℂ} {z : ℂ} (hu : Tendsto u atTop (𝓝 z)) (hz : ‖z‖ < 1) :
    Tendsto (fun n => wickMoment (finiteCovariance n j (u n)) k w) atTop
      (𝓝 (wickMoment (planeCovariance j z) k w)) :=
  wickMoment_tendsto_of_entries (fun a b => finiteCovariance_tendsto_plane_of_tendsto j a b hu hz) k w

/-- The signed charged cumulant at a fixed set of lifted positions
converges coefficientwise to the plane cumulant, with the Majorana
doubling factor retained in the matrix. -/
theorem chargedCumulant_fixedLabels_tendsto_plane {d e r : ℕ}
    (j : ℕ) (a : Fin d → Leg) (V : Fin r → GaussianExternalAlgebra d e)
    (S : Finset (Fin (2 * e))) {u : ℕ → ℂ} {z : ℂ}
    (hu : Tendsto u atTop (𝓝 z)) (hz : ‖z‖ < 1) :
    Tendsto (fun n => (monomialBasis e).coord S
      (gaussianCovarianceJointCumulant
        (Matrix.of fun s t => finiteCovariance n j (u n) (a s) (a t) / 2) V)) atTop
      (𝓝 ((monomialBasis e).coord S
        (gaussianCovarianceJointCumulant
          (Matrix.of fun s t => planeCovariance j z (a s) (a t) / 2) V))) := by
  have h : Tendsto (fun n => (Matrix.of fun s t => finiteCovariance n j (u n) (a s) (a t) / 2 :
      Matrix (Fin d) (Fin d) ℂ)) atTop
      (𝓝 (Matrix.of fun s t => planeCovariance j z (a s) (a t) / 2)) := by
    apply tendsto_pi_nhds.mpr
    intro s
    apply tendsto_pi_nhds.mpr
    intro t
    exact (finiteCovariance_tendsto_plane_of_tendsto j (a s) (a t) hu hz).div_const 2
  exact ((coordContinuous_jointCumulant V S).tendsto _).comp h

/-- The lifted finite labels as actual charged site probes. The seam
sign is applied to both charges of each Majorana field. -/
@[expose] noncomputable def nativeChargedLiftProbes {d : ℕ} (n : ℕ) (a : Fin d → Leg) :
    Fin d → Fin (2 * pairCount n) → ℂ :=
  fun i s =>
    if nativeFastSiteEquiv n (reduceSite n (a i).1, (a i).2) = s then seamSign n (a i).1 else 0

private theorem finiteCovariance_restore_lifts (n j : ℕ) (z : ℂ) (a b : Leg) :
    seamSign n a.1 * finiteCovariance n j z (liftSite (reduceSite n a.1), a.2)
      (liftSite (reduceSite n b.1), b.2) * seamSign n b.1 = finiteCovariance n j z a b := by
  let qa : Position := (a.1.1 / (side n : ℤ), a.1.2 / (side n : ℤ))
  let qb : Position := (b.1.1 / (side n : ℤ), b.1.2 / (side n : ℤ))
  have ha : liftSite (reduceSite n a.1) + periodDisplacement n qa = a.1 :=
    liftSite_reduce_add_period n a.1
  have hb : liftSite (reduceSite n b.1) + periodDisplacement n qb = b.1 :=
    liftSite_reduce_add_period n b.1
  have hsa : seamSign n a.1 = windingSign qa := by
    rw [← ha, seamSign_add_period, seamSign_lift, mul_one]
  have hsb : seamSign n b.1 = windingSign qb := by
    rw [← hb, seamSign_add_period, seamSign_lift, mul_one]
  rw [hsa, hsb]
  conv_rhs =>
    change finiteCovariance n j z (a.1, a.2) (b.1, b.2)
    rw [← ha, ← hb]
  rw [finiteCovariance_add_period_left n j z (liftSite (reduceSite n a.1), a.2),
    finiteCovariance_add_period_right n j z (liftSite (reduceSite n a.1), a.2)
      (liftSite (reduceSite n b.1), b.2)]
  ring

private theorem charged_lift_probes_pair {d : ℕ} (n j : ℕ) (z : ℂ) (a : Fin d → Leg) (i k : Fin d) :
    (∑ s, ∑ t, nativeChargedLiftProbes n a i s *
      nativeChargedCovariance n (finiteCovariance n j z) s t * nativeChargedLiftProbes n a k t) =
      finiteCovariance n j z (a i) (a k) / 2 := by
  classical
  simp only [nativeChargedLiftProbes, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ite_mul, zero_mul]
  rw [nativeChargedCovariance_site]
  rw [show ∀ (a b c : ℂ), a * (b / 2) * c = (a * b * c) / 2 from fun a b c => by ring,
    finiteCovariance_restore_lifts]

/-- Fixed lifted insertions of the actual finite native covariance
converge to the plane cumulant. The surviving fields live in a common
finite probe algebra, so their exterior ordering stays fixed. -/
theorem nativeChargedLiftCumulant_tendsto_plane {d e r : ℕ}
    (j : ℕ) (a : Fin d → Leg) (V : Fin r → GaussianExternalAlgebra d e)
    (S : Finset (Fin (2 * e))) {u : ℕ → ℂ} {z : ℂ}
    (hu : Tendsto u atTop (𝓝 z)) (hz : ‖z‖ < 1) :
    Tendsto (fun n => (monomialBasis e).coord S
      (gaussianCovarianceJointCumulant
        (nativeChargedCovariance n (finiteCovariance n j (u n)))
        (fun i => ExteriorAlgebra.map
          ((firstStepGaussianLinearGeneratorMap (nativeChargedLiftProbes n a)
            (nativeChargedLiftProbes n a)).prodMap
              (LinearMap.id : GeneratorSpace e →ₗ[ℂ] GeneratorSpace e)) (V i)))) atTop
      (𝓝 ((monomialBasis e).coord S
        (gaussianCovarianceJointCumulant
          (Matrix.of fun s t => planeCovariance j z (a s) (a t) / 2) V))) := by
  apply (chargedCumulant_fixedLabels_tendsto_plane j a V S hu hz).congr
  intro n
  rw [referenceUV_covarianceCumulant_linear]
  have hm : (Matrix.of fun i k => ∑ s, ∑ t, nativeChargedLiftProbes n a i s *
      nativeChargedCovariance n (finiteCovariance n j (u n)) s t * nativeChargedLiftProbes n a k t) =
      (Matrix.of fun i k => finiteCovariance n j (u n) (a i) (a k) / 2) := by
    apply Matrix.ext
    intro i k
    exact charged_lift_probes_pair n j (u n) a i k
  rw [hm]

end TiltedIsing.Impl.Reference.GMT17Native
