-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalShellRegrouping
public import TiltedIsing.Impl.RG.ReferenceUVFormalSourceRestriction
public import TiltedIsing.Impl.RG.ReferenceUVTorusSpatialLog
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # A finite incoming action for the common-carrier shell

At a polarized output multi-index, only the coefficients on
subsets of the labels enter the shell. Reconstruct the incoming
polynomial from these block readouts before applying the formal
shell. The finite exponential and logarithm supply the factors.
-/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Each incoming block keeps the independent spatial integrals of
its own selected labels, with the same covariance and surviving field map
as the full formal torus action. -/
theorem referenceUV_torusFormalLog_coeff_labels_eq_spatialCumulantIntegral
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (S : Finset V)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    {Y : V → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (μ i)]
    (B : ∀ i, Y i → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (hB : ∀ i, Integrable (B i) (μ i))
    (heven : ∀ i, GrassmannEven (∫ x, B i x ∂μ i)) :
    let X := fun i => ∫ x, B i x ∂μ i
    ((coeff (referenceUV_labelIndex S)
      (referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)) :
      Algebra.even d) : Algebra d) =
      ∫ x : (∀ i : S, Y i), gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h N M)
        (fun i : S => referenceUV_externalSubstitution P (B i (x i)))
          ∂Measure.pi (fun i : S => μ i) := by
  dsimp only
  rw [referenceUV_torusFormalLog_coeff_labels_eq_cumulant]
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let F : Algebra n →L[ℂ] GaussianExternalAlgebra n d :=
    (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
  have hi (i : S) : Integrable (fun x => referenceUV_externalSubstitution P (B i x)) (μ i) :=
    F.integrable_comp (hB i)
  rw [referenceUV_gaussianCumulant_integral_pi (fun i : S => μ i) _
    (fun (i : S) x => referenceUV_externalSubstitution P (B i x)) hi]
  congr 1
  funext i
  exact (F.integral_comp_comm (hB i)).symm

/-- The full-label shell coefficient only needs the nonempty incoming
blocks, each of which can be supplied as a sum of exterior sectors.
The blocks and their exterior-sector sums belong to the common
carrier even algebra. -/
theorem referenceUV_torusFormalLog_fullLabel_shellStep_of_blockReadout
    {V I : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ) {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i))
    (degrees : Finset V → Finset I)
    (vertex : Finset V → I → Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (hread : ∀ S : Finset V, S.Nonempty →
      ((∑ i ∈ degrees S, vertex S i :
        Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) :
        Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) =
      gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL k N M)
        (fun i : S => referenceUV_externalSubstitution LinearMap.id (X i))) :
    let U := referenceUV_labeledIncrement (fun S => ∑ i ∈ degrees S, vertex S i)
    let E := referenceUV_evenTorusExpectation L hL h k M P
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceShellStep E.toAddMonoidHom U) =
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)) := by
  classical
  intro U E
  let Z := referenceUV_torusPartitionSeries L hL k N M LinearMap.id X heven
  let W := referenceUV_formalSourceLog Z
  have hZ : Z.constantCoeff = 1 :=
    referenceUV_torusPartitionSeries_constantCoeff L hL k N M LinearMap.id X heven
  have hW : W.constantCoeff = 0 := by
    apply PowerSeries.constantCoeff_subst_eq_zero _ _ PowerSeries.constantCoeff_log
    rw [map_sub, map_one, hZ, sub_self]
  have hU : U.constantCoeff = 0 := by
    have he : referenceUV_labelIndex (∅ : Finset V) = 0 := by ext i; simp
    rw [← coeff_zero_eq_constantCoeff_apply, ← he]
    simp [U, referenceUV_labeledIncrement_coeff]
  have hE : E 1 = 1 := by
    apply Subtype.ext
    change externalCovarianceFunctional (-referenceUV_bandCovariance L hL h k M)
      (referenceUV_externalSubstitution P 1) = 1
    rw [map_one]
    have hu := gaussianOccurrenceLift_jointMoment (-referenceUV_bandCovariance L hL h k M)
      (fun _ : V => (1 : GaussianExternalAlgebra _ d)) ∅
    rw [gaussianJointMoment_empty] at hu
    simpa using hu.symm
  rw [← referenceUV_torusFormalLog_shellStep_commonCarrier L hL h k N M P X heven]
  apply referenceUV_formalSourceShellStep_coeff_congr E hE U W hU hW
  intro a ha
  rw [← referenceUV_labelIndex_support_of_le a ha]
  by_cases hs : a.support = ∅
  · have he : referenceUV_labelIndex (∅ : Finset V) = 0 := by ext i; simp
    rw [hs, he, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hU, hW]
  · apply Subtype.ext
    rw [show coeff (referenceUV_labelIndex a.support) U =
      ∑ i ∈ degrees a.support, vertex a.support i by
        simp [U, referenceUV_labeledIncrement_coeff, hs]]
    rw [hread _ (Finset.nonempty_iff_ne_empty.mpr hs)]
    exact (referenceUV_torusFormalLog_coeff_labels_eq_cumulant L hL k N M a.support
      LinearMap.id X heven).symm

end TiltedIsing.Impl.RG
