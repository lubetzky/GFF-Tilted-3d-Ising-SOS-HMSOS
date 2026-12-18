-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldLogJet
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionMoments
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

/-! # Finite field logarithms commute with limits of their moment jets -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach RightActions Topology

noncomputable local instance fieldLogJetLimitRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance fieldLogJetLimitSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem fieldLogJet_normalizedPolynomial
    {A D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] (K : Finset ℕ)
    (M : A → D) (x u v : A) (hM : AnalyticAt ℂ M x)
    (ε : D →ₐ[ℂ] ℂ) (hε : Continuous ε) (hBase : ε (M x) ≠ 0) :
    let π := vacuumPlanarSpatial_labelledAlgMap ((Algebra.ofId ℂ D).comp ε)
    let U := vacuumPlanarSpatial_labelledJet M x u v
    let Q := Ring.inverse (π U) * U
    vacuumPlanarSpatial_labelledJet
      (fun t => ∑ k ∈ K, (((-1 : ℂ)^(k-1))/(k : ℂ)) • ((ε (M t))⁻¹ • M t - 1)^k) x u v =
      ∑ k ∈ K, (((-1 : ℂ)^(k-1))/(k : ℂ)) • (Q-1)^k := by
  intro π U Q
  let N (t : A) := (ε (M t))⁻¹ • M t
  let εL : D →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
  have hA : AnalyticAt ℂ (fun t => ε (M t)) x := (εL.analyticAt _).comp hM
  have hN : AnalyticAt ℂ N x := (hA.inv hBase).smul hM
  have hUnit : IsUnit (π U) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    change IsUnit (algebraMap ℂ D (ε (M x)))
    exact (isUnit_iff_ne_zero.mpr hBase).map (algebraMap ℂ D)
  have hFactor : U = π U * Q := (Ring.mul_inverse_cancel_left _ _ hUnit).symm
  have hQ : vacuumPlanarSpatial_labelledJet N x u v = Q :=
    vacuumPlanarSpatial_labelledJet_normalize_of_factor ε hε M x u v hM hBase Q hFactor
  let B (t : A) := N t - 1
  have hB : AnalyticAt ℂ B x := hN.sub (analyticAt_const (v := (1 : D)))
  have hBjet : vacuumPlanarSpatial_labelledJet B x u v = Q-1 := by
    simp only [B, sub_eq_add_neg]
    rw [vacuumPlanarSpatial_labelledJet_add N (fun _ => (-1 : D)) x u v hN analyticAt_const,
      vacuumPlanarSpatial_labelledJet_const, hQ]
    congr 1
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp <;> rfl
  have hPow (k : ℕ) : vacuumPlanarSpatial_labelledJet (fun t => B t ^ k) x u v = (Q-1)^k := by
    induction k with
    | zero => simp only [pow_zero, vacuumPlanarSpatial_labelledJet_const] <;> rfl
    | succ k ih =>
      simp only [pow_succ]
      exact (vacuumPlanarSpatial_labelledJet_mul (fun t => B t ^ k) B x u v (hB.pow k) hB).trans (by
        rw [ih, hBjet])
  let c (k : ℕ) := ((-1 : ℂ)^(k-1))/(k : ℂ)
  let row (k : ℕ) t := c k • B t ^ k
  change vacuumPlanarSpatial_labelledJet (fun t => ∑ k ∈ K, row k t) x u v = _
  rw [vacuumPlanarSpatial_labelledJet_sum K row x u v
    (fun k _ => (hB.pow k).const_smul (c := c k))]
  apply Finset.sum_congr rfl
  intro k _
  exact (vacuumPlanarSpatial_labelledJet_smul (c k) (fun t => B t ^ k) x u v (hB.pow k)).trans
    (congrArg (c k • ·) (hPow k))

private theorem fieldLogJet_polynomial_tendsto
    {J A D : Type*} {l : Filter J} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] (K : Finset ℕ)
    (ε : D →ₐ[ℂ] ℂ) (hε : Continuous ε)
    (Y : J → A → D) (Z : A → D) (x u v : A)
    (hY : ∀ᶠ j in l, AnalyticAt ℂ (Y j) x) (hZ : AnalyticAt ℂ Z x)
    (hBase : ε (Z x) ≠ 0)
    (hT : Tendsto (fun j => vacuumPlanarSpatial_labelledJet (Y j) x u v) l
      (𝓝 (vacuumPlanarSpatial_labelledJet Z x u v))) :
    let read (M : A → D) t :=
      ∑ k ∈ K, (((-1 : ℂ)^(k-1))/(k : ℂ)) • ((ε (M t))⁻¹ • M t - 1)^k
    Tendsto (fun j => vacuumPlanarSpatial_labelledJet (read (Y j)) x u v) l
      (𝓝 (vacuumPlanarSpatial_labelledJet (read Z) x u v)) := by
  intro read
  let π := (Algebra.ofId ℂ D).comp ε
  let πL : D →L[ℂ] D := ⟨π.toLinearMap, (continuous_algebraMap ℂ D).comp hε⟩
  let P := vacuumPlanarSpatial_labelledAlgMap π
  let U (j : J) := vacuumPlanarSpatial_labelledJet (Y j) x u v
  let U₀ := vacuumPlanarSpatial_labelledJet Z x u v
  let S (W : VacuumPlanarSpatialLabelledJet D) := Ring.inverse (P W) * W
  let F (W : VacuumPlanarSpatialLabelledJet D) :=
    ∑ k ∈ K, (((-1 : ℂ)^(k-1))/(k : ℂ)) • (S W-1)^k
  have hUnit : IsUnit (P U₀) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    change IsUnit (algebraMap ℂ D (ε (Z x)))
    exact (isUnit_iff_ne_zero.mpr hBase).map (algebraMap ℂ D)
  have hP : Continuous P := (vacuumPlanarSpatial_labelledContinuousMap πL).continuous
  have hInv : ContinuousAt Ring.inverse (P U₀) := by
    obtain ⟨z,hz⟩ := hUnit
    rw [← hz]
    exact NormedRing.inverse_continuousAt z
  have hS : Tendsto (fun j => S (U j)) l (𝓝 (S U₀)) :=
    (hInv.tendsto.comp (hP.continuousAt.tendsto.comp hT)).mul hT
  have hF : Tendsto (fun j => F (U j)) l (𝓝 (F U₀)) := by
    unfold F
    exact tendsto_finsetSum K (fun k _ => ((hS.sub_const 1).pow k).const_smul _)
  have hεBase : Tendsto (fun j => ε (Y j x)) l (𝓝 (ε (Z x))) :=
    (hε.comp (TrivSqZeroExt.continuous_fst.comp TrivSqZeroExt.continuous_fst)).continuousAt.tendsto.comp hT
  have hNZ : ∀ᶠ j in l, ε (Y j x) ≠ 0 :=
    hεBase.eventually (IsOpen.mem_nhds isOpen_compl_singleton hBase)
  have hEq (M : A → D) (hM : AnalyticAt ℂ M x) (h₀ : ε (M x) ≠ 0) :
      vacuumPlanarSpatial_labelledJet (read M) x u v =
        F (vacuumPlanarSpatial_labelledJet M x u v) :=
    fieldLogJet_normalizedPolynomial K M x u v hM ε hε h₀
  rw [hEq Z hZ hBase]
  apply hF.congr'
  filter_upwards [hY,hNZ] with j hj hj₀
  exact (hEq (Y j) hj hj₀).symm

/-- Convergence of the four labelled moment coefficients suffices for
the finite normalized logarithm. Only the scalar augmentation of the
limiting moment is required to be nonzero. -/
theorem vacuumPlanarSpatial_fieldLogJet_tendsto_of_momentJets
    {J A : Type*} {l : Filter J} [NormedAddCommGroup A] [NormedSpace ℂ A] {n : ℕ}
    (Y : J → A → Algebra n) (Z : A → Algebra n) (x u v : A)
    (hY : ∀ᶠ j in l, AnalyticAt ℂ (Y j) x) (hZ : AnalyticAt ℂ Z x)
    (hBase : grassmannScalarPart n (Z x) ≠ 0)
    (hT : Tendsto (fun j => vacuumPlanarSpatial_labelledJet (Y j) x u v) l
      (𝓝 (vacuumPlanarSpatial_labelledJet Z x u v))) :
    let read (M : A → Algebra n) t :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart n (M t))⁻¹ • M t)
    Tendsto (fun j => vacuumPlanarSpatial_labelledJet (read (Y j)) x u v) l
      (𝓝 (vacuumPlanarSpatial_labelledJet (read Z) x u v))
    := by
  intro read
  let ε : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have hBase₀ : ε (Z x) ≠ 0 := by
    rw [grassmannScalarPart_eq_augmentation] at hBase
    exact hBase
  let K := (Finset.range ((Finset.univ : Finset (Finset (Fin (2*n)))).card+1)).erase 0
  let poly (M : A → Algebra n) (t : A) :=
    ∑ k ∈ K, (((-1 : ℂ)^(k-1))/(k : ℂ)) • ((ε (M t))⁻¹ • M t - 1)^k
  have read_eq (M : A → Algebra n) : read M = poly M := by
    funext t
    change finiteVolumeConnectedInteraction ((grassmannScalarPart n (M t))⁻¹ • M t) = _
    rw [grassmannScalarPart_eq_augmentation, AlgHom.toLinearMap_apply]
    rfl
  simp only [read_eq]
  exact @fieldLogJet_polynomial_tendsto J A (Algebra n) l _ _
    (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalAlgebra n)
    (FirstSourceGaussianBanach.externalComplete n) K ε hε Y Z x u v hY hZ hBase₀ hT

end TiltedIsing.Impl.RG.Packet3

