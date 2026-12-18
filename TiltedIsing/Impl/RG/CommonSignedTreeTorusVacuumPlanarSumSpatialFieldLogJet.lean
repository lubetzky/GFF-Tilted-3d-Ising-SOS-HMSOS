-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledOperations
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach

/-! # The labelled two-source readout of the finite connected field logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem labelledPower_eq_of_jet_eq {A B D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (Y : A → D) (x u v : A) (hY : AnalyticAt ℂ Y x)
    (Z : B → D) (y a b : B) (hZ : AnalyticAt ℂ Z y)
    (h : vacuumPlanarSpatial_labelledJet Y x u v = vacuumPlanarSpatial_labelledJet Z y a b)
    (k : ℕ) :
    vacuumPlanarSpatial_labelledJet (fun t => Y t ^ k) x u v =
      vacuumPlanarSpatial_labelledJet (fun t => Z t ^ k) y a b := by
  induction k with
  | zero =>
    simp only [pow_zero,vacuumPlanarSpatial_labelledJet_const] <;> rfl
  | succ k ih =>
    simp only [pow_succ]
    rw [vacuumPlanarSpatial_labelledJet_mul (fun t => Y t ^ k) Y x u v (hY.pow k) hY,
      vacuumPlanarSpatial_labelledJet_mul (fun t => Z t ^ k) Z y a b (hZ.pow k) hZ,ih,h]

private theorem labelledCenteredPolynomial_eq_of_jet_eq {A B D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (Y : A → D) (x u v : A) (hY : AnalyticAt ℂ Y x)
    (Z : B → D) (y a b : B) (hZ : AnalyticAt ℂ Z y)
    (h : vacuumPlanarSpatial_labelledJet Y x u v = vacuumPlanarSpatial_labelledJet Z y a b)
    (c : ℕ → ℂ) (S : Finset ℕ) :
    vacuumPlanarSpatial_labelledJet (fun t => ∑ k ∈ S, c k • (Y t - 1) ^ k) x u v =
      vacuumPlanarSpatial_labelledJet (fun t => ∑ k ∈ S, c k • (Z t - 1) ^ k) y a b := by
  let Y' (t : A) := Y t - 1
  let Z' (t : B) := Z t - 1
  have hY' : AnalyticAt ℂ Y' x := hY.sub analyticAt_const
  have hZ' : AnalyticAt ℂ Z' y := hZ.sub analyticAt_const
  have h' : vacuumPlanarSpatial_labelledJet Y' x u v = vacuumPlanarSpatial_labelledJet Z' y a b := by
    simp only [Y',Z',sub_eq_add_neg]
    rw [vacuumPlanarSpatial_labelledJet_add Y (fun _ => -1) x u v hY analyticAt_const,
      vacuumPlanarSpatial_labelledJet_add Z (fun _ => -1) y a b hZ analyticAt_const,h]
    simp only [vacuumPlanarSpatial_labelledJet_const] <;> rfl
  change vacuumPlanarSpatial_labelledJet (fun t => ∑ k ∈ S, c k • Y' t ^ k) x u v =
    vacuumPlanarSpatial_labelledJet (fun t => ∑ k ∈ S, c k • Z' t ^ k) y a b
  rw [vacuumPlanarSpatial_labelledJet_sum S (fun k t => c k • Y' t ^ k)
      x u v (fun k _ => (hY'.pow k).const_smul (c := c k)),
    vacuumPlanarSpatial_labelledJet_sum S (fun k t => c k • Z' t ^ k)
      y a b (fun k _ => (hZ'.pow k).const_smul (c := c k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [vacuumPlanarSpatial_labelledJet_smul (c k) (fun t => Y' t ^ k) x u v (hY'.pow k),
    vacuumPlanarSpatial_labelledJet_smul (c k) (fun t => Z' t ^ k) y a b (hZ'.pow k),
    labelledPower_eq_of_jet_eq _ _ _ _ hY' _ _ _ _ hZ' h' k]

/-- The finite normalized field logarithm preserves equality of
labelled two-source jets. This applies to the positive exterior
degrees as a polynomial identity in the same normalized moments. -/
theorem vacuumPlanarSpatial_labelledFieldLog_eq_of_momentJet_eq {A B : Type*} {n : ℕ}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Y : A → Algebra n) (x u v : A) (hY : AnalyticAt ℂ Y x)
    (Z : B → Algebra n) (y a b : B) (hZ : AnalyticAt ℂ Z y)
    (h : vacuumPlanarSpatial_labelledJet Y x u v = vacuumPlanarSpatial_labelledJet Z y a b) :
    vacuumPlanarSpatial_labelledJet (fun t => finiteVolumeConnectedInteraction (Y t)) x u v =
      vacuumPlanarSpatial_labelledJet (fun t => finiteVolumeConnectedInteraction (Z t)) y a b := by
  let c (k : ℕ) := ((-1 : ℂ)^(k-1)) / (k:ℂ)
  let S := (Finset.range ((Finset.univ : Finset (Finset (Fin (2*n)))).card+1)).erase 0
  exact labelledCenteredPolynomial_eq_of_jet_eq Y x u v hY Z y a b hZ h c S

end TiltedIsing.Impl.RG.Packet3

