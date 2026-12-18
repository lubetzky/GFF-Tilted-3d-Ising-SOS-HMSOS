-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedConnectedCoupling
public import TiltedIsing.Impl.RG.DiracParityReferenceFinite
import Mathlib.Tactic

/-! # Connected finite-shell readout as a Gaussian cumulant

The singleton integrated shell gives the equal-vertex cumulant, with the
logarithmic factorial and physical coupling retained. This is a finite-carrier
step toward the spatial selected-measure identification.
-/

public section
namespace TiltedIsing.Impl.RG
open Grassmann TiltedIsing.Impl.Reference

/-- A single integrated covariance yields the normalized cumulant of the
shifted interaction, for an arbitrary finite Grassmann interaction. -/
theorem referencePlanar_singletonConnected_eq_cumulant {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (V : Algebra n) (k : ℕ) :
    diracSuccessiveConnectedCoefficient [C] V k =
      (Nat.factorial k : ℂ)⁻¹ • gaussianCovarianceJointCumulant C
        (fun _ : Fin k => ExteriorAlgebra.map (diracFieldDiagonal n) V) := by
  have hm (j : ℕ) : diracSuccessiveMoment [C] V j =
      externalCovarianceFunctional C ((ExteriorAlgebra.map (diracFieldDiagonal n) V)^j) := by
    simp only [diracSuccessiveMoment, diracGaussianIntegration, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, map_pow]
  have he : diracSuccessiveConnectedCoefficient [C] V k =
      diracConnectedCoefficient C (ExteriorAlgebra.map (diracFieldDiagonal n) V) k := by
    simp only [diracSuccessiveConnectedCoefficient, diracLogMomentCoefficient,
      diracConnectedCoefficient, hm]
  exact he.trans (diracConnectedCoefficient_eq_cumulant C _ k)

/-- The physical GMT20 coupling and field normalization appear at every
order of the finite connected cumulant. -/
theorem referencePlanar_gmt20_connected_eq_cumulant
    (P : GMT20Parameters) (lam : ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) ℂ) (k : ℕ) :
    diracSuccessiveConnectedCoefficient [C] (gmt20WardInteraction (P.toWard lam) L hL N) k =
      ((lam * P.Z^2 : ℝ) : ℂ)^k • ((Nat.factorial k : ℂ)⁻¹ •
        gaussianCovarianceJointCumulant C (fun _ : Fin k =>
          ExteriorAlgebra.map (diracFieldDiagonal _) (carrierQuarticForm hL N))) := by
  rw [referencePlanar_gmt20_ward_connected_normalization P lam L hL N [C] k,
    referencePlanar_singletonConnected_eq_cumulant]

end TiltedIsing.Impl.RG
