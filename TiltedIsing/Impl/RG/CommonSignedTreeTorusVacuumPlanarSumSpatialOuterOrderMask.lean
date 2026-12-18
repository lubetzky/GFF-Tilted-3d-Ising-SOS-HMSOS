-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterOrder
import Mathlib.Tactic

/-! # Signed outer logarithmic orders of a masked window polynomial (M1, step 0)

The `vacuumPlanarSpatial_outerOrder_eq_movingTuples` for the window `W` is stated for
the full set `vacuumPlanarWindowInputs W` of original inputs supported in `W`. The proof uses the
window only through the support condition of the inputs. Here the sum runs over an arbitrary
finite set `Z` of original inputs with supports in `W`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Weak51
open scoped FirstSourceGaussianBanach

/-- The masked version of `vacuumPlanarSpatial_outerOrder_eq_movingTuples`. -/
theorem vacuumPlanarSpatial_outerOrder_eq_movingTuples_of_subset
    {I : Type*} {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : Fin 2 → CoefficientRgEdge) (t : Fin 2 → ℂ)
    (W : Finset HexVertex) (Z : Finset TorusFirstTreesPlanarInput)
    (hZ : ∀ a ∈ Z, a.support ⊆ W) {n d m : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (site : Fin d → Pt) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m) (r : ℕ) :
    let S := ↥Z × Bool
    let q : S → FirstSourceCombinedInput := fun a => a.1.val.combined a.2
    let coef : S → ℂ := fun a => vacuumPlanarSpatialSplitSourceAmplitude Q K.weights e t a.1.val a.2
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) :=
      (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A (u : Fin n) (j : Fin d) :=
      (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let F := firstStepGaussianLinearGeneratorMap B A
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (P.comp F))).toLinearMap
    let X := ∑ a ∈ Z,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e t) a
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1) =
      ∑ a : Fin (r+1) → S, (((r+1).factorial : ℂ)⁻¹) •
        ExteriorAlgebra.map P
          (movingFirstSourceCombinedCumulant L M K z 1 (fun j => -site j) (q ∘ a) (coef ∘ a)) := by
  classical
  intro S q coef fast B A F E X
  let split (a : S) := vacuumPlanarWindowInput loc
    (fun Q => (-1 : ℂ)^Q.edges.card * coef a) a.1.val
  let map := ExteriorAlgebra.map (LinearMap.id.prod (P.comp F))
  have hsplit : ∑ a, split a = X := by
    rw [Fintype.sum_prod_type]
    unfold X
    rw [← Finset.sum_coe_sort Z
      (vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e t))]
    apply Finset.sum_congr rfl
    intro a _
    unfold split vacuumPlanarWindowInput
    dsimp only [Prod.fst, Prod.snd, coef]
    rw [← Finset.sum_smul, vacuumPlanarSpatial_sum_splitSourceAmplitude Q K.weights e t a.val]
  have hmap : ∑ a, map (split a) = map X := by rw [← map_sum, hsplit]
  have heq (a : Fin (r+1) → S) :
      ExteriorAlgebra.map P
          (movingFirstSourceCombinedCumulant L M K z 1 (fun j => -site j) (q ∘ a) (coef ∘ a)) =
        gaussianCovarianceJointCumulant fast (fun i => map (split (a i))) := by
    have hW (i : Fin (r+1)) : (vacuumPlanarOriginalOuterInput ((q ∘ a) i)).support ⊆ W := by
      rw [show (q ∘ a) i = ((a i).1.val).combined (a i).2 from rfl, vacuumPlanar_original_combined]
      exact hZ _ (a i).1.property
    rw [vacuumPlanarSpatial_outerCumulant_eq_site K z heven L M (q ∘ a) (coef ∘ a)
      W loc s hsite hW site P]
    congr 1
    funext i
    change map (vacuumPlanarWindowInput loc (fun Q => (-1 : ℂ)^Q.edges.card * coef (a i))
      (vacuumPlanarOriginalOuterInput ((a i).1.val.combined (a i).2))) = _
    rw [vacuumPlanar_original_combined]
  simp_rw [heq]
  have ht := firstSourceGaussianTupleCumulant_log_coefficient (m := r+1) fast
    (fun a : S => map (split a))
  rw [hmap] at ht
  refine Eq.trans ?_ ht.symm
  congr 1
  apply PowerSeries.ext
  intro k
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, E, map, map_pow]

end TiltedIsing.Impl.RG.Packet3

