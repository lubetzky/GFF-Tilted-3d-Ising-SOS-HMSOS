-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterCumulant
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowReadoutLimit
import TiltedIsing.Impl.RG.TorusFirstTreesPlanarIndexComparison
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # Signed outer logarithmic orders of the normalized window polynomial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Weak51
open scoped FirstSourceGaussianBanach

private theorem vacuumPlanar_original_combined
    (P : TorusFirstTreesPlanarInput) (fat : Bool) :
    vacuumPlanarOriginalOuterInput (P.combined fat) = P := by
  cases P with
  | inl q => rfl
  | inr q =>
    apply congrArg Sum.inr
    apply Subtype.ext
    have hb : blackVertex q.val.1.1 = q.val.1 := Prod.ext rfl q.property.2.symm
    have hw := lozengeNeighbor_edgeOrientation q.property.1
    rw [← hb] at hw
    exact Prod.ext hb (by
      simpa [TorusFirstTreesPlanarInput.combined, vacuumPlanarOriginalOuterInput,
        TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge, lozengeNeighbor, hb, q.property.2] using hw)

/-- The signed coefficient of a split original endpoint in a window.
The free edge has one copy. The two sources are independent slots even
when they designate the same physical edge. -/
@[expose] noncomputable def vacuumPlanarSpatialSplitSourceAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge) (A : Fin 2 → ℂ)
    (P : TorusFirstTreesPlanarInput) (fat : Bool) : ℂ :=
  let x := ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then A i else 0
  match P with
  | .inl p => firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p,fat) * Complex.exp x
  | .inr a => if fat then 0 else rgPlanarBerezinEdgeCoefficient w (fun _ => 1) a.val *
      (Complex.exp x - 1)

/-- The thin and fat amplitudes recombine to the literal original
window amplitude, with its exchange sign. The identity is at every
source value, so it also covers the contact Taylor coefficient. -/
theorem vacuumPlanarSpatial_sum_splitSourceAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge) (A : Fin 2 → ℂ)
    (P : TorusFirstTreesPlanarInput) :
    ∑ fat : Bool, (-1 : ℂ)^P.edges.card * vacuumPlanarSpatialSplitSourceAmplitude Q w e A P fat =
      vacuumPlanarWindowAmplitude D β ξ w e A P := by
  classical
  let x := ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then A i else 0
  rw [← Finset.mul_sum, Fintype.sum_bool]
  cases P with
  | inl p =>
    change (-1 : ℂ)^_ * (_ * Complex.exp x + _ * Complex.exp x) =
      (-1 : ℂ)^_ * _ * Complex.exp x
    rw [← add_mul]
    have h := firstTreeCanonicalInputCoefficient_add Q w (fun _ => 1) p
    rw [add_comm] at h
    rw [h]
    exact (mul_assoc _ _ _).symm
  | inr a =>
    simp only [vacuumPlanarSpatialSplitSourceAmplitude, vacuumPlanarWindowAmplitude,
      TorusFirstTreesPlanarInput.edges, Sum.isRight_inr, TorusFirstTreesPlanarInput.bareCoefficient,
      Sum.elim_inr, Finset.prod_singleton, Finset.card_singleton, Bool.false_eq_true,
      ite_false, ite_true, zero_add, one_mul, pow_one, mul_assoc]

/-- Every signed outer logarithmic order of the original site polynomial
is an exact finite sum of the moving cumulants on its reflected
window. The two colors of the reciprocal exterior weights and the
connected factorial are retained in this equality. -/
theorem vacuumPlanarSpatial_outerOrder_eq_movingTuples
    {I : Type*} {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : Fin 2 → CoefficientRgEdge) (t : Fin 2 → ℂ)
    (W : Finset HexVertex) {n d m : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (site : Fin d → Pt) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m) (r : ℕ) :
    let S := ↥(vacuumPlanarWindowInputs W) × Bool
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
    let X := ∑ a ∈ vacuumPlanarWindowInputs W,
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
    rw [← Finset.sum_coe_sort (vacuumPlanarWindowInputs W)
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
      exact (mem_vacuumPlanarWindowInputs W _).mp (a i).1.property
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

