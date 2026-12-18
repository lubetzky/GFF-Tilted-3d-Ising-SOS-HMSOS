-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveAssignments
import Mathlib.Tactic

/-! # The finite planar correction cumulant with primitive activity retained -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann PowerSeries

private theorem nativeUVPlanar_repeatedCumulant_eq_logCoefficient
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) (hE : E 1 = 1) (P : A) (r : ℕ) :
    firstSourceCumulantMultilinear (V := Fin r) E (fun _ => P) =
      (r.factorial : ℂ) •
        firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E P) r := by
  classical
  let moment (S : Finset (Fin r)) := E ((S.sort (· ≤ ·)).map (fun _ => P)).prod
  have hm (S : Finset (Fin r)) :
      moment S = (S.card.factorial : ℂ) • coeff S.card (firstSourceExternalMomentSeries E P) := by
    simp [moment, firstSourceExternalMomentSeries, smul_smul, Nat.factorial_ne_zero]
  have h₀ : coeff 0 (firstSourceExternalMomentSeries E P) = 1 := by
    simp [firstSourceExternalMomentSeries, hE]
  have hLog := firstSourceExponentialPolarization_log_coefficient
    (V := Fin r) (firstSourceExternalMomentSeries E P) h₀
  simp only [← hm, Fintype.card_fin] at hLog
  rw [firstSourceExternalLogMomentPolynomial_coefficient moment (by simp [moment, hE])]
    at hLog
  refine Eq.trans ?_ hLog
  unfold firstSourceCumulantMultilinear
  simp only [sum_apply, smul_apply]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  refine Finset.sum_congr (by ext f; simp) ?_
  intro f _
  by_cases hf : Function.Surjective f
  · simp only [hf, ite_true, firstSourceBlockMomentMultilinear_apply, moment]
  · simp only [hf, ite_false, zero_apply]

private noncomputable def nativeUVPlanarPrimitive_liftMoment
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) : PowerSeries A →ₗ[ℂ] PowerSeries B where
  toFun P := PowerSeries.mk (fun k => E (coeff k P))
  map_add' P Q := by
    ext k
    simp only [coeff_mk, map_add]
  map_smul' c P := by
    ext k
    simp only [coeff_mk, coeff_smul, map_smul, RingHom.id_apply]

private theorem nativeUVPlanarPrimitive_liftMoment_monomial
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) (k : ℕ) (a : A) :
    nativeUVPlanarPrimitive_liftMoment E (monomial k a) = monomial k (E a) := by
  ext j
  change coeff j (PowerSeries.mk (fun i => E (coeff i (monomial k a)))) =
    coeff j (monomial k (E a))
  simp only [coeff_mk, coeff_monomial]
  split <;> simp

/-- The actual finite shell functional acting on each primitive
coefficient. The integrated and retained maps are independent. -/
noncomputable def physicalT3NativeUVPlanarPrimitiveMomentMap
    {m d : ℕ} (C₀ : Matrix (Fin m) (Fin m) ℂ)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) :
    PowerSeries (Algebra m) →ₗ[ℂ] PowerSeries (Algebra d) :=
  nativeUVPlanarPrimitive_liftMoment
    ((externalCovarianceFunctional C₀).comp
      (ExteriorAlgebra.map (LinearMap.id.prod emit)).toLinearMap)

/-- At every correction arity, the factorial-normalized signed cumulant
of the finite section equals its correction logarithm as a series in
primitive activity. The survivor map and the primitive coefficients
are retained before positive-part projection. -/
theorem physicalT3_nativeUVPlanarPrimitiveCumulant_eq_logCoefficient
    {m d : ℕ} (C₀ : Matrix (Fin m) (Fin m) ℂ)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (P : PowerSeries (Algebra m)) (r : ℕ) :
    let E := physicalT3NativeUVPlanarPrimitiveMomentMap C₀ emit
    let F := PowerSeries.mk (fun n => PowerSeries.mk (fun k =>
      ((n.factorial : ℂ)⁻¹) • finiteVolumeShellMoment C₀ LinearMap.id emit (coeff k (P^n))))
    ((r.factorial : ℂ)⁻¹) • firstSourceCumulantMultilinear (V := Fin r) E (fun _ => P) =
      firstSourceOrdinaryLogCoefficient F r := by
  intro E F
  have hE : E 1 = 1 := by
    ext k
    change coeff k (PowerSeries.mk (fun j =>
      finiteVolumeShellMoment C₀ LinearMap.id emit (coeff j (1 : PowerSeries (Algebra m))))) =
        coeff k (1 : PowerSeries (Algebra d))
    simp only [coeff_mk, coeff_one]
    split
    · unfold finiteVolumeShellMoment
      rw [map_one]
      simp [← externalCovarianceFunctional_doubled]
    · simp [finiteVolumeShellMoment]
  have hF : firstSourceExternalMomentSeries E P = F := by
    ext n k
    simp only [firstSourceExternalMomentSeries, coeff_mk, coeff_smul, E, F,
      physicalT3NativeUVPlanarPrimitiveMomentMap, nativeUVPlanarPrimitive_liftMoment,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      finiteVolumeShellMoment]
  rw [nativeUVPlanar_repeatedCumulant_eq_logCoefficient E hE P r, hF, smul_smul]
  simp [Nat.factorial_ne_zero]

private theorem nativeUVPlanarPrimitive_blockMoment_apply
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) {r q : ℕ} (f : Fin r → Fin q) (P : Fin r → A) :
    firstSourceBlockMomentMultilinear E f P =
      (List.ofFn fun j =>
        E (List.ofFn fun i : Fin (firstSourceBlockLabels f j).length =>
          P ((firstSourceBlockLabels f j).get i)).prod).prod := by
  rw [firstSourceBlockMomentMultilinear_apply]
  congr 1
  apply congrArg List.ofFn
  funext j
  change E ((firstSourceBlockLabels f j).map P).prod = _
  have h := List.ofFn_getElem_eq_map (firstSourceBlockLabels f j) P
  exact congrArg (fun l : List A => E l.prod) h.symm

private theorem nativeUVPlanarPrimitive_cumulant_coeff_congr
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) {r : ℕ} (P Q : Fin r → PowerSeries A) (k : ℕ)
    (h : ∀ i s, s ≤ k → coeff s (P i) = coeff s (Q i)) :
    coeff k (firstSourceCumulantMultilinear (nativeUVPlanarPrimitive_liftMoment E) P) =
      coeff k (firstSourceCumulantMultilinear (nativeUVPlanarPrimitive_liftMoment E) Q) := by
  classical
  unfold firstSourceCumulantMultilinear
  simp only [sum_apply, smul_apply, map_sum, coeff_smul]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : Function.Surjective f
  · simp only [hf, ite_true, nativeUVPlanarPrimitive_blockMoment_apply]
    apply nativeUVPlanarPrimitive_product_coeff_congr _ _ k _ k le_rfl
    intro j s hs
    let input (U : Fin r → PowerSeries A) (i : Fin (firstSourceBlockLabels f j).length) :=
      U ((firstSourceBlockLabels f j).get i)
    change coeff s (PowerSeries.mk (fun t => E (coeff t (List.ofFn (input P)).prod))) =
      coeff s (PowerSeries.mk (fun t => E (coeff t (List.ofFn (input Q)).prod)))
    rw [coeff_mk, coeff_mk, nativeUVPlanarPrimitive_product_coeff_congr _ _ k
      (fun i v hv => h ((firstSourceBlockLabels f j).get i) v hv) s hs]
  · simp only [hf, ite_false, zero_apply]

private theorem nativeUVPlanarPrimitive_cumulant_monomial
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) {r : ℕ} (z : Fin r → ℕ) (a : Fin r → A) :
    firstSourceCumulantMultilinear (nativeUVPlanarPrimitive_liftMoment E)
        (fun i => monomial (z i) (a i)) =
      monomial (∑ i, z i) (firstSourceCumulantMultilinear E a) := by
  classical
  unfold firstSourceCumulantMultilinear
  simp only [sum_apply, smul_apply]
  let L := monomial (∑ i, z i) (R := B)
  change _ = L _
  have hL (c : ℂ) (b : B) : L (c • b) = c • L b := by
    ext j
    simp only [L, coeff_smul, coeff_monomial]
    split <;> simp
  simp only [map_sum, hL]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : Function.Surjective f
  · simp only [hf, ite_true, nativeUVPlanarPrimitive_blockMoment_apply,
      nativeUVPlanarPrimitive_monomial_prod,
      nativeUVPlanarPrimitive_liftMoment_monomial]
    have h := (firstSourceAllBlockLabelsEquiv f).sum_comp z
    rw [Fintype.sum_sigma] at h
    exact congrArg (fun n => monomial n _) h
  · simp only [hf, ite_false, zero_apply, map_zero]

private theorem nativeUVPlanarPrimitive_coeff_cumulant
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) (P : PowerSeries A) (r k : ℕ) :
    coeff k (firstSourceCumulantMultilinear (V := Fin r) (nativeUVPlanarPrimitive_liftMoment E)
        (fun _ => P)) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin r → Fin (k+1) => ∑ i, (z i).val = k),
        firstSourceCumulantMultilinear E (fun i => coeff (z i).val P) := by
  classical
  let a (i : Fin r) (j : Fin (k+1)) := monomial j.val (coeff j.val P)
  have ha (i : Fin r) (s : ℕ) (hs : s ≤ k) : coeff s P = coeff s (∑ j, a i j) := by
    let j₀ : Fin (k+1) := ⟨s, Nat.lt_succ_of_le hs⟩
    rw [map_sum, Finset.sum_eq_single j₀]
    · exact (coeff_monomial_same s _).symm
    · intro j _ hj
      exact (coeff_monomial s j.val _).trans (ite_eq_right fun eq => hj (Fin.ext eq.symm))
    · exact fun hj => (hj (Finset.mem_univ j₀)).elim
  rw [nativeUVPlanarPrimitive_cumulant_coeff_congr E _ _ k ha,
    (firstSourceCumulantMultilinear (nativeUVPlanarPrimitive_liftMoment E)).map_sum a,
    map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  simp only [a, nativeUVPlanarPrimitive_cumulant_monomial, coeff_monomial, eq_comm (a := k)]

/-- The logarithm at a prescribed primitive degree is a finite sum over
ordered primitive assignments to the original connected children. This
keeps the signed partition cumulant intact, including children of order zero. -/
theorem physicalT3_nativeUVPlanarPrimitiveLog_eq_assignedCumulants
    {m d : ℕ} (C₀ : Matrix (Fin m) (Fin m) ℂ)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (P : PowerSeries (Algebra m)) (r k : ℕ) :
    let E := (externalCovarianceFunctional C₀).comp
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prod emit)).toLinearMap
    let F := PowerSeries.mk (fun n => PowerSeries.mk (fun j =>
      ((n.factorial : ℂ)⁻¹) • finiteVolumeShellMoment C₀ LinearMap.id emit (coeff j (P^n))))
    coeff k (firstSourceOrdinaryLogCoefficient F r) =
      ((r.factorial : ℂ)⁻¹) •
        ∑ z ∈ Finset.univ.filter (fun z : Fin r → Fin (k+1) => ∑ i, (z i).val = k),
          firstSourceCumulantMultilinear E (fun i => coeff (z i).val P) := by
  classical
  intro E F
  have h := congrArg (coeff k)
    (physicalT3_nativeUVPlanarPrimitiveCumulant_eq_logCoefficient C₀ emit P r)
  simp only [coeff_smul] at h
  exact h.symm.trans
    (congrArg (fun x : Algebra d => ((r.factorial : ℂ)⁻¹) • x)
      (nativeUVPlanarPrimitive_coeff_cumulant E P r k))

end TiltedIsing.Impl.RG.Packet3
