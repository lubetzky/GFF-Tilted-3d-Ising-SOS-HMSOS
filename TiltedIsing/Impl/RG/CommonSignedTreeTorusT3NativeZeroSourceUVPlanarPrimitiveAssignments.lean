-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionAllocation
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Ordered primitive activity assignments in a finite product -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem nativeUVPlanarPrimitive_monomial_prod
    {A : Type*} [Semiring A] {r : ℕ} (j : Fin r → ℕ) (a : Fin r → A) :
    (List.ofFn fun i => PowerSeries.monomial (j i) (a i)).prod =
      PowerSeries.monomial (∑ i, j i) (List.ofFn a).prod := by
  induction r with
  | zero => simp [PowerSeries.monomial_zero_eq_C_apply]
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, PowerSeries.monomial_mul_monomial,
      Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons]

private theorem nativeUVPlanarPrimitive_product_coeff_congr
    {A : Type*} [Semiring A] {r : ℕ} (P Q : Fin r → PowerSeries A) (k : ℕ)
    (h : ∀ i s, s ≤ k → PowerSeries.coeff s (P i) = PowerSeries.coeff s (Q i)) :
    ∀ s ≤ k, PowerSeries.coeff s (List.ofFn P).prod =
      PowerSeries.coeff s (List.ofFn Q).prod := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro s hs
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [h 0 _ (by omega), ih (fun i => P i.succ) (fun i => Q i.succ)
      (fun i t ht => h i.succ t ht) _ (by omega)]

/-- The coefficient of a fixed ordered product is the signed sum over
exactly the labelled child assignments of the given total primitive
order. A child of order zero is included. The product keeps its original
order in the exterior algebra. -/
theorem physicalT3_nativeUVPlanarPrimitiveCoeff_product
    {A : Type*} [Semiring A] {r : ℕ} (P : Fin r → PowerSeries A) (k : ℕ) :
    PowerSeries.coeff k (List.ofFn P).prod =
      ∑ z ∈ Finset.univ.filter (fun z : Fin r → Fin (k+1) => ∑ i, (z i).val = k),
        (List.ofFn fun i => PowerSeries.coeff (z i).val (P i)).prod := by
  classical
  let a (i : Fin r) (j : Fin (k+1)) := PowerSeries.monomial j.val (PowerSeries.coeff j.val (P i))
  have h (i : Fin r) (s : ℕ) (hs : s ≤ k) :
      PowerSeries.coeff s (P i) = PowerSeries.coeff s (∑ j, a i j) := by
    let j₀ : Fin (k+1) := ⟨s, Nat.lt_succ_of_le hs⟩
    rw [map_sum, Finset.sum_eq_single j₀]
    · exact (PowerSeries.coeff_monomial_same s _).symm
    · intro j _ hj
      exact (PowerSeries.coeff_monomial s j.val _).trans (ite_eq_right fun eq => hj (Fin.ext eq.symm))
    · exact fun hj => (hj (Finset.mem_univ j₀)).elim
  have hprod := (MultilinearMap.mkPiAlgebraFin ℕ r (PowerSeries A)).map_sum a
  simp only [MultilinearMap.mkPiAlgebraFin_apply] at hprod
  rw [nativeUVPlanarPrimitive_product_coeff_congr P (fun i => ∑ j, a i j) k h k le_rfl,
    hprod, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  rw [show (List.ofFn fun i => a i (z i)).prod =
    PowerSeries.monomial (∑ i, (z i).val)
      (List.ofFn fun i => PowerSeries.coeff (z i).val (P i)).prod from
        nativeUVPlanarPrimitive_monomial_prod _ _, PowerSeries.coeff_monomial]
  exact if_congr eq_comm rfl rfl

/-- At fixed correction arity, a linear Gaussian moment is applied to
each signed ordered child product at the same total primitive order.
The only arity factorial here is the moment factorial. -/
theorem physicalT3_nativeUVPlanarPrimitiveCoeff_moment
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (P : PowerSeries A) (E : A →ₗ[ℂ] B) (r k : ℕ) :
    E (((r.factorial : ℂ)⁻¹) • PowerSeries.coeff k (P^r)) =
      ((r.factorial : ℂ)⁻¹) •
        ∑ z ∈ Finset.univ.filter (fun z : Fin r → Fin (k+1) => ∑ i, (z i).val = k),
          E (List.ofFn fun i => PowerSeries.coeff (z i).val P).prod := by
  rw [map_smul, ← List.prod_replicate, ← List.ofFn_const,
    physicalT3_nativeUVPlanarPrimitiveCoeff_product, map_sum]

/-- The primitive activity assignment in the canonical cutoff-zero
child product uses the very same colour masks and original coordinate
tuples as the signed correction history. -/
theorem physicalT3_nativeUVPlanarPrimitiveCoeff_maskedProduct
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (K : ℕ → Raw)
    (y : (i : Fin (r+1)) → Fin (d.family.words i).length → JetLeg × Pt) (k : ℕ) :
    let child (j : ℕ) (i : Fin (r+1)) :=
      sourceRGRawMaskedInput d.family d.mask (fun _ => K j)
        i (fun v => (y i v).1) (fun v => (y i v).2)
    let P i := PowerSeries.mk (fun j => child j i)
    PowerSeries.coeff k (∏ i, P i) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin (r+1) → Fin (k+1) => ∑ i, (z i).val = k),
        ∏ i, sourceRGRawMaskedInput d.family d.mask (fun j => K (z j).val)
          i (fun v => (y i v).1) (fun v => (y i v).2) := by
  intro child P
  rw [← List.prod_ofFn, physicalT3_nativeUVPlanarPrimitiveCoeff_product]
  simp only [P, PowerSeries.coeff_mk, List.prod_ofFn, child, sourceRGRawMaskedInput]

/-- At a fixed finite correction datum the coefficientwise Gaussian
polynomial is the signed, section-restricted sum of its primitive
assignments. It retains both the input word factorials and the
outgoing exterior factorial. -/
theorem physicalT3_nativeUVPlanarPrimitiveCoeff_colorPolynomial
    {r m d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (a : JetKernelOneStepColorDatum (r+1)) (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (K : ℕ → Raw)
    (ix : Fin m ≃ JetLeg × V) (v : JetLeg × V → GeneratorSpace d) (k : ℕ) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let c := (∏ i, (((a.family.words i).length.factorial : ℕ) : ℂ))⁻¹
    let A := Finset.univ.filter (fun z : Fin (r+1) → Fin (k+1) => ∑ i, (z i).val = k)
    let polynomial := c •
      (∑ y : (i : Fin (r+1)) → Fin (a.degree i + 2) → JetLeg × V,
        let coord := fun j => y (slot.symm j).1 (slot.symm j).2
        let child (i : Fin (r+1)) : PowerSeries ℂ := PowerSeries.mk (fun j =>
          sourceRGRawMaskedInput a.family a.mask (fun _ => K j) i
            (fun l => (y i (Fin.cast (a.length i) l)).1)
            (fun l => (y i (Fin.cast (a.length i) l)).2.val))
        let row := finiteVolumeBBFChoicePolynomial C
          (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (ix.symm ∘ coord) (ix.symm ∘ coord) (v ∘ coord)
        PowerSeries.mk (fun j => PowerSeries.coeff j (∏ i, child i) • row))
    PowerSeries.coeff k polynomial =
      ∑ z ∈ A, (a.external.factorial : ℂ)⁻¹ •
        (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
          sourceRGRawColorContraction g (r+1) a
            (fun i => vacuumPlanarSpatialRestrict V (fun _ => K (z i).val) [])
            a.external α (Subtype.val ∘ x) •
            ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j))) := by
  classical
  intro C slot role c A polynomial
  simp only [polynomial, PowerSeries.coeff_smul, map_sum, PowerSeries.coeff_mk]
  simp_rw [show ∀ (y : (i : Fin (r+1)) → Fin (a.degree i + 2) → JetLeg × V),
    PowerSeries.coeff k (∏ i, PowerSeries.mk (fun j =>
      sourceRGRawMaskedInput a.family a.mask (fun _ => K j) i
        (fun l => (y i (Fin.cast (a.length i) l)).1)
        (fun l => (y i (Fin.cast (a.length i) l)).2.val))) =
      ∑ z ∈ A, ∏ i, sourceRGRawMaskedInput a.family a.mask (fun j => K (z j).val) i
        (fun l => (y i (Fin.cast (a.length i) l)).1)
        (fun l => (y i (Fin.cast (a.length i) l)).2.val) from
    fun y => physicalT3_nativeUVPlanarPrimitiveCoeff_maskedProduct a K
      (fun i l => ((y i (Fin.cast (a.length i) l)).1,
        (y i (Fin.cast (a.length i) l)).2.val)) k, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun z _ =>
    vacuumPlanarSpatial_correctionSection_colorPolynomial a g V (fun i => K (z i).val) ix v)

end TiltedIsing.Impl.RG.Packet3
