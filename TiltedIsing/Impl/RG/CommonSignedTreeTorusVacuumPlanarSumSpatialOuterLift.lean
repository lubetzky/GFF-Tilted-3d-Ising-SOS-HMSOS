-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterEmptyCoordinate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterOnsite
public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
import Mathlib.Tactic

/-! # Ordered exterior lift of the outer support coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem vacuumPlanarSpatial_occurrenceFibre_card
    {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ} (S : Finset I) (hS : S.card = n) :
    ((Finset.univ : Finset (Fin n → I)).filter
      (fun u => Function.Injective u ∧ Finset.univ.image u = S)).card = n.factorial := by
  classical
  let order : Fin n → I := S.orderEmbOfFin hS
  have ho : Function.Injective order := (S.orderEmbOfFin hS).injective
  have him : Finset.univ.image order = S := Finset.image_orderEmbOfFin_univ S hS
  let F (π : Equiv.Perm (Fin n)) := order ∘ π
  have hF : Function.Injective F := by
    intro π σ h
    apply Equiv.ext
    intro j
    exact ho (congrFun h j)
  have hEnum :
      ((Finset.univ : Finset (Fin n → I)).filter
          (fun u => Function.Injective u ∧ Finset.univ.image u = S)) =
        Finset.univ.image F := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hu,hU⟩
      have hr : Set.range u = Set.range order := by
        simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
          congrArg (fun V : Finset I => (V : Set I)) (hU.trans him.symm)
      let π := (Equiv.ofInjective u hu).trans
        ((Set.equivOfEq hr).trans (Equiv.ofInjective order ho).symm)
      refine ⟨π, funext fun j => ?_⟩
      exact congrArg Subtype.val ((Equiv.ofInjective order ho).apply_symm_apply
        ((Set.equivOfEq hr) (Equiv.ofInjective u hu j)))
    · rintro ⟨π,rfl⟩
      refine ⟨ho.comp π.injective, ?_⟩
      change Finset.univ.image (order ∘ π) = S
      rw [← Finset.image_image, Finset.image_univ_of_surjective π.surjective, him]
  rw [hEnum, Finset.card_image_of_injective _ hF, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

/-- An arbitrary linear substitution of the finite physical occurrences
commutes with the ordered expansion of a positive-degree support table.
The coefficient before substitution is ordered in the original occurrence
basis, even when the substitution has several output flavours per input. -/
theorem vacuumPlanarSpatial_liftPositiveSupport
    {I X M : Type*} [Fintype I] [LinearOrder I] [LinearOrder X]
    [AddCommGroup M] [Module ℂ M] (occ : I ↪ X)
    (K : Finset X → ℂ) (P : (X →₀ ℂ) →ₗ[ℂ] M)
    (hOne : ∀ i, K {occ i} = 0) :
    (∑ S : Finset I, if S.Nonempty then
        K (S.image occ) •
          ExteriorAlgebra.map P (initialEndpoint_exteriorBasis (S.image occ)) else 0) =
      ∑ n ∈ Finset.range (Fintype.card I + 1), if 2 ≤ n then
        (n.factorial : ℂ)⁻¹ • ∑ u : Fin n → I,
          initialEndpoint_orderedSupport K (occ ∘ u) •
            ExteriorAlgebra.ιMulti ℂ n (fun i => P (Finsupp.single (occ (u i)) 1)) else 0 := by
  classical
  let Z (S : Finset I) :=
    K (S.image occ) • ExteriorAlgebra.map P (initialEndpoint_exteriorBasis (S.image occ))
  have hterm (n : ℕ) (u : Fin n → I) :
      initialEndpoint_orderedSupport K (occ ∘ u) •
          ExteriorAlgebra.ιMulti ℂ n (fun i => P (Finsupp.single (occ (u i)) 1)) =
        if Function.Injective u then Z (Finset.univ.image u) else 0 := by
    have hmap : ExteriorAlgebra.map P (initialEndpoint_word (occ ∘ u)) =
        ExteriorAlgebra.ιMulti ℂ n (fun i => P (Finsupp.single (occ (u i)) 1)) := by
      rw [initialEndpoint_word, ExteriorAlgebra.map_apply_ιMulti]
      rfl
    rw [← hmap, ← map_smul]
    by_cases hu : Function.Injective u
    · rw [ite_eq_left hu, initialEndpoint_orderedSupport_word K _ (occ.injective.comp hu)]
      unfold Z
      rw [Finset.image_image, map_smul]
    · rw [ite_eq_right hu, initialEndpoint_orderedSupport_repeated K _
        (fun h => hu (Function.Injective.of_comp h)), zero_smul, map_zero]
  have hdegree (n : ℕ) :
      ((n.factorial : ℂ)⁻¹) • (∑ u : Fin n → I,
          if Function.Injective u then Z (Finset.univ.image u) else 0) =
        ∑ S : Finset I, if S.card = n then Z S else 0 := by
    let f (u : Fin n → I) := Finset.univ.image u
    let R (S : Finset I) :=
      (Finset.univ : Finset (Fin n → I)).filter
        (fun u => Function.Injective u ∧ f u = S)
    have hreindex :
        (∑ u : Fin n → I, if Function.Injective u then Z (f u) else 0) =
          ∑ S : Finset I, ∑ u ∈ R S, Z S := by
      calc
        _ = ∑ u : Fin n → I, ∑ S : Finset I,
              if Function.Injective u ∧ f u = S then Z S else 0 := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hu : Function.Injective u
          · simp only [hu, true_and, ite_true]
            rw [Finset.sum_eq_single (f u)]
            · simp only [ite_true]
            · intro S _ hn
              exact ite_eq_right hn.symm
            · simp
          · simp [hu]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro S _
          exact (Finset.sum_filter _ _).symm
    rw [hreindex, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hs : S.card = n
    · have hcard : (R S).card = n.factorial := vacuumPlanarSpatial_occurrenceFibre_card S hs
      rw [ite_eq_left hs, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
    · have hempty : R S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨hinj,he⟩ := (Finset.mem_filter.mp hu).2
        have hcard := Finset.card_image_of_injective Finset.univ hinj
        change (f u).card = (Finset.univ : Finset (Fin n)).card at hcard
        rw [he, Finset.card_univ, Fintype.card_fin] at hcard
        exact hs hcard
      rw [ite_eq_right hs, hempty, Finset.sum_empty, smul_zero]
  have htermDegree (n : ℕ) :
      (if 2 ≤ n then (n.factorial : ℂ)⁻¹ •
        ∑ u : Fin n → I, initialEndpoint_orderedSupport K (occ ∘ u) •
          ExteriorAlgebra.ιMulti ℂ n (fun i => P (Finsupp.single (occ (u i)) 1)) else 0) =
      ∑ S : Finset I, if 2 ≤ S.card ∧ S.card = n then Z S else 0 := by
    by_cases hn : 2 ≤ n
    · simp only [ite_eq_left hn, hterm, hdegree]
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : S.card = n <;> simp [h, hn]
    · rw [ite_eq_right hn]
      symm
      exact Finset.sum_eq_zero (fun S _ => ite_eq_right
        (fun h : 2 ≤ S.card ∧ S.card = n => hn (h.2 ▸ h.1)))
  simp_rw [htermDegree]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : 2 ≤ S.card
  · have hmem : S.card ∈ Finset.range (Fintype.card I + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))
    rw [Finset.sum_eq_single_of_mem S.card hmem]
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      simp only [hS, true_and, ite_true, ite_eq_left hne, Z]
    · intro n _ hn
      exact ite_eq_right (fun h : 2 ≤ S.card ∧ S.card = n => hn h.2.symm)
  · have hz : (∑ n ∈ Finset.range (Fintype.card I + 1),
        if 2 ≤ S.card ∧ S.card = n then Z S else 0) = 0 :=
      Finset.sum_eq_zero (fun _ _ => ite_eq_right fun h => hS h.1)
    rw [hz]
    by_cases hne : S.Nonempty
    · have hp : 0 < S.card := Finset.card_pos.mpr hne
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
      rw [ite_eq_left hne, hi, Finset.image_singleton, hOne, zero_smul]
    · exact ite_eq_right hne

/-- The original occurrence corresponding to a retained zero-jet position.
Its lattice coordinate is reflected in the original outer output window. -/
@[expose] def vacuumPlanarSpatial_originalOccurrence (V : Finset Pt) : Fin 2 × V ↪ FieldOccurrence where
  toFun x := (Fin.castLE (by decide : 2 ≤ 4) x.1, -x.2.val)
  inj' := by
    intro x y h
    apply Prod.ext
    · exact Fin.castLE_injective (by decide : 2 ≤ 4) (congrArg (fun z : FieldOccurrence => z.1) h)
    · exact Subtype.ext (neg_injective (congrArg (fun z : FieldOccurrence => z.2) h))

/-- The ket for one retained jet in the ordered Fermi decomposition. -/
@[expose] noncomputable def vacuumPlanarSpatial_jetPhase
    (p : Fin 2 → ℝ × ℝ) (a : Fin 4) (x : Pt) : ℂ :=
  Complex.exp (Complex.I *
    (sourceMomentumDot (infraredSignedMomentum a (p (infraredLabelFlavor a)))
      (rgIntegerDisplacement x) : ℂ))

private theorem vacuumPlanarSpatial_jetPhase_product {n : ℕ}
    (p : Fin 2 → ℝ × ℝ) (a : Fin n → Fin 4) (x : Fin n → Pt) :
    (∏ i, vacuumPlanarSpatial_jetPhase p (a i) (x i)) = infraredFermiPhase p a x := by
  simp only [vacuumPlanarSpatial_jetPhase, infraredFermiPhase, Finset.mul_sum,
    Complex.exp_sum]

/-- Relabel the four quasiparticles as a flavour and an original colour. -/
@[expose] def vacuumPlanarSpatial_flavorColor : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

private theorem vacuumPlanarSpatial_flavorColor_original
    (f c : Fin 2) :
    initialEndpoint_originalColor (vacuumPlanarSpatial_flavorColor (f,c)) =
      Fin.castLE (by decide : 2 ≤ 4) c := by
  fin_cases f <;> fin_cases c <;> rfl

/-- The reflected physical generator splits into both undifferentiated
flavours which belong to the finite section. -/
@[expose] noncomputable def vacuumPlanarSpatial_outerSubstitution
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (V : Finset Pt) (p : Fin 2 → ℝ × ℝ) (g : JetLeg × V → M) :
    (FieldOccurrence →₀ ℂ) →ₗ[ℂ] M :=
  (Finsupp.basisSingleOne : Module.Basis FieldOccurrence ℂ (FieldOccurrence →₀ ℂ)).constr ℂ
    (fun x => if h : x ∈ Set.range (vacuumPlanarSpatial_originalOccurrence V) then
      let j := (Equiv.ofInjective _ (vacuumPlanarSpatial_originalOccurrence V).injective).symm ⟨x,h⟩
      ∑ f : Fin 2, let a := vacuumPlanarSpatial_flavorColor (f,j.1)
        vacuumPlanarSpatial_jetPhase p a j.2.val • g ((a,JetMultiIndex.zero),j.2)
    else 0)

theorem vacuumPlanarSpatial_outerSubstitution_retained
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (V : Finset Pt) (p : Fin 2 → ℝ × ℝ) (g : JetLeg × V → M) (j : Fin 2 × V) :
    vacuumPlanarSpatial_outerSubstitution V p g
      (Finsupp.single (vacuumPlanarSpatial_originalOccurrence V j) 1) =
      ∑ f : Fin 2, let a := vacuumPlanarSpatial_flavorColor (f,j.1)
        vacuumPlanarSpatial_jetPhase p a j.2.val • g ((a,JetMultiIndex.zero),j.2) := by
  unfold vacuumPlanarSpatial_outerSubstitution
  have hx : (Finsupp.basisSingleOne : Module.Basis FieldOccurrence ℂ (FieldOccurrence →₀ ℂ))
      (vacuumPlanarSpatial_originalOccurrence V j) =
      Finsupp.single (vacuumPlanarSpatial_originalOccurrence V j) 1 := rfl
  rw [← hx, Module.Basis.constr_basis]
  let e := Equiv.ofInjective _ (vacuumPlanarSpatial_originalOccurrence V).injective
  rw [dite_eq_left (Set.mem_range_self j)]
  change (∑ f : Fin 2, let j' := e.symm (e j)
    let a := vacuumPlanarSpatial_flavorColor (f,j'.1)
    vacuumPlanarSpatial_jetPhase p a j'.2.val • g ((a,JetMultiIndex.zero),j'.2)) = _
  rw [e.symm_apply_apply]

/-- The ordered raw coefficient in each degree of the lifted outer polynomial
includes the full Fermi phase and uses exactly the retained zero jets. -/
theorem vacuumPlanarSpatial_outerSubstitution_order
    [LinearOrder FieldOccurrence] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (V : Finset Pt) (p : Fin 2 → ℝ × ℝ) (g : JetLeg × V → M)
    (K : Finset FieldOccurrence → ℂ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ u : Fin n → Fin 2 × V,
      initialEndpoint_orderedSupport K (vacuumPlanarSpatial_originalOccurrence V ∘ u) •
        ExteriorAlgebra.ιMulti ℂ n (fun i => vacuumPlanarSpatial_outerSubstitution V p g
          (Finsupp.single (vacuumPlanarSpatial_originalOccurrence V (u i)) 1))) =
      ∑ a : Fin n → Fin 4, ∑ x : Fin n → V,
        coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p) n
          (fun i => (a i, JetMultiIndex.zero)) (fun i => (x i).val) •
          ExteriorAlgebra.ιMulti ℂ n (fun i => g ((a i, JetMultiIndex.zero),x i)) := by
  classical
  let label (u : Fin n → Fin 2 × V) (f : Fin n → Fin 2) (i : Fin n) :=
    vacuumPlanarSpatial_flavorColor (f i, (u i).1)
  let e₀ : (Fin 2 × V) × Fin 2 ≃ Fin 4 × V :=
    ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm).trans
      (Equiv.prodCongr vacuumPlanarSpatial_flavorColor (Equiv.refl V))
  let e₁ : ((Fin n → Fin 2 × V) × (Fin n → Fin 2)) ≃
      (Fin n → Fin 4) × (Fin n → V) :=
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2 × V) (fun _ => Fin 2)).symm.trans
      ((Equiv.arrowCongr (Equiv.refl (Fin n)) e₀).trans
        (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 4) (fun _ => V)))
  let row (z : (Fin n → Fin 4) × (Fin n → V)) :=
    coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p) n
      (fun i => (z.1 i,JetMultiIndex.zero)) (fun i => (z.2 i).val) •
      ExteriorAlgebra.ιMulti ℂ n (fun i => g ((z.1 i, JetMultiIndex.zero),z.2 i))
  change _ = ∑ a, ∑ x, row (a,x)
  rw [← Fintype.sum_prod_type row, ← e₁.sum_comp row, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp only [vacuumPlanarSpatial_outerSubstitution_retained]
  rw [show (ExteriorAlgebra.ιMulti ℂ n) (fun i => ∑ f : Fin 2,
        vacuumPlanarSpatial_jetPhase p (vacuumPlanarSpatial_flavorColor (f,(u i).1)) (u i).2.val •
          g ((vacuumPlanarSpatial_flavorColor (f,(u i).1),JetMultiIndex.zero),(u i).2)) =
      ∑ f : Fin n → Fin 2, (ExteriorAlgebra.ιMulti ℂ n)
        (fun i => vacuumPlanarSpatial_jetPhase p (label u f i) (u i).2.val •
          g ((label u f i,JetMultiIndex.zero),(u i).2)) from
        (ExteriorAlgebra.ιMulti ℂ n).toMultilinearMap.map_sum _]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have hocc : initialEndpoint_originalTuple (label u f) (fun i => -(u i).2.val) =
      vacuumPlanarSpatial_originalOccurrence V ∘ u := by
    funext i
    exact Prod.ext (vacuumPlanarSpatial_flavorColor_original (f i) (u i).1) rfl
  change _ = row (label u f, fun i => (u i).2)
  simp only [row, coefficientRgZeroJetRaw, hn, true_and,
    coefficientRgTorusFirstStepOrderedBulkKernel, hocc]
  rw [← vacuumPlanarSpatial_jetPhase_product]
  rw [show (ExteriorAlgebra.ιMulti ℂ n) (fun i => vacuumPlanarSpatial_jetPhase p
      (label u f i) (u i).2.val • g ((label u f i, JetMultiIndex.zero), (u i).2)) =
    (∏ i, vacuumPlanarSpatial_jetPhase p (label u f i) (u i).2.val) •
      (ExteriorAlgebra.ιMulti ℂ n) (fun i => g ((label u f i, JetMultiIndex.zero), (u i).2))
    from (ExteriorAlgebra.ιMulti ℂ n).toMultilinearMap.map_smul_univ _ _, smul_smul]
  rw [ite_eq_left (fun _ : Fin n => True.intro)]

end TiltedIsing.Impl.RG.Packet3

