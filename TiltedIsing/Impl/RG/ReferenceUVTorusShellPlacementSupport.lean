-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesExternalNaturality
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellRetainedSlots
import Mathlib.Tactic

/-! # Exterior support of shell placements

Independent scaling of the output generators tests their multiplicities
before any absolute values.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private noncomputable def outputScaling {d : ℕ} (c : Fin (2*d) → ℂ) :
    GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
  (Pi.basisFun ℂ (Fin (2*d))).constr ℂ (fun j => c j • (Pi.basisFun ℂ (Fin (2*d))) j)

private theorem outputScaling_monomial {d : ℕ} (c : Fin (2*d) → ℂ)
    (s : Finset (Fin (2*d))) :
    ExteriorAlgebra.map (outputScaling c) (monomialBasis d s) =
      (∏ j ∈ s, c j) • monomialBasis d s := by
  let b := Pi.basisFun ℂ (Fin (2*d))
  let e := s.orderEmbOfFin rfl
  have hmono : monomialBasis d s =
      ExteriorAlgebra.ιMulti ℂ s.card (fun i => b (e i)) := by
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : s.card = s.card)]
    rfl
  rw [hmono, ExteriorAlgebra.map_apply_ιMulti]
  simp only [Function.comp_def, outputScaling, Module.Basis.constr_basis, b,
    AlternatingMap.map_smul_univ]
  have hc : (∏ i : Fin s.card, c (e i)) = ∏ j ∈ s, c j := by
    calc
      _ = ∏ j : s, c j.val :=
        Fintype.prod_equiv (s.orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl)
      _ = _ := Finset.prod_attach s c
  rw [hc]

private theorem outputScaling_coord {d : ℕ} (c : Fin (2*d) → ℂ)
    (u : Finset (Fin (2*d))) (F : Algebra d) :
    (monomialBasis d).coord u (ExteriorAlgebra.map (outputScaling c) F) =
      (∏ j ∈ u, c j) * (monomialBasis d).coord u F := by
  have h : ((monomialBasis d).coord u).comp
        (ExteriorAlgebra.map (outputScaling c)).toLinearMap =
        (∏ j ∈ u, c j) • (monomialBasis d).coord u := by
    apply (monomialBasis d).ext
    intro s
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, outputScaling_monomial,
      map_smul, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h <;> simp_all
  exact LinearMap.congr_fun h F

/-- A placement whose generator multiplicities differ from the desired
coordinate has zero shell weight. The weight may be chosen independently
for each generator. -/
theorem referenceUV_shellPlacement_coord_eq_zero_of_weights_ne
    {r n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin r → ℕ) (v : ∀ i, Fin (f i) → GeneratorSpace n)
    (k : ∀ i, Fin (f i) → Option (Fin (2*d))) (u : Finset (Fin (2*d)))
    (c : Fin (2*d) → ℂ)
    (hne : (∏ i, ∏ j, (k i j).elim 1 c) ≠ ∏ j ∈ u, c j) :
    let B := fun i => ExteriorAlgebra.ιMulti ℂ (f i) (fun j =>
      (k i j).elim (v i j, 0) (fun a => (0, (Pi.basisFun ℂ (Fin (2*d))) a)))
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C B) = 0 := by
  classical
  intro B
  let P := outputScaling c
  let w := fun i j => (k i j).elim 1 c
  have hword (i : Fin r) :
      ExteriorAlgebra.map (firstTreeExternalGeneratorMap (n := n) P) (B i) =
        (∏ j, w i j) • B i := by
    have hs (j : Fin (f i)) :
        firstTreeExternalGeneratorMap (n := n) P
          ((k i j).elim (v i j, 0) (fun a => (0, (Pi.basisFun ℂ (Fin (2*d))) a))) =
        w i j • ((k i j).elim (v i j, 0) (fun a => (0, (Pi.basisFun ℂ (Fin (2*d))) a))) := by
      rcases hk : k i j with _ | a <;>
        simp [w, hk, firstTreeExternalGeneratorMap, P, outputScaling]
    unfold B
    rw [ExteriorAlgebra.map_apply_ιMulti]
    simp only [Function.comp_def, hs, AlternatingMap.map_smul_univ]
  have h := congrArg ((monomialBasis d).coord u)
    (firstTreeExternalCumulant_naturality C P B)
  rw [outputScaling_coord c] at h
  simp only [hword, ← firstSourceCumulantMultilinear_gaussian,
    MultilinearMap.map_smul_univ, map_smul, smul_eq_mul] at h
  have hz : ((∏ i, ∏ j, w i j) - ∏ j ∈ u, c j) *
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant C B) = 0 := by
    rw [sub_mul, sub_eq_zero]
    simpa only [firstSourceCumulantMultilinear_gaussian] using h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

/-- A labeled placement with a missing, repeated, or extraneous
external generator contributes zero to the specified output monomial. -/
theorem referenceUV_shellPlacement_coord_eq_zero_of_multiplicity_ne
    {r n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin r → ℕ) (v : ∀ i, Fin (f i) → GeneratorSpace n)
    (k : ∀ i, Fin (f i) → Option (Fin (2*d))) (u : Finset (Fin (2*d)))
    (a : Fin (2*d))
    (hne : (Finset.univ.filter (fun p : Σ i, Fin (f i) => k p.1 p.2 = some a)).card ≠
      if a ∈ u then 1 else 0) :
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C (fun i =>
      ExteriorAlgebra.ιMulti ℂ (f i) (fun j => (k i j).elim (v i j, 0)
        (fun l => (0, (Pi.basisFun ℂ (Fin (2*d))) l))))) = 0 := by
  classical
  let c (l : Fin (2*d)) : ℂ := if l = a then 2 else 1
  apply referenceUV_shellPlacement_coord_eq_zero_of_weights_ne C f v k u c
  have hleft : (∏ i, ∏ j, (k i j).elim 1 c) =
      (2 : ℂ) ^ (Finset.univ.filter (fun p : Σ i, Fin (f i) => k p.1 p.2 = some a)).card := by
    rw [← Fintype.prod_sigma']
    have he (p : Σ i, Fin (f i)) : (k p.1 p.2).elim 1 c =
        if k p.1 p.2 = some a then 2 else 1 := by
      cases hk : k p.1 p.2 <;> simp [c]
    simp_rw [he]
    rw [← Finset.prod_filter, Finset.prod_const]
  have hright : (∏ j ∈ u, c j) = (2 : ℂ) ^ (if a ∈ u then 1 else 0 : ℕ) := by
    unfold c
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    by_cases ha : a ∈ u
    · have he : u.filter (fun j => j = a) = {a} := by ext j; aesop
      simp [ha, he]
    · have he : u.filter (fun j => j = a) = ∅ := by ext j; aesop
      simp [ha, he]
  rw [hleft, hright]
  intro h
  apply hne
  apply pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
  by_cases ha : a ∈ u <;> simpa [Complex.norm_pow, ha] using congrArg norm h

/-- In the exterior basis indexed by the output word, every specified
label must occur once among the retained slots. -/
theorem referenceUV_shellPlacement_coord_eq_zero_of_labelCount_ne_one
    {r n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin r → ℕ) (v : ∀ i, Fin (f i) → GeneratorSpace n)
    (u : Finset (Fin (2*d))) (k : ∀ i, Fin (f i) → Option (Fin u.card))
    (a : Fin u.card)
    (ha : (Finset.univ.filter (fun p : Σ i, Fin (f i) => k p.1 p.2 = some a)).card ≠ 1) :
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C (fun i =>
      ExteriorAlgebra.ιMulti ℂ (f i) (fun j => (k i j).elim (v i j, 0)
        (fun l => (0, (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl l)))))) = 0 := by
  classical
  let E := u.orderEmbOfFin rfl
  let K (i : Fin r) (j : Fin (f i)) := (k i j).map E
  have hm (p : Σ i, Fin (f i)) : K p.1 p.2 = some (E a) ↔ k p.1 p.2 = some a := by
    cases hk : k p.1 p.2 with
    | none => simp [K, hk]
    | some z => simp [K, hk, E.injective.eq_iff]
  have hK : (Finset.univ.filter (fun p : Σ i, Fin (f i) => K p.1 p.2 = some (E a))).card ≠
      if E a ∈ u then 1 else 0 := by
    have hmem : E a ∈ u := Finset.orderEmbOfFin_mem u rfl a
    simpa only [hm, ite_eq_left hmem] using ha
  have hz := referenceUV_shellPlacement_coord_eq_zero_of_multiplicity_ne C f v K u (E a) hK
  simpa only [K, E, Option.elim_map, Function.comp_def] using hz

/-- The finite set of surviving slots in one block of a placement. -/
@[expose] noncomputable def referenceUV_placedSlots {r t : ℕ} {f : Fin r → ℕ}
    (k : ∀ i, Fin (f i) → Option (Fin t)) (i : Fin r) : Finset (Fin (f i)) :=
  Finset.univ.filter fun j => (k i j).isSome

/-- The retained occurrences of a placement enumerate all output
labels, each with multiplicity one. -/
@[expose] def referenceUV_hasUniquePlacementLabels {r t : ℕ} {f : Fin r → ℕ}
    (k : ∀ i, Fin (f i) → Option (Fin t)) : Prop :=
  ∀ a : Fin t,
    (Finset.univ.filter (fun p : Σ i, Fin (f i) => k p.1 p.2 = some a)).card = 1

/-- If every external label occurs once, the placement defines the
retained-slot equivalence used by the spatial contraction. -/
theorem referenceUV_retainedSlotEquiv_exists_of_uniqueLabels
    {r t : ℕ} {f : Fin r → ℕ} (k : ∀ i, Fin (f i) → Option (Fin t))
    (h : ∀ a : Fin t,
      (Finset.univ.filter (fun p : Σ i, Fin (f i) => k p.1 p.2 = some a)).card = 1) :
    ∃ e : Fin t ≃ Σ i, ↥(referenceUV_placedSlots k i),
      ∀ a, k (e a).1 (e a).2.val = some a := by
  classical
  have hex (a : Fin t) : ∃! p : Σ i, Fin (f i), k p.1 p.2 = some a := by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (h a)
    have he (q : Σ i, Fin (f i)) : k q.1 q.2 = some a ↔ q = p := by
      calc
        _ ↔ q ∈ Finset.univ.filter (fun p : Σ i, Fin (f i) => k p.1 p.2 = some a) := by simp
        _ ↔ _ := by rw [hp, Finset.mem_singleton]
    exact ⟨p, (he p).2 rfl, fun _ hq => (he _).1 hq⟩
  choose p hp hu using hex
  let R := referenceUV_placedSlots k
  let P : Fin t → Σ i, ↥(R i) := fun a =>
    ⟨(p a).1, ⟨(p a).2, by simp [R, referenceUV_placedSlots, hp a]⟩⟩
  have hforget (a : Fin t) : k (P a).1 (P a).2.val = some a := hp a
  refine ⟨Equiv.ofBijective P ⟨?_, ?_⟩, hforget⟩
  · intro a b hab
    exact Option.some.inj ((hforget a).symm.trans (hab ▸ hforget b))
  · rintro ⟨i, j⟩
    have hj : (k i j.val).isSome := (Finset.mem_filter.mp j.property).2
    cases ha : k i j.val with
    | none => simp [ha] at hj
    | some a =>
      refine ⟨a, ?_⟩
      have he : (⟨i,j.val⟩ : Σ i, Fin (f i)) = p a := hu a ⟨i,j.val⟩ ha
      let Q : (Σ i, ↥(R i)) → Σ i, Fin (f i) := fun x => ⟨x.1,x.2.val⟩
      have hQ : Function.Injective Q := by
        rintro ⟨i,x⟩ ⟨j,y⟩ w
        have hindex : i = j := congrArg Sigma.fst w
        subst j
        have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp w).2
        exact congrArg (Sigma.mk i) (Subtype.ext hv)
      exact hQ he.symm

/-- Match each output label to the unique slot carrying it. -/
noncomputable def referenceUV_placedSlotEquiv {r t : ℕ} {f : Fin r → ℕ}
    (k : ∀ i, Fin (f i) → Option (Fin t)) (h : referenceUV_hasUniquePlacementLabels k) :
    Fin t ≃ Σ i, ↥(referenceUV_placedSlots k i) :=
  (referenceUV_retainedSlotEquiv_exists_of_uniqueLabels k h).choose

theorem referenceUV_placedSlotEquiv_apply {r t : ℕ} {f : Fin r → ℕ}
    (k : ∀ i, Fin (f i) → Option (Fin t)) (h : referenceUV_hasUniquePlacementLabels k)
    (a : Fin t) :
    k (referenceUV_placedSlotEquiv k h a).1 (referenceUV_placedSlotEquiv k h a).2.val = some a :=
  (referenceUV_retainedSlotEquiv_exists_of_uniqueLabels k h).choose_spec a

/-- The phase weight of a placement only uses the retained positions.
The inverse slot equivalence supplies the original output label in
each incoming block. -/
theorem referenceUV_placedSlots_weight_eq_product
    {r t : ℕ} {f : Fin r → ℕ}
    (k : ∀ i, Fin (f i) → Option (Fin t))
    (e : Fin t ≃ Σ i, ↥(referenceUV_placedSlots k i))
    (he : ∀ a, k (e a).1 (e a).2.val = some a)
    (w : ∀ i, Fin (f i) → Fin t → ℂ) (i : Fin r) :
    (∏ j, (k i j).elim 1 (w i j)) =
      ∏ j : ↥(referenceUV_placedSlots k i), w i j.val (e.symm ⟨i,j⟩) := by
  classical
  let R := referenceUV_placedSlots k i
  let F (j : Fin (f i)) := (k i j).elim 1 (w i j)
  have hR (j : Fin (f i)) (_ : j ∈ Finset.univ) (hj : j ∉ R) : F j = 1 := by
    cases h : k i j with
    | none => simp [F, h]
    | some a => exact False.elim (hj (by simp [R, referenceUV_placedSlots, h]))
  calc
    _ = ∏ j ∈ R, F j := (Finset.prod_subset (Finset.subset_univ R) hR).symm
    _ = ∏ j : R, F j.val := (Finset.prod_attach R F).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      have h := he (e.symm ⟨i,j⟩)
      rw [e.apply_symm_apply] at h
      simp [F, h]

/-- A Fourier generator test contributes only where the chirality and
colour of the surviving slot match the requested output label. The
matching condition depends solely on the placement and the two words. -/
theorem referenceUV_placedSlots_labelWeight
    {r t : ℕ} {f : Fin r → ℕ}
    (k : ∀ i, Fin (f i) → Option (Fin t))
    (e : Fin t ≃ Σ i, ↥(referenceUV_placedSlots k i))
    (he : ∀ a, k (e a).1 (e a).2.val = some a)
    (α : Fin t → Bool × Bool) (β : ∀ i, Fin (f i) → Bool × Bool)
    (w : ∀ i, Fin (f i) → Fin t → ℂ) :
    (∏ i, ∏ j, (k i j).elim 1 (fun a => if α a = β i j then w i j a else 0)) =
      if ∀ a, α a = β (e a).1 (e a).2.val then
        ∏ a, w (e a).1 (e a).2.val a
      else 0 := by
  classical
  have hfactor (i : Fin r) := referenceUV_placedSlots_weight_eq_product k e he
    (fun i j a => if α a = β i j then w i j a else 0) i
  simp_rw [hfactor]
  rw [← Fintype.prod_sigma']
  have hprod : (∏ p : Σ i, ↥(referenceUV_placedSlots k i),
      if α (e.symm p) = β p.1 p.2.val then w p.1 p.2.val (e.symm p) else 0) =
      ∏ a, if α a = β (e a).1 (e a).2.val then w (e a).1 (e a).2.val a else 0 := by
    symm
    exact Fintype.prod_equiv e _ _ (fun a => by rw [e.symm_apply_apply])
  rw [hprod]
  split_ifs with hmatch
  · exact Finset.prod_congr rfl fun a _ => ite_eq_left (hmatch a)
  · push_neg at hmatch
    obtain ⟨a, ha⟩ := hmatch
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

end TiltedIsing.Impl.RG
