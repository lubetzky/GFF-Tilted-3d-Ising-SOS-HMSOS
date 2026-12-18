-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorInitial
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrimPatches
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorInitial
import Mathlib.Tactic

/-! # Symmetries of the Taylor restart

The sampled differences preserve the independent chiral charges
used in the local-polynomial identification.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private noncomputable def chiralLegWeight (u : ℤˣ → ℂˣ) (s : Bool × ℤˣ) : ℂ :=
  if s.1 then (u s.2 : ℂ)⁻¹ else (u s.2 : ℂ)

private theorem chiral_orderedWord {N : ℕ} (u : ℤˣ → ℂˣ)
    (word : List (TaylorTrimLeg N)) :
    siteScaleBy (taylorJetChiralWeight u) (word.map TaylorTrimLeg.field).prod =
      ((word.map (fun a => (a.plus,a.site.1.2))).map (chiralLegWeight u)).prod •
        (word.map TaylorTrimLeg.field).prod := by
  induction word with
  | nil => simp
  | cons a word ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih, TaylorTrimLeg.field,
      taylorJetChiralWeight_generator, chiralLegWeight, smul_mul_smul_comm]

private theorem chiral_patch {N : ℕ} (u : ℤˣ → ℂˣ) (p : TaylorTrimPatch N)
    (c0 L : ℝ) (k : ℕ) :
    siteScaleBy (taylorJetChiralWeight u) (p.value c0 L k) =
      ((p.sourceWord.map (fun a => (a.plus,a.site.1.2))).map (chiralLegWeight u)).prod •
        p.value c0 L k := by
  simp only [p.value_eq_sum, map_sum, map_smul, chiral_orderedWord, p.map_species_word,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun c : ℂ => c • ((p.word j i).map TaylorTrimLeg.field).prod) (mul_comm _ _)

private theorem chiral_remainderWord {N : ℕ} (u : ℤˣ → ℂˣ)
    (word : List (TaylorTrimLeg N)) (c0 L : ℝ) (k : ℕ) :
    siteScaleBy (taylorJetChiralWeight u) (taylorTrimWord c0 L k word).2 =
      ((word.map (fun a => (a.plus,a.site.1.2))).map (chiralLegWeight u)).prod •
        (taylorTrimWord c0 L k word).2 := by
  rw [taylorTrimWord_remainder_eq_patches]
  cases h : taylorTrimPatches word with
  | none => exact chiral_orderedWord u word
  | some ps =>
    simp only [map_list_sum, List.map_map, List.smul_sum, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [chiral_patch, (taylorTrimPatch_support word ps h p hp p.anchor.point 0).1]
    simp only [List.map_map, Function.comp_def]

/-- The sampled Taylor subtraction preserves the independent chiral
neutrality of the input. -/
theorem taylorTrimLinear_remainder_chiral_of_invariant {N : ℕ}
    (u : ℤˣ → ℂˣ) (c0 L : ℝ) (k : ℕ) (Y : Algebra (taylorJetDim N))
    (hY : siteScaleBy (taylorJetChiralWeight u) Y = Y) :
    siteScaleBy (taylorJetChiralWeight u) (taylorTrimLinear c0 L k false Y) =
      taylorTrimLinear c0 L k false Y := by
  classical
  let B := monomialBasis (taylorJetDim N)
  let f := taylorJetChiralWeight (N := N) u
  conv_lhs => rw [← B.sum_repr Y]
  conv_rhs => rw [← B.sum_repr Y]
  simp only [map_sum, map_smul, B, taylorTrimLinear, Module.Basis.constr_basis,
    Bool.false_eq_true, ite_false]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : B.repr Y S = 0
  · have hz : (monomialBasis (taylorJetDim N)).repr Y S = 0 := hS
    simp only [hz, zero_smul]
  · have hneutral : ∏ i ∈ S, f i = 1 := by
      have h := congrArg (B.coord S) hY
      rw [coord_siteScaleBy] at h
      exact mul_right_cancel₀ (by simpa only [Module.Basis.coord_apply] using hS)
        (h.trans (one_mul _).symm)
    have hword : (((taylorTrimBasisWord S).map (fun a => (a.plus,a.site.1.2))).map
        (chiralLegWeight u)).prod = 1 := by
      have hi (a : TaylorTrimLeg N) : chiralLegWeight u (a.plus,a.site.1.2) = f a.index := by
        simp only [f, taylorJetChiralWeight, TaylorTrimLeg.genBlack_index,
          TaylorTrimLeg.genSite_index, Equiv.symm_apply_apply, chiralLegWeight]
        cases a.plus <;> rfl
      have hlist : ((taylorTrimBasisWord S).map (fun a => (a.plus,a.site.1.2))).map
          (chiralLegWeight u) = (taylorTrimBasisWord S).map (f ∘ TaylorTrimLeg.index) := by
        rw [List.map_map]
        exact List.map_congr_left fun a _ => hi a
      rw [hlist, taylorTrimBasisWord, List.map_ofFn, List.prod_ofFn]
      simp only [Function.comp_apply]
      have hidx (i : Fin S.card) :
          (⟨!(genBlack (S.orderEmbOfFin rfl i)),
            (taylorJetEquiv N).symm (genSite (S.orderEmbOfFin rfl i))⟩ : TaylorTrimLeg N).index =
            S.orderEmbOfFin rfl i := by
        apply Fin.ext
        have hg := (S.orderEmbOfFin rfl i).isLt
        unfold TaylorTrimLeg.index
        simp only [Equiv.apply_symm_apply, genBlack]
        by_cases hm : (S.orderEmbOfFin rfl i).val < taylorJetDim N
        · simp [hm, siteBlackIndex, genSite]
        · simp [hm, siteWhiteIndex, genSite]
          omega
      simp only [hidx]
      rw [← Finset.prod_coe_sort] at hneutral
      exact (Fintype.prod_equiv (S.orderIsoOfFin rfl).toEquiv _
        (fun i : S => f i) (fun _ => rfl)).trans hneutral
    rw [chiral_remainderWord, hword, one_smul]

private theorem chiral_translate_comm {N : ℕ} (u : ℤˣ → ℂˣ) (a : Fin N × Fin N)
    (Y : Algebra (taylorJetDim N)) :
    siteScaleBy (taylorJetChiralWeight u) (taylorJetTranslate a Y) =
      taylorJetTranslate a (siteScaleBy (taylorJetChiralWeight u) Y) := by
  have h : (siteScaleBy (taylorJetChiralWeight u)).comp (taylorJetTranslate a) =
      (taylorJetTranslate a).comp (siteScaleBy (taylorJetChiralWeight u)) := by
    apply ExteriorAlgebra.hom_ext
    refine (Pi.basisFun ℂ (Fin (2*taylorJetDim N))).ext fun i => ?_
    let s := (taylorJetEquiv N).symm (genSite i)
    let p := !(genBlack i)
    have hi : ExteriorAlgebra.ι ℂ ((Pi.basisFun ℂ (Fin (2*taylorJetDim N))) i) =
        taylorJetGenerator N p s := by
      rw [Pi.basisFun_apply, taylorJetGenerator, Equiv.apply_symm_apply]
      congr 1
      have h := fastVector_eq i
      cases hb : genBlack i <;> simpa only [p, hb, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true] using h.symm
    change siteScaleBy _ (taylorJetTranslate a (ExteriorAlgebra.ι ℂ _)) =
      taylorJetTranslate a (siteScaleBy _ (ExteriorAlgebra.ι ℂ _))
    rw [hi, taylorJetTranslate_initialGenerator, map_smul, taylorJetChiralWeight_generator,
      taylorJetChiralWeight_generator, map_smul, taylorJetTranslate_initialGenerator, smul_smul, smul_smul]
    have hs : (taylorJetShift a s).1.2 = s.1.2 := rfl
    rw [hs, mul_comm (wrapSign s.1.1 a)]
  exact AlgHom.congr_fun h Y

/-- Signed lattice averaging also preserves chiral neutrality. -/
theorem taylorJetGridAverage_chiral_of_invariant {N : ℕ} (u : ℤˣ → ℂˣ)
    (Y : Algebra (taylorJetDim N)) (hY : siteScaleBy (taylorJetChiralWeight u) Y = Y) :
    siteScaleBy (taylorJetChiralWeight u) (taylorJetGridAverage N Y) = taylorJetGridAverage N Y := by
  simp only [taylorJetGridAverage, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    map_smul, map_sum, chiral_translate_comm, hY]

/-- On-site quadratic corrections are invariant under the twisted
translations, since both factors receive the same sign. -/
theorem taylorJetTranslate_taylorJetLocalQuadratic {N : ℕ} (a : Fin N × Fin N)
    (ν : ℤˣ → ℂ) (γ : ℤˣ → ℂ × ℂ) :
    taylorJetTranslate a (taylorJetLocalQuadratic N ν γ) = taylorJetLocalQuadratic N ν γ := by
  letI : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt a.1.isLt)⟩
  have hpair (j : Fin N × Fin N) (w : ℤˣ) (o : TaylorJetOrder) :
      taylorJetTranslate a (taylorJetGenerator N true ((j,w),0) *
        taylorJetGenerator N false ((j,w),o)) =
      taylorJetGenerator N true ((j+a,w),0) * taylorJetGenerator N false ((j+a,w),o) := by
    simp only [map_mul, taylorJetTranslate_initialGenerator, smul_mul_smul_comm,
      wrapSign_mul_self, one_smul]
    rfl
  let F (j : Fin N × Fin N) :=
    ∑ w : ℤˣ, taylorJetGenerator N true ((j,w),0) *
      (ν w • taylorJetGenerator N false ((j,w),0) +
        (γ w).1 • taylorJetGenerator N false ((j,w),(1,0)) +
        (γ w).2 • taylorJetGenerator N false ((j,w),(0,1)))
  change taylorJetTranslate a (∑ j, F j) = ∑ j, F j
  rw [map_sum]
  have h (j : Fin N × Fin N) : taylorJetTranslate a (F j) = F (j+a) := by
    simp only [F, mul_add, mul_smul_comm, map_sum, map_add, map_smul, hpair]
  simp only [h]
  exact Equiv.sum_comp (Equiv.addRight a) F

/-- An on-site quadratic correction has matching black and white
chiralities and thus carries zero chiral charge. -/
theorem siteScaleBy_taylorJetChiralWeight_localQuadratic {N : ℕ} (u : ℤˣ → ℂˣ)
    (ν : ℤˣ → ℂ) (γ : ℤˣ → ℂ × ℂ) :
    siteScaleBy (taylorJetChiralWeight u) (taylorJetLocalQuadratic N ν γ) =
      taylorJetLocalQuadratic N ν γ := by
  have hpair (j : Fin N × Fin N) (w : ℤˣ) (o : TaylorJetOrder) :
      siteScaleBy (taylorJetChiralWeight u) (taylorJetGenerator N true ((j,w),(0,0)) *
        taylorJetGenerator N false ((j,w),o)) =
      taylorJetGenerator N true ((j,w),(0,0)) * taylorJetGenerator N false ((j,w),o) := by
    simp only [map_mul, taylorJetChiralWeight_generator, Bool.false_eq_true, ite_true, ite_false,
      smul_mul_smul_comm, inv_mul_cancel₀ (Units.ne_zero (u w)), one_smul]
  simp only [taylorJetLocalQuadratic, mul_add, mul_smul_comm, map_sum, map_add, map_smul, hpair]

/-- The full finite correction has both symmetries of the prescribed
endpoint at every volume. -/
theorem taylorJetLocalPolynomial_symmetries {N : ℕ} (L : ℝ) (r : LocalValues) :
    (∀ a, taylorJetTranslate a (taylorJetLocalPolynomial L N r) =
      taylorJetLocalPolynomial L N r) ∧
    (∀ u, siteScaleBy (taylorJetChiralWeight u) (taylorJetLocalPolynomial L N r) =
      taylorJetLocalPolynomial L N r) := by
  constructor
  · intro a
    simp only [taylorJetLocalPolynomial, map_smul, map_add, taylorJetTranslate_taylorJetLocalQuadratic,
      taylorJetTranslate_taylorJetQuartic]
  · intro u
    simp only [taylorJetLocalPolynomial, map_smul, map_add, siteScaleBy_taylorJetChiralWeight_localQuadratic,
      siteScaleBy_taylorJetChiralWeight_taylorJetQuartic]

end TiltedIsing.Impl.Reference.GMT20Parameters
