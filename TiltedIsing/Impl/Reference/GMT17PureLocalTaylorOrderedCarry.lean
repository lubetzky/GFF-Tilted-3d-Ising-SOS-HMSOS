-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrimCarry
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestartSymmetry
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestartSymmetry
import Mathlib.Tactic

/-! # Carry and chiral symmetry in the spatially ordered restart -/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

variable {N : ℕ} (rank : TaylorTrimLeg N → ℕ)

private theorem orderedWord_repr_self_ne_zero (S : Finset (Fin (2*taylorJetDim N))) :
    (monomialBasis (taylorJetDim N)).repr
      ((taylorTrimOrderedBasisWord rank S).map TaylorTrimLeg.field).prod S ≠ 0 := by
  rw [taylorTrimOrderedBasisWord_prod, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (taylorTrimBasisRankPerm rank S)) with h | h <;> simp [h]

/-- The scalar word is annihilated by the spatially ordered remainder. -/
@[simp] theorem taylorTrimLinearOrdered_one (c0 L : ℝ) (k : ℕ) :
    taylorTrimLinearOrdered c0 L k rank false (1 : Algebra (taylorJetDim N)) = 0 := by
  rw [← monomialBasis_empty, taylorTrimLinearOrdered, Module.Basis.constr_basis]
  simp [taylorTrimOrderedBasisWord, taylorTrimWord]

/-- The signed spatially ordered trim acts as the identity on the
irrelevant carry. This requires no comparison between the two orders. -/
theorem taylorTrimLinearOrdered_eq_self_of_irrelevant (c0 L : ℝ) (k : ℕ)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 →
      Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
        ∑ g ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite g)).2) :
    taylorTrimLinearOrdered c0 L k rank false Y = Y := by
  let B := monomialBasis (taylorJetDim N)
  rw [← B.sum_repr Y, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul]
  by_cases h : B.repr Y S = 0
  · simp only [h, zero_smul]
  obtain ⟨he,h₂,hr⟩ := hY S h
  let word := taylorTrimOrderedBasisWord rank S
  have hl : word.length = S.card := by simp [word, taylorTrimOrderedBasisWord]
  have hd := sum_taylorWord_labels_of_coord_ne_zero
    (fun g => taylorJetDegree ((taylorJetEquiv N).symm (genSite g)).2) word S
    (orderedWord_repr_self_ne_zero rank S)
  simp only [TaylorTrimLeg.genSite_index, Equiv.symm_apply_apply] at hd
  have hw := taylorTrimWord_eq_of_irrelevant c0 L k word (hl.symm ▸ he) (hl.symm ▸ h₂)
    (by simpa only [hl, hd, TaylorTrimLeg.order] using hr)
  congr 1
  change taylorTrimLinearOrdered c0 L k rank false (monomialBasis (taylorJetDim N) S) = _
  rw [taylorTrimLinearOrdered, Module.Basis.constr_basis]
  simp only [Bool.false_eq_true, ite_false, ← show word = taylorTrimOrderedBasisWord rank S from rfl, hw]
  rw [show word = taylorTrimOrderedBasisWord rank S from rfl, taylorTrimOrderedBasisWord_prod, smul_smul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (taylorTrimBasisRankPerm rank S)) with h | h <;> simp [h, B]

/-- The ordered Taylor remainder preserves independent chiral
neutrality before averaging over the root. -/
theorem taylorTrimLinearOrdered_remainder_chiral_of_invariant
    (u : ℤˣ → ℂˣ) (c0 L : ℝ) (k : ℕ) (Y : Algebra (taylorJetDim N))
    (hY : siteScaleBy (taylorJetChiralWeight u) Y = Y) :
    siteScaleBy (taylorJetChiralWeight u) (taylorTrimLinearOrdered c0 L k rank false Y) =
      taylorTrimLinearOrdered c0 L k rank false Y := by
  classical
  let B := monomialBasis (taylorJetDim N)
  let f := taylorJetChiralWeight (N := N) u
  conv_lhs => rw [← B.sum_repr Y]
  conv_rhs => rw [← B.sum_repr Y]
  simp only [map_sum, map_smul, B, taylorTrimLinearOrdered, Module.Basis.constr_basis,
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
    let word := taylorTrimOrderedBasisWord rank S
    obtain ⟨hinj, he⟩ := coord_taylorWord_ne_zero_support word S
      (orderedWord_repr_self_ne_zero rank S)
    have hi (a : TaylorTrimLeg N) : chiralLegWeight u (a.plus,a.site.1.2) = f a.index := by
      simp only [f, taylorJetChiralWeight, TaylorTrimLeg.genBlack_index,
        TaylorTrimLeg.genSite_index, Equiv.symm_apply_apply, chiralLegWeight]
      cases a.plus <;> rfl
    have hprod : (((word.map fun a => (a.plus,a.site.1.2)).map (chiralLegWeight u))).prod = 1 := by
      simp only [List.map_map, Function.comp_def, hi]
      rw [← List.ofFn_getElem_eq_map, List.prod_ofFn, ← hneutral, ← he,
        Finset.prod_image (fun i _ j _ hij => hinj hij)]
      rfl
    rw [chiral_remainderWord, hprod, one_smul]

end TiltedIsing.Impl.Reference.GMT20Parameters
