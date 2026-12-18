-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedCarry
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestartStepBound
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedCarry
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalCorrection
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorQuarticActivity
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestartStepBound
import Mathlib.Tactic

/-! # Local correction in the ordered Taylor restart

An on-site input keeps its common position when reordered. Its linear
contribution therefore vanishes after Taylor subtraction, including
the scalar contraction.
-/

public section

open scoped InnerProductSpace

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

variable {N : ℕ} (rank : TaylorTrimLeg N → ℕ)

section

variable (c0 L : ℝ) (k : ℕ)

private theorem trim_ordered_onsite_pair_basis (p q : TaylorTrimLeg N)
    (hp : p.order = 0) (hq : q.order = 0 ∨
      q.order = taylorCoordinateOrder false ∨ q.order = taylorCoordinateOrder true)
    (hsite : p.point = q.point) (S : Finset (Fin (2 * taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (p.field * q.field) S ≠ 0) :
    S.card = 2 ∧ taylorTrimLinearOrdered c0 L k rank false (monomialBasis (taylorJetDim N) S) = 0 := by
  classical
  have hS' : (monomialBasis (taylorJetDim N)).repr
      (([p,q].map TaylorTrimLeg.field).prod) S ≠ 0 := by simpa using hS
  obtain ⟨hinj, he⟩ := coord_taylorWord_ne_zero_support [p,q] S hS'
  have hcard : S.card = 2 := by
    rw [← he, Finset.card_image_of_injective _ hinj]
    simp
  have hlen : (taylorTrimOrderedBasisWord rank S).length = 2 := by simpa [taylorTrimOrderedBasisWord] using hcard
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  have hlabels (v : TaylorTrimLeg N) (hv : v ∈ taylorTrimOrderedBasisWord rank S) :
      (v.point = p.point ∧ v.order = p.order) ∨ (v.point = q.point ∧ v.order = q.order) := by
    rw [taylorTrimOrderedBasisWord, List.mem_ofFn] at hv
    obtain ⟨i, rfl⟩ := hv
    let j := taylorTrimBasisRankPerm rank S i
    have hi := S.orderEmbOfFin_mem rfl j
    have hi' := (congrArg (fun Q => S.orderEmbOfFin rfl j ∈ Q) he).mpr hi
    obtain ⟨l, _, hj⟩ := Finset.mem_image.mp hi'
    let v := legFromJetIndex (S.orderEmbOfFin rfl j)
    change (v.point = p.point ∧ v.order = p.order) ∨ (v.point = q.point ∧ v.order = q.order)
    dsimp only [v]
    simp only [legFromJetIndex, TaylorTrimLeg.point, TaylorTrimLeg.order, ← hj, TaylorTrimLeg.genSite_index,
      Equiv.symm_apply_apply]
    have hmem : [p,q].get l = p ∨ [p,q].get l = q := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using List.get_mem [p,q] l
    rcases hmem with hjp | hjq
    · exact Or.inl ⟨congrArg TaylorTrimLeg.point hjp, congrArg TaylorTrimLeg.order hjp⟩
    · exact Or.inr ⟨congrArg TaylorTrimLeg.point hjq, congrArg TaylorTrimLeg.order hjq⟩
  have hdegree (o : TaylorJetOrder) : taylorJetDegree o ≤ 1 →
      o = 0 ∨ o = taylorCoordinateOrder false ∨ o = taylorCoordinateOrder true := by
    obtain ⟨i, j⟩ := o
    fin_cases i <;> fin_cases j <;> decide
  have ho (o : TaylorJetOrder) (h : o = 0 ∨
      o = taylorCoordinateOrder false ∨ o = taylorCoordinateOrder true) :
      taylorJetDegree o ≤ 1 := by
    rcases h with rfl | rfl | rfl <;> decide
  let d (i : Fin (2*taylorJetDim N)) :=
    taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2
  have hd (v : TaylorTrimLeg N) : d v.index = taylorJetDegree v.order := by
    simp [d, TaylorTrimLeg.genSite_index, TaylorTrimLeg.order]
  have hsum := sum_taylorWord_labels_of_coord_ne_zero d [p,q] S hS'
  have hbound : (∑ i ∈ S, d i) ≤ 1 := by
    rw [hsum]
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hd,
      hp, show taylorJetDegree 0 = 0 from rfl, zero_add] using ho q.order hq
  have hrepr : (monomialBasis (taylorJetDim N)).repr
      (((taylorTrimOrderedBasisWord rank S).map TaylorTrimLeg.field).prod) S ≠ 0 := orderedWord_repr_self_ne_zero rank S
  have he' := sum_taylorWord_labels_of_coord_ne_zero d (taylorTrimOrderedBasisWord rank S) S hrepr
  have hsum' : taylorJetDegree a.order + taylorJetDegree b.order ≤ 1 := by
    rw [he', hab] at hbound
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hd] using hbound
  have hoa := hdegree a.order (by omega)
  have hob := hdegree b.order (by omega)
  refine ⟨hcard, ?_⟩
  simp only [taylorTrimLinearOrdered, Module.Basis.constr_basis, Bool.false_eq_true, ite_false, hab]
  rw [show (taylorTrimWord c0 L k [a,b]).2 = 0 from ?_, smul_zero]
  apply taylorTrimWord_pair_onsite c0 L k a b
  · rcases hlabels a (by simp [hab]) with ha | ha <;>
      rcases hlabels b (by simp [hab]) with hb | hb <;>
      simp [ha.1, hb.1, hsite]
  · rcases hoa with ha | ha | ha <;> rcases hob with hb | hb | hb <;>
      try simp [ha, hb]
    all_goals exfalso; simpa [ha, hb, taylorCoordinateOrder, taylorJetDegree] using hsum'

private theorem trim_ordered_localQuadratic_of_pair (nu : ℤˣ → ℂ)
    (grad : ℤˣ → ℂ × ℂ) (F : Algebra (taylorJetDim N) →ₗ[ℂ] Algebra (taylorJetDim N))
    (hF : ∀ S : Finset (Fin (2 * taylorJetDim N)), S.card = 2 →
      taylorTrimLinearOrdered c0 L k rank false (monomialBasis (taylorJetDim N) S) = 0 →
      F (monomialBasis (taylorJetDim N) S) = 0) :
    F (taylorJetLocalQuadratic N nu grad) = 0 := by
  have hPair (j : Fin N × Fin N) (w : ℤˣ) (o : TaylorJetOrder)
      (ho : o = 0 ∨ o = taylorCoordinateOrder false ∨ o = taylorCoordinateOrder true) :
      F (taylorJetGenerator N true ((j, w), (0, 0)) * taylorJetGenerator N false ((j, w), o)) = 0 := by
    let p : TaylorTrimLeg N := ⟨true, ((j, w), 0)⟩
    let q : TaylorTrimLeg N := ⟨false, ((j, w), o)⟩
    change F (p.field * q.field) = 0
    rw [← (monomialBasis (taylorJetDim N)).sum_repr (p.field * q.field), map_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [map_smul]
    by_cases hS : (monomialBasis (taylorJetDim N)).repr (p.field * q.field) S = 0
    · simp [hS]
    · obtain ⟨hc, ht⟩ := trim_ordered_onsite_pair_basis rank c0 L k p q rfl ho rfl S hS
      rw [hF S hc ht, smul_zero]
  rw [taylorJetLocalQuadratic, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  simp only [mul_add, mul_smul_comm, map_add, map_smul]
  rw [hPair j w (0, 0) (Or.inl rfl),
    hPair j w (1, 0) (Or.inr (Or.inl rfl)),
    hPair j w (0, 1) (Or.inr (Or.inr rfl))]
  simp

/-- The degree-two same-site finite correction has zero trimmed part. -/
theorem taylorTrimLinearOrdered_localQuadratic_eq_zero (nu : ℤˣ → ℂ)
    (grad : ℤˣ → ℂ × ℂ) :
    taylorTrimLinearOrdered c0 L k rank false (taylorJetLocalQuadratic N nu grad) = 0 :=
  trim_ordered_localQuadratic_of_pair rank c0 L k nu grad _ (fun _ _ h => h)

/-- The order-one contribution of the same-site quadratic correction
vanishes after trimming, including its scalar self-contraction. -/
theorem taylorTrimLinearOrdered_one_localQuadratic_eq_zero
    (C : Matrix (Fin (taylorJetDim N)) (Fin (taylorJetDim N)) ℂ)
    (u v : Fin (taylorJetDim N) → CorrectGramSpace)
    (hgram : ∀ i j, C i j = ⟪u i, v j⟫_ℂ)
    {γ : ℝ} (hu : ∀ i, ‖u i‖ ≤ γ) (hv : ∀ j, ‖v j‖ ≤ γ)
    (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ) :
    taylorTrimLinearOrdered c0 L k rank false
      (siteLogCoefficient C (taylorJetLocalQuadratic N nu grad) 1) = 0 := by
  let ψ := (externalCovarianceFunctional C).comp (diagSub (taylorJetDim N)).toLinearMap
  have hψ (Y : Algebra (taylorJetDim N)) : ψ Y = siteLogCoefficient C Y 1 := by
    simp [ψ, siteLogCoefficient, gaussianCovarianceJointCumulant,
      gaussianJointCumulant_singleton, externalCovarianceFunctional_doubled]
  rw [← hψ]
  apply trim_ordered_localQuadratic_of_pair rank c0 L k nu grad ((taylorTrimLinearOrdered c0 L k rank false).comp ψ)
  intro S hS hT
  let B := monomialBasis (taylorJetDim N)
  let Z := siteLogCoefficient C (B S) 1 - B S
  have hZ (V : Finset (Fin (2 * taylorJetDim N))) (hV : V ≠ ∅) : B.repr Z V = 0 := by
    by_contra hn
    have h := siteLogCoefficient_one_sub_coord_support C u v hgram hu hv S V
      (by rw [hS]; decide) (by simpa only [B, Z, Module.Basis.coord_apply] using hn)
    have hp := Finset.nonempty_iff_ne_empty.mpr hV |>.card_pos
    omega
  have hz : taylorTrimLinearOrdered c0 L k rank false Z = 0 := by
    rw [← B.sum_repr Z, map_sum]
    refine Finset.sum_eq_zero fun V _ => ?_
    rw [map_smul]
    by_cases hV : V = ∅
    · subst V
      simp only [B, monomialBasis_empty, taylorTrimLinearOrdered_one, smul_zero]
    · rw [hZ V hV, zero_smul]
  change taylorTrimLinearOrdered c0 L k rank false (ψ (B S)) = 0
  rw [hψ, ← sub_add_cancel (siteLogCoefficient C (B S) 1) (B S), map_add]
  change taylorTrimLinearOrdered c0 L k rank false Z + taylorTrimLinearOrdered c0 L k rank false (B S) = 0
  rw [hz, hT, add_zero]

end

/-- The complete linear trim removes the prescribed on-site quartic,
with the ordering sign from the exterior basis included. -/
theorem taylorTrimLinearOrdered_taylorJetQuartic_eq_zero (c0 L : ℝ) (k : ℕ) :
    taylorTrimLinearOrdered c0 L k rank false (taylorJetQuartic N) = 0 := by
  classical
  rw [taylorJetQuartic, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  let T := Finset.univ.image (taylorQuarticLeg N j)
  have hcard : T.card = 4 := by
    rw [show T = Finset.univ.image (taylorQuarticLeg N j) from rfl,
      Finset.card_image_of_injective _ (taylorQuarticLeg_injective N j)]
    simp
  obtain ⟨s, hs⟩ := prod_ι_single_eq_sign_smul T 4 hcard (taylorQuarticLeg N j)
    (taylorQuarticLeg_injective N j)
    (fun i => Finset.mem_image_of_mem (taylorQuarticLeg N j) (Finset.mem_univ i))
  simp only [taylorQuarticLeg_word]
  rw [hs, map_smul, taylorTrimLinearOrdered, Module.Basis.constr_basis]
  simp only [Bool.false_eq_true, ite_false]
  have hsite (v : TaylorTrimLeg N) (hv : v ∈ taylorTrimOrderedBasisWord rank T) :
      v.point = j ∧ v.order = (0, 0) := by
    rw [taylorTrimOrderedBasisWord, List.mem_ofFn] at hv
    obtain ⟨i, rfl⟩ := hv
    have hi := T.orderEmbOfFin_mem rfl (taylorTrimBasisRankPerm rank T i)
    obtain ⟨ℓ, _, hℓ⟩ := Finset.mem_image.mp hi
    simp only [legFromJetIndex, TaylorTrimLeg.point, TaylorTrimLeg.order, ← hℓ, genSite_taylorQuarticLeg,
      Equiv.symm_apply_apply, true_and]
    rfl
  have hlen : (taylorTrimOrderedBasisWord rank T).length = 4 := by simpa [taylorTrimOrderedBasisWord] using hcard
  obtain ⟨a, b, d, e, hw⟩ := List.length_eq_four.mp hlen
  have ha := hsite a (by simp [hw])
  have hb := hsite b (by simp [hw])
  have hd := hsite d (by simp [hw])
  have he := hsite e (by simp [hw])
  rw [hw, taylorTrimWord_quartic_onsite c0 L k a b d e
    (hb.1.trans ha.1.symm) (hd.1.trans ha.1.symm) (he.1.trans ha.1.symm)
    ha.2 hb.2 hd.2 he.2, smul_zero, smul_zero]

/-- The order-one term of the actual rescaled finite local correction
lies in the kernel of the irrelevant projection. -/
theorem taylorTrimLinearOrdered_one_rescaled_localPolynomial_eq_zero
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {L : ℝ} (hL : 0 < L) (hN : 0 < N) (k : ℕ)
    (z a : ℂ) (r : LocalValues) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    taylorTrimLinearOrdered c0 L k rank false
      (siteLogCoefficient C (siteRescaleEven a (taylorJetLocalPolynomial L N r)) 1) = 0 := by
  intro C
  let Q := taylorJetQuartic N
  let M := taylorJetLocalQuadratic N r.nu r.grad
  let u := P.taylorJetGram c0 L N k z false ∘ (taylorJetEquiv N).symm
  let v := P.taylorJetGram c0 L N k z true ∘ (taylorJetEquiv N).symm
  have hgram (i j : Fin (taylorJetDim N)) : C i j = ⟪u i,v j⟫_ℂ := by
    simpa only [C, u, v, Function.comp_apply, Equiv.apply_symm_apply] using
      (P.taylorJetCov_eq_inner c0 hL.ne' N k z ((taylorJetEquiv N).symm i) ((taylorJetEquiv N).symm j))
  let γ := (∑ i, ‖u i‖) + ∑ i, ‖v i‖
  have hu i : ‖u i‖ ≤ γ := (Finset.single_le_sum (fun j _ => norm_nonneg (u j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hv i : ‖v i‖ ≤ γ := (Finset.single_le_sum (fun j _ => norm_nonneg (v j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hM := taylorTrimLinearOrdered_one_localQuadratic_eq_zero rank c0 L k C u v hgram hu hv r.nu r.grad
  have hQ := taylorTrimLinearOrdered_taylorJetQuartic_eq_zero rank c0 L k
  have hlin (X Y : Algebra (taylorJetDim N)) (b d : ℂ) :
      siteLogCoefficient C (b • X + d • Y) 1 =
        b • siteLogCoefficient C X 1 + d • siteLogCoefficient C Y 1 := by
    simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
  have hres : siteRescaleEven a (taylorJetLocalPolynomial L N r) =
      (((L : ℂ)/N)^2 * a) • M + (((L : ℂ)/N)^2 * (r.quartic * a^2)) • Q := by
    simp only [taylorJetLocalPolynomial, map_smul, map_add, M, Q]
    rw [siteRescaleEven_eq_smul_of_card (s := 2) a _ (localQuadratic_repr_card N r),
      siteRescaleEven_eq_smul_of_card (s := 4) a _ (taylorJetQuartic_card_of_repr_ne_zero N)]
    simp only [Nat.reduceDiv, pow_one, smul_add, smul_smul]
  rw [hres, hlin, P.siteLogCoefficient_one_taylorJetQuartic c0 hc hL hN k z,
    map_add, map_smul, map_smul, hM, hQ, smul_zero, smul_zero, add_zero]

end TiltedIsing.Impl.Reference.GMT20Parameters
