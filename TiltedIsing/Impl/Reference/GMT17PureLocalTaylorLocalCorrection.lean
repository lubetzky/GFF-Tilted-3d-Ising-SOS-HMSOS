-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalAverage
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorQuarticActivity
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorContractionSupport
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorWordSupport

/-! # Order-one cancellation of the finite-size local correction

A same-site quadratic of derivative order at most one is removed by
Taylor localization. Its only first-order contraction is a scalar,
which the same projection removes. These local corrections can still
enter the connected tail at order two and higher.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

variable (c0 L : ℝ) (k : ℕ) {N : ℕ}

private theorem taylorTrimWord_pair_onsite (a b : TaylorTrimLeg N)
    (hp : b.point = a.point)
    (ho : (a.order = 0 ∧ b.order = 0) ∨
      (a.order = 0 ∧ (b.order = taylorCoordinateOrder false ∨ b.order = taylorCoordinateOrder true)) ∨
      (b.order = 0 ∧ (a.order = taylorCoordinateOrder false ∨ a.order = taylorCoordinateOrder true))) :
    (taylorTrimWord c0 L k [a, b]).2 = 0 := by
  have hd : a.displacement L b = 0 := by simp [TaylorTrimLeg.displacement, hp]
  have hn : nearestTaylorDisplacement L (0 : ℝ × ℝ) = 0 := by
    simp [nearestTaylorDisplacement, nearestTaylorPeriod]
  have h₂ : taylorTrimSecondDifference c0 L k a b = 0 := by
    simp [taylorTrimSecondDifference, hd, hn, secondTaylorJetField, directionalJetTwo]
  have h₁ := taylorTrimFirstDifference_eq_zero_of_point_eq c0 L k a b hp
  have hD (axis : Bool) : taylorTrimDerivativeDifference c0 L k a b axis = 0 := by
    simp [taylorTrimDerivativeDifference, hd, hn, firstTaylorDerivativeJetField, coordinateDirectionalJet]
  simp only [taylorTrimWord]
  split_ifs with hz hr hx hy
  · rw [h₂, mul_zero]
  · rw [h₁, mul_zero]
  · rw [hD, mul_zero]
  · rw [hD, mul_zero]
  · exfalso
    change ¬(a.order = 0 ∧ b.order = 0) at hz
    change ¬(b.order = 0 ∧ _) at hr
    change ¬(a.order = 0 ∧ _) at hx hy
    tauto

private theorem trim_onsite_pair_basis (p q : TaylorTrimLeg N)
    (hp : p.order = 0) (hq : q.order = 0 ∨
      q.order = taylorCoordinateOrder false ∨ q.order = taylorCoordinateOrder true)
    (hsite : p.point = q.point) (S : Finset (Fin (2 * taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (p.field * q.field) S ≠ 0) :
    S.card = 2 ∧ taylorTrimLinear c0 L k false (monomialBasis (taylorJetDim N) S) = 0 := by
  classical
  have hS' : (monomialBasis (taylorJetDim N)).repr
      (([p,q].map TaylorTrimLeg.field).prod) S ≠ 0 := by simpa using hS
  obtain ⟨hinj, he⟩ := coord_taylorWord_ne_zero_support [p,q] S hS'
  have hcard : S.card = 2 := by
    rw [← he, Finset.card_image_of_injective _ hinj]
    simp
  have hlen : (taylorTrimBasisWord S).length = 2 := by simpa [taylorTrimBasisWord] using hcard
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  have hlabels (v : TaylorTrimLeg N) (hv : v ∈ taylorTrimBasisWord S) :
      (v.point = p.point ∧ v.order = p.order) ∨ (v.point = q.point ∧ v.order = q.order) := by
    rw [taylorTrimBasisWord, List.mem_ofFn] at hv
    obtain ⟨i, rfl⟩ := hv
    have hi := S.orderEmbOfFin_mem rfl i
    have hi' := (congrArg (fun Q => S.orderEmbOfFin rfl i ∈ Q) he).mpr hi
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi'
    simp only [TaylorTrimLeg.point, TaylorTrimLeg.order, ← hj, TaylorTrimLeg.genSite_index,
      Equiv.symm_apply_apply]
    have hmem : [p,q].get j = p ∨ [p,q].get j = q := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using List.get_mem [p,q] j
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
      (((taylorTrimBasisWord S).map TaylorTrimLeg.field).prod) S ≠ 0 := by
    rw [taylorTrimBasisWord_prod, Module.Basis.repr_self]
    simp
  have he' := sum_taylorWord_labels_of_coord_ne_zero d (taylorTrimBasisWord S) S hrepr
  have hsum' : taylorJetDegree a.order + taylorJetDegree b.order ≤ 1 := by
    rw [he', hab] at hbound
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hd] using hbound
  have hoa := hdegree a.order (by omega)
  have hob := hdegree b.order (by omega)
  refine ⟨hcard, ?_⟩
  simp only [taylorTrimLinear, Module.Basis.constr_basis, Bool.false_eq_true, ite_false, hab]
  apply taylorTrimWord_pair_onsite c0 L k a b
  · rcases hlabels a (by simp [hab]) with ha | ha <;>
      rcases hlabels b (by simp [hab]) with hb | hb <;>
      simp [ha.1, hb.1, hsite]
  · rcases hoa with ha | ha | ha <;> rcases hob with hb | hb | hb <;>
      try simp [ha, hb]
    all_goals exfalso; simpa [ha, hb, taylorCoordinateOrder, taylorJetDegree] using hsum'

private theorem trim_localQuadratic_of_pair (nu : ℤˣ → ℂ)
    (grad : ℤˣ → ℂ × ℂ) (F : Algebra (taylorJetDim N) →ₗ[ℂ] Algebra (taylorJetDim N))
    (hF : ∀ S : Finset (Fin (2 * taylorJetDim N)), S.card = 2 →
      taylorTrimLinear c0 L k false (monomialBasis (taylorJetDim N) S) = 0 →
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
    · obtain ⟨hc, ht⟩ := trim_onsite_pair_basis c0 L k p q rfl ho rfl S hS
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
theorem taylorTrimLinear_localQuadratic_eq_zero (nu : ℤˣ → ℂ)
    (grad : ℤˣ → ℂ × ℂ) :
    taylorTrimLinear c0 L k false (taylorJetLocalQuadratic N nu grad) = 0 :=
  trim_localQuadratic_of_pair c0 L k nu grad _ (fun _ _ h => h)

/-- The order-one contribution of the same-site quadratic correction
vanishes after trimming, including its scalar self-contraction. -/
theorem taylorTrimLinear_one_localQuadratic_eq_zero
    (C : Matrix (Fin (taylorJetDim N)) (Fin (taylorJetDim N)) ℂ)
    (u v : Fin (taylorJetDim N) → CorrectGramSpace)
    (hgram : ∀ i j, C i j = ⟪u i, v j⟫_ℂ)
    {γ : ℝ} (hu : ∀ i, ‖u i‖ ≤ γ) (hv : ∀ j, ‖v j‖ ≤ γ)
    (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ) :
    taylorTrimLinear c0 L k false
      (siteLogCoefficient C (taylorJetLocalQuadratic N nu grad) 1) = 0 := by
  let ψ := (externalCovarianceFunctional C).comp (diagSub (taylorJetDim N)).toLinearMap
  have hψ (Y : Algebra (taylorJetDim N)) : ψ Y = siteLogCoefficient C Y 1 := by
    simp [ψ, siteLogCoefficient, gaussianCovarianceJointCumulant,
      gaussianJointCumulant_singleton, externalCovarianceFunctional_doubled]
  rw [← hψ]
  apply trim_localQuadratic_of_pair c0 L k nu grad ((taylorTrimLinear c0 L k false).comp ψ)
  intro S hS hT
  let B := monomialBasis (taylorJetDim N)
  let Z := siteLogCoefficient C (B S) 1 - B S
  have hZ (V : Finset (Fin (2 * taylorJetDim N))) (hV : V ≠ ∅) : B.repr Z V = 0 := by
    by_contra hn
    have h := siteLogCoefficient_one_sub_coord_support C u v hgram hu hv S V
      (by rw [hS]; decide) (by simpa only [B, Z, Module.Basis.coord_apply] using hn)
    have hp := Finset.nonempty_iff_ne_empty.mpr hV |>.card_pos
    omega
  have hz : taylorTrimLinear c0 L k false Z = 0 := by
    rw [← B.sum_repr Z, map_sum]
    refine Finset.sum_eq_zero fun V _ => ?_
    rw [map_smul]
    by_cases hV : V = ∅
    · subst V
      simp [B, taylorTrimLinear, taylorTrimBasisWord, taylorTrimWord]
    · rw [hZ V hV, zero_smul]
  change taylorTrimLinear c0 L k false (ψ (B S)) = 0
  rw [hψ, ← sub_add_cancel (siteLogCoefficient C (B S) 1) (B S), map_add]
  change taylorTrimLinear c0 L k false Z + taylorTrimLinear c0 L k false (B S) = 0
  rw [hz, hT, add_zero]

/-- A local correction with vanishing order-one trimmed part enters
only the connected tail. The linear carry and its contraction come
entirely from the incoming irrelevant representative. -/
theorem taylorTrimLinear_siteLogSum_eq_carry_add_tail_of_localTerm
    (P : GMT20Parameters) (hc : 0 < c0) (hL : 0 < L) (hN : 0 < N) (z f : ℂ)
    (V W : Algebra (taylorJetDim N)) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    let Y := (V + W) + f • taylorJetQuartic N
    taylorTrimLinear c0 L k false (siteLogCoefficient C W 1) = 0 →
    (∀ S, Summable fun n => (monomialBasis (taylorJetDim N)).coord S
      (siteLogCoefficient C Y n)) →
    taylorTrimLinear c0 L k false (siteLogSum C Y) =
      taylorTrimLinear c0 L k false (V + (siteLogCoefficient C V 1 - V +
        basisTsum (monomialBasis (taylorJetDim N)) (fun n => siteLogCoefficient C Y (n+2)))) := by
  dsimp only
  intro hW hsum
  rw [taylorTrimLinear_siteLogSum_eq_carry_add_tail_of_summable P c0 L N k z f (V+W) hsum,
    siteLogCoefficient_one_sub_taylorJetQuartic P c0 hc hL hN k z f (V+W)]
  have hlin (C : Matrix (Fin (taylorJetDim N)) (Fin (taylorJetDim N)) ℂ) :
      siteLogCoefficient C (V + W) 1 =
        siteLogCoefficient C V 1 + siteLogCoefficient C W 1 := by
    simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
  rw [hlin]
  simp only [map_add, map_sub, hW, add_zero]
  abel

end TiltedIsing.Impl.Reference.GMT20Parameters
