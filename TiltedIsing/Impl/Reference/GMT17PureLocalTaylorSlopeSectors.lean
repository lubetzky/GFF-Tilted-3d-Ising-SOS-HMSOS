-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorNormalizedSlope
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderLimit
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorNormalizedSlope
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import all TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchorAverage
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCornerReadout
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTranslationNorm
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorQuarticAverage
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-! # Degree selection in the normalized slope test

The slope ignores both the scalar and the local quartic. Taylor
localization has no other possible sectors besides the quadratic.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem finiteSecondSlope_one (c0 L : ℝ) (w : ℤˣ) :
    finiteSecondSlope c0 L w 1 = 0 := by
  have hk (n : ℤ × ℤ) : twoPointKernel c0 L (1 : Alg (irDim c0 L)) n w = 0 := by
    classical
    by_cases hn : n ∈ irModes c0 L
    · rw [twoPointKernel_eq_weighted c0 _ hn]
      let a := irEquiv c0 L (⟨n,hn⟩,w)
      have h : (pairSet a).map (phiEmb _) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp (pairSet_nonempty a).map
      rw [← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne h, mul_zero, neg_zero]
    · simp [twoPointKernel, hn]
  simp only [finiteSecondSlope_apply, finiteLocalValues, hk, sub_self, add_zero, mul_zero]

private theorem finiteSecondSlope_localQuartic (c0 L : ℝ) (w : ℤˣ) :
    finiteSecondSlope c0 L w (localQuartic c0 L) = 0 := by
  simp only [finiteSecondSlope_apply, finiteLocalValues, twoPointKernel_localQuartic,
    sub_self, add_zero, mul_zero]

private noncomputable def averagedSlope (c0 L : ℝ) (N : ℕ) (w : ℤˣ) :
    Algebra (taylorJetDim N) →ₗ[ℂ] ℂ :=
  (finiteSecondSlope c0 L w).comp
    ((taylorGridAverage c0 L N).comp (taylorJetReadout c0 L N).toLinearMap)

private theorem averagedSlope_one (c0 L : ℝ) (N : ℕ) (w : ℤˣ) :
    averagedSlope c0 L N w 1 = 0 := by
  simp only [averagedSlope, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    taylorGridAverage, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    finiteSecondSlope_one, Finset.sum_const_zero, smul_zero]

private theorem averagedSlope_trimQuartic (c0 : ℝ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (k : ℕ) (w : ℤˣ) (a b d e : TaylorTrimLeg N) :
    averagedSlope c0 L N w (taylorTrimWord c0 L k [a,b,d,e]).1 = 0 := by
  simp only [taylorTrimWord]
  split_ifs with h
  · let f : Fin 4 → Bool × ℤˣ := ![(a.plus, a.site.1.2), (b.plus, b.site.1.2),
        (d.plus, d.site.1.2), (e.plus, e.site.1.2)]
    obtain ⟨z,hz⟩ := taylorGridAverage_jetQuartic_eq_smul c0 L hL.ne' hN hgrid a.point f
    have hv (p : TaylorTrimLeg N) (hp : p.order = 0) :
        (p.anchorAt a).field = taylorJetGenerator N p.plus ((a.point,p.site.1.2),0) := by
      change taylorJetGenerator N p.plus ((a.point,p.site.1.2),p.order) = _
      rw [hp]
    have ha : a.field = taylorJetGenerator N a.plus ((a.point,a.site.1.2),0) := by
      unfold TaylorTrimLeg.field
      exact congrArg (taylorJetGenerator N a.plus) (Prod.ext (Prod.ext rfl rfl) h.2.2.2)
    have hread := congrArg (finiteSecondSlope c0 L w) hz
    simp only [map_smul, finiteSecondSlope_localQuartic, smul_eq_mul, mul_zero] at hread
    have hp := (mul_eq_zero.mp hread).resolve_left (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne'))
    simp only [taylorTrimAnchorField, mul_smul_comm, smul_mul_assoc, map_smul]
    change _ • (_ • (_ • averagedSlope c0 L N w (a.field * _ * _ * _))) = _
    rw [ha, hv b h.1, hv d h.2.1, hv e h.2.2.1]
    have he : averagedSlope c0 L N w
        (taylorJetGenerator N a.plus ((a.point,a.site.1.2),0) *
          taylorJetGenerator N b.plus ((a.point,b.site.1.2),0) *
          taylorJetGenerator N d.plus ((a.point,d.site.1.2),0) *
          taylorJetGenerator N e.plus ((a.point,e.site.1.2),0)) = 0 := by
      simpa [averagedSlope, f, List.ofFn_succ, ← mul_assoc] using hp
    rw [he, smul_zero, smul_zero, smul_zero]
  · exact map_zero _

/-- Every normalized slope basis test outside degree two vanishes. -/
theorem normalizedTaylorSlopeReadout_basis_eq_zero_of_card_ne_two
    (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (k : ℕ) (rank : TaylorTrimLeg N → ℕ) (w : ℤˣ)
    (S : Finset (Fin (2*taylorJetDim N))) (hS : S.card ≠ 2) :
    normalizedTaylorSlopeReadout c0 L N k rank w (monomialBasis (taylorJetDim N) S) = 0 := by
  let word := taylorTrimOrderedBasisWord rank S
  have hlen : word.length ≠ 2 := by simpa [word, taylorTrimOrderedBasisWord] using hS
  have hw : averagedSlope c0 L N w (taylorTrimWord c0 L k word).1 = 0 := by
    match word, hlen with
    | [], _ => exact averagedSlope_one c0 L N w
    | [a,b], hn => exact (hn rfl).elim
    | [a,b,d,e], _ => exact averagedSlope_trimQuartic c0 hL hN hgrid k w a b d e
    | [_], _ | [_,_,_], _ | _::_::_::_::_::_, _ => exact map_zero _
  unfold normalizedTaylorSlopeReadout
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    siteScaleBy_monomial, map_smul, taylorTrimLinearOrdered, Module.Basis.constr_basis, ite_true]
  change _ • (_ • (_ • averagedSlope c0 L N w (taylorTrimWord c0 L k word).1)) = _
  rw [hw, smul_zero, smul_zero, smul_zero]

private theorem twoPointKernel_jetPair_eq_zero_of_labels (c0 L : ℝ) (N : ℕ)
    (p q : Bool) (s t : TaylorJetSite N) (n : ℤ × ℤ) (w : ℤˣ)
    (h : p = q ∨ s.1.2 ≠ t.1.2) :
    twoPointKernel c0 L (taylorJetReadout c0 L N
      (taylorJetGenerator N p s * taylorJetGenerator N q t)) n w = 0 := by
  classical
  by_cases hn : n ∈ irModes c0 L
  · let b := irEquiv c0 L (⟨n,hn⟩,w)
    let E := extSiteMap (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    let v (color : Bool) (site : TaylorJetSite N) :=
      if color then whiteVector (taylorJetEquiv N site) else blackVector (taylorJetEquiv N site)
    have hb : phiIdx' b false < phiIdx' b true := by
      change 2*b.val < 2*b.val+1
      omega
    rw [twoPointKernel_eq_weighted c0 _ hn]
    simp only [taylorJetReadout, taylorJetGenerator, AlgHom.comp_apply, map_mul, ExteriorAlgebra.map_apply_ι]
    rw [← map_mul (phiEmbed (m := irDim c0 L))]
    change -(_ * (basis _).coord ((pairSet b).map (phiEmb _))
      (phiEmbed (ExteriorAlgebra.ι ℂ (E (v p s)) * ExteriorAlgebra.ι ℂ (E (v q t))))) = _
    rw [coord_phiEmbed, pairSet, coord_pair_ι_mul_ι hb]
    have hprobe (color : Bool) (site : TaylorJetSite N) (hw : w ≠ site.1.2) :
        taylorJetProbe c0 L N color (taylorJetEquiv N site) b = 0 := by
      simp only [taylorJetProbe, b, Equiv.symm_apply_apply, probeBlack, probeWhite,
        hw, ite_false, ite_self, zero_mul]
    simp only [E, v, taylor_readout_entry]
    rcases h with rfl | hst
    · cases p <;> simp
    · by_cases hs : w = s.1.2
      · have ht : w ≠ t.1.2 := fun hw => hst (hs.symm.trans hw)
        simp [hprobe q t ht]
      · simp [hprobe p s hs]
  · simp [twoPointKernel, hn]

private theorem averagedSlope_jetPair_eq_zero_of_labels (c0 L : ℝ)
    {N : ℕ} (hN : 0 < N) (p q : Bool) (s t : TaylorJetSite N) (w : ℤˣ)
    (h : p = q ∨ s.1.2 ≠ t.1.2) :
    averagedSlope c0 L N w (taylorJetGenerator N p s * taylorJetGenerator N q t) = 0 := by
  unfold averagedSlope
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← taylorJetReadout_gridAverage c0 L hN]
  simp only [taylorJetGridAverage, LinearMap.smul_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, map_smul, map_sum]
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul, taylorJetTranslate_generator, taylorJetTranslate_generator, smul_mul_smul_comm,
    map_smul, map_smul]
  have he (n : ℤ × ℤ) := twoPointKernel_jetPair_eq_zero_of_labels c0 L N p q
    (taylorJetShift j s) (taylorJetShift j t) n w h
  simp only [finiteSecondSlope_apply, finiteLocalValues, he, sub_self, add_zero, mul_zero, smul_zero]

private theorem averagedSlope_trimPair_eq_zero_of_labels (c0 L : ℝ)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (a b : TaylorTrimLeg N) (w : ℤˣ)
    (h : a.plus = b.plus ∨ a.site.1.2 ≠ b.site.1.2) :
    averagedSlope c0 L N w (taylorTrimWord c0 L k [a,b]).1 = 0 := by
  let p := averagedSlope c0 L N w
  have hz (o : TaylorJetOrder) :
      p (a.field * taylorJetGenerator N b.plus ((a.point, b.site.1.2), o)) = 0 :=
    averagedSlope_jetPair_eq_zero_of_labels c0 L hN a.plus b.plus a.site _ w h
  have hanchor : p (a.field * (b.anchorAt a).field) = 0 := hz b.order
  change p _ = 0
  simp only [taylorTrimWord]
  split_ifs
  all_goals simp only [taylorTrimAnchorField, taylorTrimSlopeField, directionalJetOne,
    mul_add, mul_smul_comm, map_smul, map_add, hz, hanchor, smul_zero, add_zero, map_zero]

/-- A two-leg normalized slope test requires opposite colors and
one chirality, regardless of the derivative labels. -/
theorem normalizedTaylorSlopeReadout_basis_eq_zero_of_pair_labels
    (c0 L : ℝ) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (rank : TaylorTrimLeg N → ℕ) (w : ℤˣ)
    (S : Finset (Fin (2*taylorJetDim N))) (a b : TaylorTrimLeg N)
    (hword : taylorTrimOrderedBasisWord rank S = [a,b])
    (h : a.plus = b.plus ∨ a.site.1.2 ≠ b.site.1.2) :
    normalizedTaylorSlopeReadout c0 L N k rank w (monomialBasis (taylorJetDim N) S) = 0 := by
  unfold normalizedTaylorSlopeReadout
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    siteScaleBy_monomial, map_smul, taylorTrimLinearOrdered, Module.Basis.constr_basis, ite_true, hword]
  change _ • (_ • (_ • averagedSlope c0 L N w (taylorTrimWord c0 L k [a,b]).1)) = _
  rw [averagedSlope_trimPair_eq_zero_of_labels c0 L hN k a b w h, smul_zero, smul_zero, smul_zero]

/-- A single uniform slope bound covers every basis monomial after
ordering by color, position, chirality and derivative order. -/
theorem norm_normalizedTaylorSlopeReadout_basis_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      (k : ℕ) (S : Finset (Fin (2*taylorJetDim N))) (w : ℤˣ),
      ‖normalizedTaylorSlopeReadout c0 L N k taylorTrimLegLexRank w (monomialBasis (taylorJetDim N) S)‖ ≤
        C * Real.exp (κ * Real.sqrt (Metric.diam (↑(S.image (taylorJetPosition L N k)) :
          Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨C,hC,hB⟩ := norm_normalizedTaylorSlopeReadout_pair_le hκ
  refine ⟨C,hC,?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k S w
  let rank : TaylorTrimLeg N → ℕ := taylorTrimLegLexRank
  have hpos : 0 ≤ C * Real.exp (κ * Real.sqrt (Metric.diam (↑(S.image (taylorJetPosition L N k)) :
        Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by positivity
  by_cases hS : S.card = 2
  · have hlen : (taylorTrimOrderedBasisWord rank S).length = 2 := by
      simpa only [taylorTrimOrderedBasisWord, List.length_ofFn] using hS
    obtain ⟨a,b,hab⟩ := List.length_eq_two.mp hlen
    by_cases he : a.plus = b.plus ∨ a.site.1.2 ≠ b.site.1.2
    · rw [normalizedTaylorSlopeReadout_basis_eq_zero_of_pair_labels c0 L hN k rank w S a b hab he,
        norm_zero]
      exact hpos
    have hc : a.plus ≠ b.plus := fun h => he (Or.inl h)
    have hch : b.site.1.2 = a.site.1.2 := (not_ne_iff.mp fun h => he (Or.inr h)).symm
    have hsort := taylorTrimOrderedBasisWord_pairwise rank S
    rw [hab] at hsort
    have hle : rank a ≤ rank b := List.rel_of_pairwise_cons hsort (by simp)
    have ha : a.plus = false := by
      cases h : a.plus with
      | false => rfl
      | true =>
        have hb : b.plus = false := by cases hb : b.plus <;> simp_all
        exact ((taylorTrimLegLexRank_lt_of_color b a hb h).not_ge hle).elim
    have hb : b.plus = true := by cases h : b.plus <;> simp_all
    have hg (n : ℤ × ℤ) (hn : n ∈ irModes c0 L) : 2 * |n.1| < N ∧ 2 * |n.2| < N := by
      obtain ⟨h₁,h₂⟩ := hgrid n hn
      exact ⟨by linarith [abs_nonneg n.1], by linarith [abs_nonneg n.2]⟩
    exact hB c0 hL hN hg h00 h10 h01 h11 k rank S a b w hab ha hb hch
  · rw [normalizedTaylorSlopeReadout_basis_eq_zero_of_card_ne_two c0 hL hN hgrid k rank w S hS, norm_zero]
    exact hpos

/-- The slope test has the diameter bound on any retained BBF word.
Repeated indices give a zero word, and the exterior sign has unit
modulus on a word with distinct indices. -/
theorem norm_normalizedTaylorSlopeReadout_word_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      (k : ℕ) (w : ℤˣ) (T : Finset (Fin (2*taylorJetDim N))) {m : ℕ}
      (f : Fin m → Fin (2*taylorJetDim N)) (hfT : ∀ i, f i ∈ T),
      ‖normalizedTaylorSlopeReadout c0 L N k taylorTrimLegLexRank w
        (ExteriorAlgebra.ιMulti ℂ m (fun i => Pi.single (f i) 1))‖ ≤
      C * Real.exp (κ * Real.sqrt (Metric.diam (↑(T.image (taylorJetPosition L N k)) :
        Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨C,hC,hB⟩ := norm_normalizedTaylorSlopeReadout_basis_le hκ
  refine ⟨C,hC,?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k w T m f hfT
  classical
  by_cases hf : Function.Injective f
  · let S := Finset.univ.image f
    have hcard : S.card = m := by simp [S, Finset.card_image_of_injective _ hf]
    obtain ⟨u, hu⟩ := prod_ι_single_eq_sign_smul S m hcard f hf
      (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i))
    rw [← ExteriorAlgebra.ιMulti_apply] at hu
    have hsign : ‖(((u : ℤ) : ℂ))‖ = 1 := by
      rcases Int.units_eq_one_or u with h | h <;> simp [h]
    rw [hu, map_smul, smul_eq_mul, norm_mul, hsign, one_mul]
    apply (hB c0 hL hN hgrid h00 h10 h01 h11 k S w).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hκ.le
    apply Real.sqrt_le_sqrt
    have hST : S ⊆ T := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact hfT j
    exact Metric.diam_mono (Finset.coe_subset.mpr (Finset.image_subset_image hST))
      (T.image (taylorJetPosition L N k)).finite_toSet.isBounded
  · have hzero : ExteriorAlgebra.ιMulti ℂ m
        (fun i => (Pi.single (f i) 1 : GeneratorSpace (taylorJetDim N))) = 0 :=
      ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
        (fun h => hf (fun _ _ he => h (congrArg (fun x => Pi.single x (1 : ℂ)) he)))
    rw [hzero, map_zero, norm_zero]
    positivity

end TiltedIsing.Impl.Reference.GMT20Parameters
