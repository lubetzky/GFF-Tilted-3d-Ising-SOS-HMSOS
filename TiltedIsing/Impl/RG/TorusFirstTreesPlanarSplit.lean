-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputComparison
public import TiltedIsing.Impl.RG.FirstSourcesGlobalConvergence
public import TiltedIsing.Impl.RG.FirstSourcesSupportAggregation
import TiltedIsing.Impl.RG.FirstSourcesTupleRestriction
import Mathlib.Tactic

/-! # The common raw bulk series is the planar thin–fat expansion -/

@[expose] public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge Grassmann Dimers

noncomputable def torusFirstTreesPlanarSourceEquiv : TorusFirstTreesPlanarSourceEdge ≃ FirstSourceEdge where
  toFun := TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge
  invFun e := ⟨(blackVertex e.1,whiteVertex (honeycombNeighborCoord e.1 e.2)),
    (honeycomb_adj_black_iff _ _).mpr ⟨e.2,rfl⟩,rfl⟩
  left_inv e := by
    apply Subtype.ext
    have hb : blackVertex e.val.1.1 = e.val.1 := Prod.ext rfl e.property.2.symm
    obtain ⟨r,hr⟩ := (honeycomb_adj_black_iff _ _).mp (hb ▸ e.property.1)
    have ho : e.toFirstSourceEdge.2 = r := by
      change edgeOrientation e.val.1 e.val.2 = r
      rw [← hb,hr,edgeOrientation_blackNeighbor]
    refine Prod.ext hb ?_
    change whiteVertex (honeycombNeighborCoord e.val.1.1 e.toFirstSourceEdge.2) = e.val.2
    rw [ho]
    exact hr.symm
  right_inv e := by
    apply Prod.ext
    · rfl
    · exact edgeOrientation_blackNeighbor e.1 e.2

private abbrev PlanarSplitTag : TorusFirstTreesPlanarInput → Type
  | .inl _ => Bool
  | .inr _ => Unit

private instance (p : TorusFirstTreesPlanarInput) : Fintype (PlanarSplitTag p) := by
  cases p
  · change Fintype Bool
    infer_instance
  · change Fintype Unit
    infer_instance

private def planarSplitTag (p : TorusFirstTreesPlanarInput) (t : PlanarSplitTag p) : Bool :=
  match p with
  | .inl _ => t
  | .inr _ => false

private noncomputable def planarSplitInput :
    (Σ p : TorusFirstTreesPlanarInput, PlanarSplitTag p) ≃ FirstSourceCombinedInput where
  toFun x := x.1.combined (planarSplitTag x.1 x.2)
  invFun
    | .inl ⟨P,fat⟩ => ⟨.inl P,fat⟩
    | .inr e => ⟨.inr (torusFirstTreesPlanarSourceEquiv.symm e),()⟩
  left_inv := by
    rintro ⟨p,t⟩
    cases p with
    | inl P => rfl
    | inr e =>
      have h : torusFirstTreesPlanarSourceEquiv.symm (TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge e) = e :=
        torusFirstTreesPlanarSourceEquiv.symm_apply_apply e
      apply Sigma.ext
      · exact congrArg Sum.inr h
      · exact heq_of_eq rfl
  right_inv := by
    intro p
    cases p with
    | inl i => rcases i with ⟨P,fat⟩; rfl
    | inr e =>
      change Sum.inr (torusFirstTreesPlanarSourceEquiv (torusFirstTreesPlanarSourceEquiv.symm e)) = _
      rw [Equiv.apply_symm_apply]

private abbrev PlanarTupleSplitTags (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :=
  (j : Fin (i.1+1)) → PlanarSplitTag (i.2 j)

private noncomputable def planarSplitTuple :
    (Σ i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput, PlanarTupleSplitTags i) ≃
      FirstTreeInputTupleIndex FirstSourceCombinedInput where
  toFun i := ⟨i.1.1,fun j => planarSplitInput ⟨i.1.2 j,i.2 j⟩⟩
  invFun i := ⟨⟨i.1,fun j => (planarSplitInput.symm (i.2 j)).1⟩,
    fun j => (planarSplitInput.symm (i.2 j)).2⟩
  left_inv := by
    rintro ⟨⟨r,p⟩,tags⟩
    let pack (v : Fin (r+1) → Σ p : TorusFirstTreesPlanarInput, PlanarSplitTag p) :
        Σ i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput, PlanarTupleSplitTags i :=
      ⟨⟨r,fun j => (v j).1⟩,fun j => (v j).2⟩
    exact congrArg pack (funext fun j => planarSplitInput.symm_apply_apply ⟨p j,tags j⟩)
  right_inv := by
    rintro ⟨r,p⟩
    exact congrArg (fun f : Fin (r+1) → FirstSourceCombinedInput =>
      (⟨r,f⟩ : FirstTreeInputTupleIndex FirstSourceCombinedInput))
      (funext fun j => planarSplitInput.apply_symm_apply (p j))

private theorem abs_thin_add_abs_fat (x u : ℝ) (hu : 0 ≤ u) :
    |rgSplitThinCoefficient x u| + |rgSplitFatCoefficient x u| = |x| := by
  have hmin : 0 ≤ min |x| u := le_min (abs_nonneg _) hu
  have hx : min |x| u ≤ |x| := min_le_left _ _
  unfold rgSplitFatCoefficient rgSplitThinCoefficient
  split_ifs with hneg
  · have hrest : x - -min |x| u ≤ 0 := by
      rw [abs_of_neg hneg] at hx ⊢
      linarith
    rw [abs_of_nonpos (neg_nonpos.mpr hmin),abs_of_nonpos hrest,abs_of_neg hneg]
    ring
  · have hpos := le_of_not_gt hneg
    have hrest : 0 ≤ x-min |x| u := by
      rw [abs_of_nonneg hpos,sub_nonneg]
      exact min_le_left _ _
    rw [abs_of_nonneg hmin,abs_of_nonneg hrest,abs_of_nonneg hpos]
    ring

private noncomputable def planarTaggedCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (F : Finset TorusFirstTreesPlanarSourceEdge) (source : F → ℂ)
    (p : TorusFirstTreesPlanarInput) (tag : PlanarSplitTag p) : ℂ :=
  match p with
  | .inl P =>
    firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (P,tag) * TorusFirstTreesPlanarInput.sourceFactor F source (.inl P)
  | .inr e => TorusFirstTreesPlanarInput.fullCoefficient A β ξ w F source (.inr e)

private theorem tagged_sum
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (F : Finset TorusFirstTreesPlanarSourceEdge) (source : F → ℂ)
    (p : TorusFirstTreesPlanarInput) :
    (∑ tag : PlanarSplitTag p, planarTaggedCoefficient Q w F source p tag) =
      p.fullCoefficient A β ξ w F source ∧
    (∑ tag : PlanarSplitTag p, ‖planarTaggedCoefficient Q w F source p tag‖) =
      ‖p.fullCoefficient A β ξ w F source‖ := by
  cases p with
  | inr e =>
    let z := TorusFirstTreesPlanarInput.fullCoefficient A β ξ w F source (.inr e)
    change (∑ _ : Unit, z) = z ∧ (∑ _ : Unit, ‖z‖) = ‖z‖
    simp
  | inl P =>
    let z := TorusFirstTreesPlanarInput.fullCoefficient A β ξ w F source (.inl P)
    let f (t : Bool) := planarTaggedCoefficient Q w F source (.inl P) t
    change (∑ t : Bool, f t) = z ∧ (∑ t : Bool, ‖f t‖) = ‖z‖
    rw [Fintype.sum_bool,Fintype.sum_bool]
    dsimp only [f,z]
    have hcap : 0 ≤ rgSplitCutoff A β (rgPlanarPatternSize P) := Real.exp_nonneg _
    constructor
    · simp only [planarTaggedCoefficient, ← add_mul]
      rw [add_comm,firstTreeCanonicalInputCoefficient_add]
      rfl
    · simp only [planarTaggedCoefficient, firstTreeCanonicalInputCoefficient,
        Bool.false_eq_true, ite_false, ite_true, norm_mul,Complex.norm_real,Real.norm_eq_abs,
        ← add_mul, Q.planar_thin_part_definition,Q.planar_fat_part_definition]
      rw [add_comm,abs_thin_add_abs_fat _ _ hcap]
      simp only [TorusFirstTreesPlanarInput.fullCoefficient, TorusFirstTreesPlanarInput.bareCoefficient,
        TorusFirstTreesPlanarInput.edges, Sum.elim_inl, norm_mul, Complex.norm_real, Real.norm_eq_abs]

private theorem planarLogCoefficient_factor
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (cut : TorusFirstStepCutoff) (c : ℝ)
    {d r : ℕ} (site : Fin d → HexCoord) (p : Fin (r+1) → FirstSourceCombinedInput)
    (coef : Fin (r+1) → ℂ) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U (firstSourceCombinedCumulant L M cut.cutoff cut.profile.toFun
      cut.cutoff.d.1 c site p coef) / ((r+1).factorial : ℂ) =
    (∏ j, coef j) * ((monomialBasis d).coord U
      (firstSourceCombinedCumulant L M cut.cutoff cut.profile.toFun
        cut.cutoff.d.1 c site p (fun _ => 1)) / ((r+1).factorial : ℂ)) := by
  unfold firstSourceCombinedCumulant
  simp only [firstTreeCovarianceCumulant_smul_inputs,one_smul,map_smul,smul_eq_mul,mul_div_assoc]

/-- With the original scalar restored, the planar connected cumulant
is independent of the auxiliary patch choice for any input. -/
theorem torusFirstStep_bulkPlanarPatch_independent
    (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile) (c : ℝ)
    (L₁ L₂ : ℕ+) (M₁ M₂ : Dimers.PlaneHoneycombMatching) {d r : ℕ}
    (site : Fin d → HexCoord) (p : Fin (r+1) → TorusFirstTreesPlanarInput)
    (fat₁ fat₂ : Fin (r+1) → Bool) (coefficient : Fin (r+1) → ℂ) :
    firstSourceCombinedCumulant L₁ M₁ cut.cutoff cut.profile.toFun cut.cutoff.d.1 c site
      (fun v => (p v).combined (fat₁ v)) coefficient =
    firstSourceCombinedCumulant L₂ M₂ cut.cutoff cut.profile.toFun cut.cutoff.d.1 c site
      (fun v => (p v).combined (fat₂ v)) coefficient := by
  let C := Finset.univ.biUnion fun v => (p v).support.image Prod.fst
  have hs (v : Fin (r+1)) : (p v).support.image Prod.fst ⊆ C :=
    fun _ hm => Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hm⟩
  exact (torusFirstTrees_planarCombinedCumulant_eq_signedChart L₁ M₁ cut hprofile
    c site C p fat₁ hs coefficient).symm.trans
      (torusFirstTrees_planarCombinedCumulant_eq_signedChart L₂ M₂ cut hprofile
        c site C p fat₂ hs coefficient)

private theorem planarTaggedLog_factor
    (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ) {d : ℕ}
    (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (coeff : FirstSourceCombinedInput → ℂ)
    (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) (tags : PlanarTupleSplitTags i) :
    firstSourceCombinedLogCoefficient L M cut.cutoff cut.profile.toFun cut.cutoff.d.1 c
      site id coeff (planarSplitTuple ⟨i,tags⟩) U =
    (∏ j, coeff (planarSplitInput ⟨i.2 j,tags j⟩)) *
      ((monomialBasis d).coord U (firstSourceCombinedCumulant L M cut.cutoff cut.profile.toFun
        cut.cutoff.d.1 c site (fun j => (i.2 j).combined false) (fun _ => 1)) /
        ((i.1+1).factorial : ℂ)) := by
  let p (j : Fin (i.1+1)) := planarSplitInput ⟨i.2 j,tags j⟩
  have hpatch : firstSourceCombinedCumulant L M cut.cutoff cut.profile.toFun cut.cutoff.d.1 c
      site p (fun _ => 1) =
      firstSourceCombinedCumulant L M cut.cutoff cut.profile.toFun cut.cutoff.d.1 c site
        (fun j => (i.2 j).combined false) (fun _ => 1) :=
    torusFirstStep_bulkPlanarPatch_independent cut hprofile c L L M M site (r := i.1) i.2
      (fun j => planarSplitTag (i.2 j) (tags j)) (fun _ => false) (fun _ => 1)
  change (monomialBasis d).coord U (firstSourceCombinedCumulant L M cut.cutoff cut.profile.toFun
    cut.cutoff.d.1 c site p (coeff ∘ p)) / ((i.1+1).factorial : ℂ) = _
  rw [planarLogCoefficient_factor L M cut c site p (coeff ∘ p) U,hpatch]
  rfl

/-- Recombining the thin and fat labels recovers the unsplit, absolutely
summable window coefficient, with the original sources and pair order. -/
theorem torusFirstTrees_bulkSplitWindow_eq
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (source : F → ℂ)
    (c : ℝ) {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (habs : Summable (fun i => ‖torusFirstTreesPlanarKernelTerm A β ξ cut L M F source c site U i‖)) :
    let src := torusFirstTreesPlanarSource F source
    let J := F.image TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge
    let src' (e : FirstSourceEdge) := src (torusFirstTreesPlanarSourceEquiv.symm e).val
    let coeff := firstSourceCombinedCoefficient Q cut.cutoff.weights (fun _ => 1) src J src'
    let term (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :=
      firstSourceCombinedLogCoefficient L M cut.cutoff cut.profile.toFun cut.cutoff.d.1 c
        site id coeff i U
    Summable (fun i => ‖term i‖) ∧
      (∑' i, term i) = ∑' i, torusFirstTreesPlanarKernelTerm A β ξ cut L M F source c site U i := by
  intro src J src' coeff term
  let I := FirstTreeInputTupleIndex TorusFirstTreesPlanarInput
  let term₀ := torusFirstTreesPlanarKernelTerm A β ξ cut L M F source c site U
  let scalar (p : TorusFirstTreesPlanarInput) (t : PlanarSplitTag p) :=
    planarTaggedCoefficient Q cut.cutoff.weights F source p t
  have hlabel (p : TorusFirstTreesPlanarInput) (tag : PlanarSplitTag p) :
      coeff (planarSplitInput ⟨p,tag⟩) = scalar p tag := by
    cases p with
    | inl P =>
      change rgPlanarPatternSourceMultiplier P src *
          firstTreeCanonicalInputCoefficient Q cut.cutoff.weights (fun _ => 1) (P,tag) =
        firstTreeCanonicalInputCoefficient Q cut.cutoff.weights (fun _ => 1) (P,tag) *
          rgPlanarPatternSourceMultiplier P src
      exact mul_comm _ _
    | inr e =>
      let q := TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge e
      have he : torusFirstTreesPlanarSourceEquiv.symm q = e := torusFirstTreesPlanarSourceEquiv.symm_apply_apply e
      have hv : (blackVertex q.1,whiteVertex (honeycombNeighborCoord q.1 q.2)) = e.val :=
        congrArg Subtype.val he
      have hz : src' q = src e.val := congrArg (fun p : TorusFirstTreesPlanarSourceEdge => src p.val) he
      have ha : (if q ∈ J then firstSourceFreeCoefficient cut.cutoff.weights (fun _ => 1) src' q else 0) =
          rgPlanarBerezinEdgeCoefficient cut.cutoff.weights (fun _ => 1) e.val *
            (Complex.exp (src e.val)-1) := by
        by_cases hq : q ∈ J
        · rw [if_pos hq,firstSourceFreeCoefficient,hv,hz]
        · rw [if_neg hq]
          have h0 : src e.val = 0 := by
            dsimp only [src,torusFirstTreesPlanarSource]
            apply Finset.sum_eq_zero
            intro f _
            have hne : f.val.val ≠ e.val := by
              intro h
              have heq : f.val = e := Subtype.ext h
              apply hq
              exact Finset.mem_image.mpr ⟨f.val,f.property,congrArg
                TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge heq⟩
            rw [if_neg hne]
          simp [h0]
      change _ = TorusFirstTreesPlanarInput.fullCoefficient A β ξ cut.cutoff.weights F source (.inr e)
      change (if q ∈ J then firstSourceFreeCoefficient cut.cutoff.weights (fun _ => 1) src' q else 0) = _
      rw [ha]
      simp only [TorusFirstTreesPlanarInput.fullCoefficient,TorusFirstTreesPlanarInput.bareCoefficient,
        TorusFirstTreesPlanarInput.edges,TorusFirstTreesPlanarInput.sourceFactor,Sum.elim_inr,
        Finset.prod_singleton,one_mul]
      rfl
  let unit (i : I) := (monomialBasis d).coord U (firstSourceCombinedCumulant L M cut.cutoff
    cut.profile.toFun cut.cutoff.d.1 c site (fun j => (i.2 j).combined false) (fun _ => 1)) /
      ((i.1+1).factorial : ℂ)
  let full := TorusFirstTreesPlanarInput.fullCoefficient A β ξ cut.cutoff.weights F source
  have hfull (i : I) : term₀ i = (∏ j, full (i.2 j)) * unit i :=
    planarLogCoefficient_factor L M cut c site _ _ U
  have hterm (i : I) (tags : PlanarTupleSplitTags i) :
      term (planarSplitTuple ⟨i,tags⟩) = (∏ j, scalar (i.2 j) (tags j)) * unit i := by
    dsimp only [term, unit]
    rw [planarTaggedLog_factor cut hprofile L M c site U coeff i tags]
    simp_rw [hlabel]
  have hsum (i : I) :
      (∑ tags : PlanarTupleSplitTags i, term (planarSplitTuple ⟨i,tags⟩)) = term₀ i := by
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Fintype.prod_sum,hfull]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact (tagged_sum Q cut.cutoff.weights F source (i.2 j)).1
  have hm (i : I) :
      (∑ tags : PlanarTupleSplitTags i, ‖term (planarSplitTuple ⟨i,tags⟩)‖) = ‖term₀ i‖ := by
    simp_rw [hterm,norm_mul,norm_prod]
    have hp := Fintype.prod_sum (fun (j : Fin (i.1+1)) (tag : PlanarSplitTag (i.2 j)) =>
      ‖scalar (i.2 j) tag‖)
    rw [← Finset.sum_mul, ← hp,hfull,norm_mul,norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact (tagged_sum Q cut.cutoff.weights F source (i.2 j)).2
  have hnorm : Summable (fun x : Σ i : I, PlanarTupleSplitTags i =>
      ‖term (planarSplitTuple x)‖) := by
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
    refine ⟨fun _ => Summable.of_finite,?_⟩
    simp_rw [tsum_fintype,hm]
    exact habs
  refine ⟨planarSplitTuple.summable_iff.mp hnorm,?_⟩
  rw [← planarSplitTuple.tsum_eq term, hnorm.of_norm.tsum_sigma]
  simp_rw [tsum_fintype,hsum]
  rfl

/-- The planar value in the common-index limit equals the field-degree
weighted kernel of the planar first-step expansion with its thin and
fat labels. Inactive free sources contribute zero, so the equality
uses the planar theorem's finite free-source carrier. -/
theorem torusFirstTrees_bulkPlanarEffective_eq_firstSourceEffectiveKernel
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (source : F → ℂ)
    (c : ℝ) (sites : ℕ ≃ HexCoord) (d : ℕ) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites d)
    (habs : Summable (fun i => ‖torusFirstTreesPlanarKernelTerm A β ξ cut L M F source c
      (firstTreeWindowSite sites d) (firstTreeWindowLabels sites d S) i‖)) :
    let src := torusFirstTreesPlanarSource F source
    let J := F.image TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge
    let src' (e : FirstSourceEdge) := src (torusFirstTreesPlanarSourceEquiv.symm e).val
    let coeff := firstSourceCombinedCoefficient Q cut.cutoff.weights (fun _ => 1) src J src'
    torusFirstTreesBulkPlanarEffective A β ξ cut L M F source c sites S =
      (c : ℂ)^S.card * firstSourceEffectiveKernel (firstSourceFiniteInputMap J)
        (coeff ∘ firstSourceFiniteInputMap J) L M cut.cutoff cut.profile.toFun cut.cutoff.d.1 sites S := by
  intro src J src' coeff
  let e : FirstSourceFiniteInput J ↪ FirstSourceCombinedInput :=
    ⟨firstSourceFiniteInputMap J,Sum.map_injective.mpr ⟨Function.injective_id,Subtype.val_injective⟩⟩
  let global (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :=
    firstSourceGlobalCoefficient id coeff L M cut.cutoff cut.profile.toFun cut.cutoff.d.1 c sites i S
  have hglobal (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
      global i = firstSourceCombinedLogCoefficient L M cut.cutoff cut.profile.toFun
        cut.cutoff.d.1 c (firstTreeWindowSite sites d) id coeff i (firstTreeWindowLabels sites d S) := by
    dsimp only [global]
    rw [firstSourceGlobalCoefficient_eq_window _ _ _ _ _ _ _ _ _ _ _ _ hS]
    exact firstSourceCombinedSeriesTerm_coordinate _ _ _ _ _ _ _ _ _ _ _
  have hsum := (torusFirstTrees_bulkSplitWindow_eq Q cut hprofile L M F source c
    (firstTreeWindowSite sites d) (firstTreeWindowLabels sites d S) habs).2
  rw [torusFirstTrees_bulkPlanarEffective_eq_window A β ξ cut L M F source c sites d S hS, ← hsum]
  have hwindow : (∑' i, global i) =
      ∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
        firstSourceCombinedLogCoefficient L M cut.cutoff cut.profile.toFun cut.cutoff.d.1 c
          (firstTreeWindowSite sites d) id coeff i (firstTreeWindowLabels sites d S) :=
    tsum_congr hglobal
  dsimp only at hsum
  change (∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
    firstSourceCombinedLogCoefficient L M cut.cutoff cut.profile.toFun cut.cutoff.d.1 c
      (firstTreeWindowSite sites d) id coeff i (firstTreeWindowLabels sites d S)) = _
  rw [← hwindow, ← firstSourceTupleEmbedding_tsum e global]
  · unfold firstSourceEffectiveKernel firstTreeEffectiveKernel
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    exact firstSourceGlobalCoefficient_scale (firstSourceFiniteInputMap J)
      (coeff ∘ firstSourceFiniteInputMap J) L M cut.cutoff cut.profile.toFun cut.cutoff.d.1
      c sites i S
  · intro i hi j
    cases hp : i.2 j with
    | inl a => exact ⟨.inl a,rfl⟩
    | inr b =>
      by_cases hb : b ∈ J
      · exact ⟨.inr ⟨b,hb⟩,rfl⟩
      · exfalso
        apply hi
        rw [hglobal]
        unfold firstSourceCombinedLogCoefficient
        change (monomialBasis d).coord (firstTreeWindowLabels sites d S)
          (firstSourceCombinedCumulant L M cut.cutoff cut.profile.toFun cut.cutoff.d.1 c
            (firstTreeWindowSite sites d) i.2 (coeff ∘ i.2)) / _ = _
        rw [planarLogCoefficient_factor]
        have hz : (coeff ∘ i.2) j = 0 := by
          simp only [Function.comp_def,hp,coeff,firstSourceCombinedCoefficient,if_neg hb]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hz,zero_mul]

private theorem rootedPlanarWindow_norm_summable
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ}
    {ξ : Ξ} (cut : TorusFirstStepCutoff)
    (c ρ₀ : ℝ) {z : HexCoord} (hfixed : TorusFirstTreesBulkFixedOutputAt A β ξ cut c ρ₀ z)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori)
    (hscale : Filter.Tendsto (fun n => ((T n).scale : ℝ)) Filter.atTop Filter.atTop)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρmax : ρ ≤ ρ₀)
    (source : F → ℂ) (hsource : ∀ e, ‖source e‖ ≤ ρ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (d : ℕ) (S : Finset FieldOccurrence) (hW : S ⊆ firstTreeWindowSupport sites d)
    (b : Bool) (hroot : torusFirstTreesBulkOccurrence (z,b) ∈ S) :
    Summable (fun i => ‖torusFirstTreesPlanarKernelTerm A β ξ cut L M F source c
      (firstTreeWindowSite sites d) (firstTreeWindowLabels sites d S) i‖) := by
  have hsum := (torusFirstTrees_bulkWindowKernel_uniform A β ξ cut c ρ₀ hfixed
    T hT hscale F ρ hρ hρmax L M sites d S hW b hroot).1
  let y : TorusFirstTreesBulkParameters F ρ :=
    (⟨fun _ => 1, ⟨rfl,norm_one,norm_one⟩⟩,⟨source,hsource⟩)
  exact hsum y

/-- The existing planar first-step kernel with its physical norm's
field-degree factor moved into each coefficient. -/
noncomputable def torusFirstTreesWeightedPlanarKernel
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (cut : TorusFirstStepCutoff) (c : ℝ) (F : Finset TorusFirstTreesPlanarSourceEdge)
    (source : F → ℂ) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (S : Finset FieldOccurrence) : ℂ :=
    let src := torusFirstTreesPlanarSource F source
    let J := F.image TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge
    let src' (e : FirstSourceEdge) := src (torusFirstTreesPlanarSourceEquiv.symm e).val
    let coeff := firstSourceCombinedCoefficient Q cut.cutoff.weights (fun _ => 1) src J src'
    (c : ℂ)^S.card * firstSourceEffectiveKernel (firstSourceFiniteInputMap J)
      (coeff ∘ firstSourceFiniteInputMap J) L M cut.cutoff cut.profile.toFun cut.cutoff.d.1 sites S

/-- At the admissible parameters in the torus bulk limit the
comparison value is the planar first-step kernel with the identical
source data and physical field-degree weight. -/
theorem torusFirstTrees_bulkLimitPlanarIdentification
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile)
    (c ρ₀ : ℝ) {z : HexCoord} (hfixed : TorusFirstTreesBulkFixedOutputAt A β ξ cut c ρ₀ z)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori)
    (hscale : Filter.Tendsto (fun n => ((T n).scale : ℝ)) Filter.atTop Filter.atTop)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρmax : ρ ≤ ρ₀)
    (source : F → ℂ) (hsource : ∀ e, ‖source e‖ ≤ ρ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (S : Finset FieldOccurrence) (hS : FirstTreePhysicalSupport S)
    (b : Bool) (hroot : torusFirstTreesBulkOccurrence (z,b) ∈ S) :
    torusFirstTreesBulkPlanarEffective A β ξ cut L M F source c sites S =
      torusFirstTreesWeightedPlanarKernel Q cut c F source L M sites S := by
  let d := firstTreeSupportWindowSize sites S
  have hW := firstTreePhysicalSupport_subset_window sites S hS
  have hs := rootedPlanarWindow_norm_summable cut c ρ₀ hfixed T hT hscale F ρ hρ hρmax
    source hsource L M sites d S hW b hroot
  exact torusFirstTrees_bulkPlanarEffective_eq_firstSourceEffectiveKernel Q cut hprofile L M
    F source c sites d S hW hs

end TiltedIsing.Impl.RG
