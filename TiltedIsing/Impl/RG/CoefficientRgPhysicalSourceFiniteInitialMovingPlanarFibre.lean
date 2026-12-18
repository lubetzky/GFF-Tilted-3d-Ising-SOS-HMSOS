-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPlanarTerm
public import TiltedIsing.Impl.RG.TorusFirstTreesPlanarSplit

/-! # Reindexing the signed moving planar source series -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann

/-- The labels attached to a fixed planar tuple are products of the
original thin/fat choices, with a single tag at a free-source vertex. -/
abbrev MovingPlanarTupleLabels (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :=
  ∀ j : Fin (i.1+1), MovingSourceVertexLabels (((i.2 j).combined false).map Prod.fst id)

/-- Pack one original planar vertex and its label into a combined input. -/
@[expose] noncomputable def movingPlanarVertexEquiv :
    (Σ p : TorusFirstTreesPlanarInput, MovingSourceVertexLabels ((p.combined false).map Prod.fst id)) ≃
      FirstSourceCombinedInput where
  toFun x := movingSourceLabelInput ((x.1.combined false).map Prod.fst id)
    (movingSourceVertexLabel _ x.2)
  invFun
    | .inl ⟨P,b⟩ => ⟨.inl P,b⟩
    | .inr e => ⟨.inr (torusFirstTreesPlanarSourceEquiv.symm e),()⟩
  left_inv := by
    rintro ⟨p,b⟩
    cases p with
    | inl P => rfl
    | inr e =>
      have h : torusFirstTreesPlanarSourceEquiv.symm (TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge e) = e :=
        torusFirstTreesPlanarSourceEquiv.symm_apply_apply e
      apply Sigma.ext (congrArg Sum.inr h)
      change HEq () b
      cases b
      rfl
  right_inv := by
    intro p
    cases p with
    | inl a => rcases a with ⟨P,b⟩; rfl
    | inr e =>
      change Sum.inr (torusFirstTreesPlanarSourceEquiv (torusFirstTreesPlanarSourceEquiv.symm e)) = _
      rw [Equiv.apply_symm_apply]

/-- Forgetting thin/fat labels preserves the order and all original
input repetitions. This equivalence groups the whole planar series,
with each finite label fibre kept intact. -/
@[expose] noncomputable def movingPlanarTupleEquiv :
    (Σ i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput, MovingPlanarTupleLabels i) ≃
      FirstTreeInputTupleIndex FirstSourceCombinedInput where
  toFun i := ⟨i.1.1,fun j => movingPlanarVertexEquiv ⟨i.1.2 j,i.2 j⟩⟩
  invFun i := ⟨⟨i.1,fun j => (movingPlanarVertexEquiv.symm (i.2 j)).1⟩,
    fun j => (movingPlanarVertexEquiv.symm (i.2 j)).2⟩
  left_inv := by
    rintro ⟨⟨r,p⟩,tags⟩
    let pack (v : Fin (r+1) → Σ p : TorusFirstTreesPlanarInput,
        MovingSourceVertexLabels ((p.combined false).map Prod.fst id)) :
        Σ i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput, MovingPlanarTupleLabels i :=
      ⟨⟨r,fun j => (v j).1⟩,fun j => (v j).2⟩
    exact congrArg pack (funext fun j => movingPlanarVertexEquiv.symm_apply_apply ⟨p j,tags j⟩)
  right_inv := by
    rintro ⟨r,p⟩
    exact congrArg (fun f : Fin (r+1) → FirstSourceCombinedInput =>
      (⟨r,f⟩ : FirstTreeInputTupleIndex FirstSourceCombinedInput))
      (funext fun j => movingPlanarVertexEquiv.apply_symm_apply (p j))

/-- The degree-one Taylor coefficient on a finite label fibre is exactly
the signed planar marked term. Inactive choices of a marked slot vanish
after the sum over that finite label fibre (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem movingPlanarTupleTaylor_singleEdge_sum_fibre
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (E : TorusFirstTreesPlanarSourceEdge)
    {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :
    (∑ b : MovingPlanarTupleLabels i,
      let t := movingPlanarTupleEquiv ⟨i,b⟩
      movingSourceTupleTaylor Q K.weights (Finsupp.single E.toFirstSourceEdge 1) t *
        (monomialBasis d).coord U (movingFirstSourceUnitTerm L M K q site t)) =
      torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M 1 E site U i := by
  let x j := ((i.2 j).combined false).map Prod.fst id
  let B j := MovingSourceVertexLabels (x j)
  let p (b : ∀ j, B j) j := movingSourceLabelInput (x j) (movingSourceVertexLabel (x j) (b j))
  let probe := (monomialBasis d).coord U
  let active : Finset (Fin (i.1+1)) := Finset.univ.filter fun v =>
    E.val ∈ (i.2 v).edges ∧ ∀ j ≠ v, (i.2 j).isLeft
  let f (v : Fin (i.1+1)) (b : ∀ j, B j) :=
    (∏ j, movingSourceMarkedSlotCoefficient Q K.weights E.toFirstSourceEdge
      (decide (j = v)) (x j) (b j)) * probe (movingFirstSourceUnitTerm L M K q site ⟨i.1,p b⟩)
  have hf (v : Fin (i.1+1)) (h : v ∉ active) : ∑ b, f v b = 0 := by
    rw [show (∑ b, f v b) =
        (∏ j, ∑ b : B j, movingSourceMarkedSlotCoefficient Q K.weights E.toFirstSourceEdge
          (decide (j = v)) (x j) b) *
        probe (movingFirstSourceUnitTerm L M K q site
          ⟨i.1, fun j => movingSourceLabelInput (x j) false⟩)
      from movingFirstSourceMarkedTuple_sum_labels Q K q L M E.toFirstSourceEdge site x v probe]
    have hbad : ¬ (E.val ∈ (i.2 v).edges ∧ ∀ j ≠ v, (i.2 j).isLeft) := by
      simpa only [active, Finset.mem_filter, Finset.mem_univ, true_and] using h
    obtain ⟨j, hj⟩ : ∃ j : Fin (i.1+1),
        ¬ (if decide (j = v) then E.val ∈ (i.2 j).edges else (i.2 j).isLeft = true) := by
      by_contra! hall
      exact hbad ⟨by simpa using hall v, fun j hne => by simpa [hne] using hall j⟩
    have hz : (∑ b : B j, movingSourceMarkedSlotCoefficient Q K.weights E.toFirstSourceEdge
        (decide (j = v)) (x j) b) = 0 := by
      simpa only [ite_eq_right hj] using
        movingSourceMarkedSlotCoefficient_sum_planar Q K.weights E (decide (j = v)) (i.2 j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, zero_mul]
  calc
    _ = ∑ b : (∀ j, B j), ∑ v : Fin (i.1+1), f v b := by
      apply Finset.sum_congr rfl
      intro b _
      change movingSourceTupleTaylor Q K.weights (Finsupp.single E.toFirstSourceEdge 1) ⟨i.1,p b⟩ *
        probe (movingFirstSourceUnitTerm L M K q site ⟨i.1,p b⟩) = _
      rw [movingSourceTupleTaylor_singleEdge, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [f]
      rw [show (∏ j, movingSourceMarkedSlotCoefficient Q K.weights E.toFirstSourceEdge
        (decide (j = v)) (x j) (b j)) =
          (∏ j ∈ Finset.univ.erase v, MvPowerSeries.constantCoeff
            (movingSourceVertexSeries Q K.weights (p b j))) *
          MvPowerSeries.coeff (Finsupp.single E.toFirstSourceEdge 1) (movingSourceVertexSeries Q K.weights (p b v))
        from movingSourceMarkedSlotCoefficient_prod Q K.weights E.toFirstSourceEdge x v b]
    _ = ∑ v ∈ active, ∑ b, f v b := by
      rw [Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : v ∈ active
      · simpa only [active, Finset.mem_filter, Finset.mem_univ, true_and] using
          (ite_eq_left h : (if v ∈ active then ∑ b, f v b else 0) = ∑ b, f v b).symm
      · rw [hf v h]
        have hh : ¬ (E.val ∈ (i.2 v).edges ∧ ∀ j ≠ v, (i.2 j).isLeft) := by
          simpa only [active, Finset.mem_filter, Finset.mem_univ, true_and] using h
        exact (ite_eq_right hh).symm
    _ = _ := torusFirstTrees_movingMarkedPlanarTerm_eq_sum_labels Q K q L M E site U i

/-- Summing the finite label fibres identifies the bulk planar marked
series with the original degree-one Taylor row. The hypothesis is the
absolute summability of that same Taylor row. -/
theorem movingPlanarTupleTaylor_singleEdge_tsum_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (E : TorusFirstTreesPlanarSourceEdge)
    {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (hs : Summable (fun t : FirstTreeInputTupleIndex FirstSourceCombinedInput =>
      ‖movingSourceTupleTaylor Q K.weights (Finsupp.single E.toFirstSourceEdge 1) t *
        (monomialBasis d).coord U (movingFirstSourceUnitTerm L M K q site t)‖)) :
    (∑' t : FirstTreeInputTupleIndex FirstSourceCombinedInput,
      movingSourceTupleTaylor Q K.weights (Finsupp.single E.toFirstSourceEdge 1) t *
        (monomialBasis d).coord U (movingFirstSourceUnitTerm L M K q site t)) =
      ∑' i, torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M 1 E site U i := by
  let f (t : FirstTreeInputTupleIndex FirstSourceCombinedInput) :=
    movingSourceTupleTaylor Q K.weights (Finsupp.single E.toFirstSourceEdge 1) t *
      (monomialBasis d).coord U (movingFirstSourceUnitTerm L M K q site t)
  have hσ : Summable (fun p => ‖f (movingPlanarTupleEquiv p)‖) :=
    movingPlanarTupleEquiv.summable_iff.mpr hs
  rw [← movingPlanarTupleEquiv.tsum_eq f, hσ.of_norm.tsum_sigma]
  apply tsum_congr
  intro i
  rw [tsum_fintype]
  exact movingPlanarTupleTaylor_singleEdge_sum_fibre Q K q L M E site U i

end TiltedIsing.Impl.RG
