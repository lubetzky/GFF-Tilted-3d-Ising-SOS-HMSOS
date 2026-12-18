-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedSuffix
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentMixedBranchMass
import TiltedIsing.Impl.RG.JetKernelUntrimmedSeries
import Mathlib.Data.Fintype.Sigma

/-! # Grouping marked descendants by their ordinary occurrence -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Forget the distinguished slot and put its underlying child back
into the original ordered tuple. The color datum, including all fast
slot choices, is the datum of the unmarked branch. -/
@[expose] def printedFixedRatioForgetBranch {I J : Type} (forget : J → I) :
    SingleMarkBranchIx I J → PrintedFastIx I
  | ⟨r, d, slot, mark, siblings⟩ =>
    .inr ⟨r, d, Fin.insertNth (α := fun _ => I) slot (forget mark) siblings⟩

/-- Exactly one child of the ordinary branch supplies the previous
mark. Given the slot and that child mark, all siblings are fixed. -/
def printedFixedRatioBranchFibreEquiv {I J : Type} (forget : J → I)
    (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (children : Fin (r + 2) → I) :
    {m // printedFixedRatioForgetBranch forget m = .inr ⟨r, d, children⟩} ≃
      (Σ slot : Fin (r + 2), {m : J // forget m = children slot}) where
  toFun m := by
    rcases m with ⟨⟨r', d', slot, m, siblings⟩, h⟩
    have he : (⟨r', d', Fin.insertNth (α := fun _ => I) slot (forget m) siblings⟩ :
        (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → I)) =
        ⟨r, d, children⟩ := Sum.inr.inj h
    have hr := congrArg Sigma.fst he
    dsimp only at hr
    subst r'
    have hc := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp he).2)).2
    exact ⟨slot, m, by simpa only [Fin.insertNth_apply_same] using congrFun hc slot⟩
  invFun m :=
    ⟨⟨r, d, m.1, m.2.val, m.1.removeNth children⟩, by
      rw [printedFixedRatioForgetBranch, m.2.property, Fin.insertNth_self_removeNth]⟩
  left_inv m := by
    rcases m with ⟨⟨r', d', slot, m, siblings⟩, h⟩
    have he : (⟨r', d', Fin.insertNth (α := fun _ => I) slot (forget m) siblings⟩ :
        (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → I)) =
        ⟨r, d, children⟩ := Sum.inr.inj h
    have hr := congrArg Sigma.fst he
    dsimp only at hr
    subst r'
    obtain ⟨hd, hc⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    subst d'
    subst children
    apply Subtype.ext
    simp [Fin.removeNth_insertNth]
  right_inv m := by
    rcases m with ⟨slot, m, hm⟩
    congr

/-- Forget the full marked path through one receiving step, keeping
the all-slow, unary fast and ordered branching alternatives. -/
@[expose] def printedFixedRatioForgetMarkStep {I J : Type} (forget : J → I) :
    J ⊕ (JetKernelOneStepCanonicalSelfIndex × J) ⊕ SingleMarkBranchIx (Unit ⊕ I) J →
      I ⊕ PrintedFastIx (Unit ⊕ I)
  | .inl i => .inl (forget i)
  | .inr (.inl (d, i)) => .inr (.inl (d, .inr (forget i)))
  | .inr (.inr t) => .inr (printedFixedRatioForgetBranch (Sum.inr ∘ forget) t)

/-- Each receiving fibre contains finitely many marks if the preceding
fibres do. Unary and all-slow vertices propagate the original fibre.
Branching takes the finite disjoint union over the actual child slots.
The fresh unmarked child has empty marked fibre. -/
theorem printedFixedRatioForgetMarkStep_finite {I J : Type} (forget : J → I)
    (h : ∀ i, Finite {m : J // forget m = i})
    (i : I ⊕ PrintedFastIx (Unit ⊕ I)) :
    Finite {m // printedFixedRatioForgetMarkStep forget m = i} := by
  have hslow (i : I) : Finite {m // printedFixedRatioForgetMarkStep forget m = .inl i} := by
    let f : {m // printedFixedRatioForgetMarkStep forget m = .inl i} →
        {m : J // forget m = i} := by
      rintro ⟨m | (m | m), hm⟩
      · exact ⟨m, Sum.inl.inj hm⟩
      · exact (Sum.inr_ne_inl hm).elim
      · exact (Sum.inr_ne_inl hm).elim
    let put (m : {m : J // forget m = i}) :
        {m // printedFixedRatioForgetMarkStep forget m = .inl i} :=
      ⟨.inl m.val, congrArg Sum.inl m.property⟩
    have hinj : Function.LeftInverse put f := by
      rintro ⟨m | (⟨d, m⟩ | m), hm⟩
      · rfl
      · exact (Sum.inr_ne_inl hm).elim
      · exact (Sum.inr_ne_inl hm).elim
    let : Finite {m : J // forget m = i} := h i
    exact Finite.of_injective f hinj.injective
  cases i with
  | inl i => exact hslow i
  | inr i =>
    rcases i with ⟨d, u | i⟩ | ⟨r, d, ch⟩
    · apply Finite.of_injective (fun _ => (PUnit.unit : PUnit))
      rintro ⟨m | (⟨e, m⟩ | m), hm⟩
      · exact (Sum.inl_ne_inr hm).elim
      · exact (Sum.inr_ne_inl (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hm)))).elim
      · rcases m with ⟨_, _, _, _, _⟩
        exact (Sum.inr_ne_inl (Sum.inr.inj hm)).elim
    · let f : {m // printedFixedRatioForgetMarkStep forget m = .inr (.inl (d, .inr i))} →
          {m : J // forget m = i} := by
        rintro ⟨m | (⟨e, m⟩ | m), hm⟩
        · exact (Sum.inl_ne_inr hm).elim
        · exact ⟨m, Sum.inr.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hm)))⟩
        · rcases m with ⟨_, _, _, _, _⟩
          exact (Sum.inr_ne_inl (Sum.inr.inj hm)).elim
      let put (m : {m : J // forget m = i}) :
          {m // printedFixedRatioForgetMarkStep forget m = .inr (.inl (d, .inr i))} :=
        ⟨.inr (.inl (d, m.val)), by rw [printedFixedRatioForgetMarkStep, m.property]⟩
      have hinj : Function.LeftInverse put f := by
        rintro ⟨m | (⟨e, m⟩ | m), hm⟩
        · exact (Sum.inl_ne_inr hm).elim
        · have he : e = d := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hm))
          subst e
          rfl
        · rcases m with ⟨_, _, _, _, _⟩
          exact (Sum.inr_ne_inl (Sum.inr.inj hm)).elim
      let : Finite {m : J // forget m = i} := h i
      exact Finite.of_injective f hinj.injective
    · let f : {m // printedFixedRatioForgetMarkStep forget m = .inr (.inr ⟨r, d, ch⟩)} →
          {m // printedFixedRatioForgetBranch (Sum.inr ∘ forget) m = .inr ⟨r, d, ch⟩} := by
        rintro ⟨m | (m | m), hm⟩
        · exact (Sum.inl_ne_inr hm).elim
        · exact (Sum.inl_ne_inr (Sum.inr.inj hm)).elim
        · exact ⟨m, Sum.inr.inj hm⟩
      let put (m : {m // printedFixedRatioForgetBranch (Sum.inr ∘ forget) m = .inr ⟨r, d, ch⟩}) :
          {m // printedFixedRatioForgetMarkStep forget m = .inr (.inr ⟨r, d, ch⟩)} :=
        ⟨.inr (.inr m.val), congrArg Sum.inr m.property⟩
      have hinj : Function.LeftInverse put f := by
        rintro ⟨m | (⟨d', m⟩ | m), hm⟩
        · exact (Sum.inl_ne_inr hm).elim
        · exact (Sum.inl_ne_inr (Sum.inr.inj hm)).elim
        · rfl
      let (slot : Fin (r + 2)) : Finite {m : J // (Sum.inr ∘ forget) m = ch slot} := by
        generalize he : ch slot = u
        cases u with
        | inl u =>
          apply Finite.of_injective (fun _ => (PUnit.unit : PUnit))
          intro m
          exact (Sum.inr_ne_inl m.property).elim
        | inr i =>
          let : Finite {m : J // forget m = i} := h i
          exact Finite.of_injective (fun m => (⟨m.val, Sum.inr.inj m.property⟩ : {m // forget m = i}))
            (fun _ _ he => Subtype.ext (congrArg (fun z : {m // forget m = i} => z.val) he))
      let : Finite {m // printedFixedRatioForgetBranch (Sum.inr ∘ forget) m = .inr ⟨r, d, ch⟩} :=
        Finite.of_equiv _ (printedFixedRatioBranchFibreEquiv (Sum.inr ∘ forget) r d ch).symm
      exact Finite.of_injective f hinj.injective

/-- At a fixed ordinary branching address, expand each changed child
as the sum over its finite mark fibre. An additive receiving operation
can act on each normalized contraction after this expansion. The
original color datum and vertex factorial occur in every term. -/
theorem printedFixedRatioBranch_difference_of_fibres
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hκ : 0 ≤ Q.κ) (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) {I J E : Type} [AddCommGroup E]
    (children : Fin (r + 2) → I) (forget : J → I)
    [∀ i, Fintype {m : J // forget m = children i}]
    (canonical printed : I → JetKernelFiniteInputSpace p Q)
    (mark : J → JetKernelFiniteInputSpace p Q)
    (hmark : ∀ i, (∑ m : {m : J // forget m = children i}, mark m.val) =
      printed (children i) - canonical (children i))
    (prepare : JetKernel p → E)
    (A : JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q) →+ E)
    (hA : ∀ v, A v = prepare v.val) :
    let L (K : Fin (r + 2) → JetKernel p) :=
      ((JetKernel.oneStepColorContraction g (r + 2) d K).smul
        ((Nat.factorial (r + 2) : ℂ)⁻¹)).normalize ζ
    prepare (L (fun i => (printed (children i)).val)) -
        prepare (L (fun i => (canonical (children i)).val)) =
      ∑ i, ∑ m : {m : J // forget m = children i},
        prepare (preparedParentMixedBranchTerm g (fun b => (canonical b).val) (fun b => (printed b).val)
          (fun b => (mark b).val) ζ ⟨r, d, i, m.val, i.removeNth children⟩) := by
  classical
  intro L
  let F := (S.vertexUntrimmedContinuous Q hκ ε ζ hε hζ hreserve
    (r := r + 1) (by omega) d).toMultilinearMap
  let C := canonical ∘ children
  let P := printed ∘ children
  have hval (v : Fin (r + 2) → JetKernelFiniteInputSpace p Q) :
      A (F v) = prepare (L (fun j => (v j).val)) := hA _
  change prepare (L (fun j => (P j).val)) - prepare (L (fun j => (C j).val)) = _
  rw [← hval P, ← hval C, ← map_sub, preparedParent_mixedChildren_telescope F C P, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold preparedParentMarkedChildren
  have hi : (∑ m : {m : J // forget m = children i}, mark m.val) = P i - C i := hmark i
  rw [← hi, MultilinearMap.map_update_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [hval]
  let K (j : Fin (r + 2)) :=
    if j.val < i.val then printed (children j) else canonical (children j)
  change prepare (L (fun j => ((Function.update K i (mark m.val)) j).val)) = _
  have hslots :
      (fun j => ((Function.update K i (mark m.val)) j).val) =
        i.insertNth (α := fun _ => JetKernel p) (mark m.val).val
          (fun j => if (i.succAbove j).val < i.val then (printed (i.removeNth children j)).val
            else (canonical (i.removeNth children j)).val) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp only [Function.update_self, Fin.insertNth_apply_same]
    · simp only [Function.update_of_ne (Fin.succAbove_ne _ _),
        Fin.insertNth_apply_succAbove, Fin.removeNth, K]
      split <;> rfl
  rw [hslots]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
