-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularPhysicalRow
public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionTreeBound
public import TiltedIsing.Impl.Transfer.LastModeMovingInitialLog
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm

/-! # Regular moving ultraviolet tuples at the common size threshold -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical FirstSourceGaussianBanach

/-- The regular tuples compared by the signed moving chart estimate are
exactly the complement of the exceptional torus tuples at the common
threshold (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def lastMode_movingRegularTupleEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (T : RGTorusShape) :
    (Σ m : ℕ, {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}) ≃
    {p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) //
      ¬ torusFirstStepImageTorusLarge T (min A.cstar (18 * A.shapeConstant)⁻¹) p} := by
  let a := min A.cstar (18 * A.shapeConstant)⁻¹
  let N : ℝ := T.scale
  have hN : 0 ≤ N := by positivity
  let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
  let R := {p : I // ¬ torusFirstStepImageTorusLarge T a p}
  let E := Σ m : ℕ, {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
    ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * N}
  have hinput (p : I) (j : Fin (p.1 + 1)) :
      p.2 j = Sum.inl (torusFirstTreesInputPattern (p.2 j)) := by
    cases p.2 j with
    | inl P => rfl
    | inr e => exact (Finset.notMem_empty e.val e.property).elim
  have hsmall (p : R) (j : Fin (p.val.1 + 1)) :
      (rgTorusPatternSize (torusFirstTreesInputPattern (p.val.2 j)) : ℝ) < a * N := by
    by_contra! h
    exact p.property ⟨j, _, hinput p.val j, h⟩
  let f (P : E) : R :=
    ⟨⟨P.1, fun j => Sum.inl (P.2.val j).val⟩, by
      rintro ⟨j, p, he, hp⟩
      change Sum.inl (P.2.val j).val = Sum.inl p at he
      have h : (rgTorusPatternSize (P.2.val j).val : ℝ) < a * N := by
        dsimp only [a]
        rw [min_mul_of_nonneg _ _ hN]
        exact lt_min (P.2.val j).property (P.2.property j)
      exact (not_lt_of_ge hp) ((Sum.inl.inj he) ▸ h)⟩
  let g (p : R) : E :=
    ⟨p.val.1, ⟨fun j => ⟨torusFirstTreesInputPattern (p.val.2 j),
      (hsmall p j).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hN)⟩,
      fun j => (hsmall p j).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hN)⟩⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro P
    apply congrArg (Sigma.mk P.1)
    apply Subtype.ext
    funext j
    exact Subtype.ext rfl
  · intro p
    apply Subtype.ext
    exact congrArg (Sigma.mk p.val.1) (funext fun j => (hinput p.val j).symm)

/-- Reindex the regular part of a source-free torus tuple series in the
same order as the signed comparison. Each summand retains its tuple
ordering factorial (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingRegularTuple_tsum
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (T : RGTorusShape)
    {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (f : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) → V)
    (hf : Summable f) :
    (∑' p, if torusFirstStepImageTorusLarge T (min A.cstar (18 * A.shapeConstant)⁻¹) p
      then 0 else f p) =
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)},
        f ⟨m, fun j => Sum.inl (P.val j).val⟩ := by
  let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
  let large := torusFirstStepImageTorusLarge T (min A.cstar (18 * A.shapeConstant)⁻¹)
  let g (p : I) := if large p then 0 else f p
  have hsupport : g.support ⊆ {p | ¬ large p} := by
    intro p hp
    change ¬ large p
    intro h
    exact hp (ite_eq_left h)
  let e := lastMode_movingRegularTupleEquiv A T
  have hs : Summable (fun P => f (e P).val) :=
    (hf.comp_injective Subtype.val_injective).comp_injective e.injective
  calc
    _ = ∑' p : {p : I // ¬ large p}, g p.val := (tsum_subtype_eq_of_support_subset hsupport).symm
    _ = ∑' p : {p : I // ¬ large p}, f p.val := tsum_congr fun p => ite_eq_right p.property
    _ = ∑' P, f (e P).val := (e.tsum_eq _).symm
    _ = _ := hs.tsum_sigma

set_option backward.isDefEq.respectTransparency false in
/-- The actual connected moving logarithm splits at the common pattern
threshold. The regular series is indexed by the canonical planar-lift
carrier, and the exceptional series uses the original torus inputs
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletCoordinate_eq_regular_add_exceptional_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) :
    let log := S.ultravioletSiteLog β ξ hT cut r out
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
    let X P := witnessOrdinaryCoef A β ξ hT cut.cutoff.weights y P • witnessPatternInput cut y r out P
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let term (p : I) (U : Finset (Fin (2 * d))) :=
      (monomialBasis d).coord U
        (gaussianCovarianceJointCumulant G (fun i => X (torusFirstTreesInputPattern (p.2 i)))) /
          ((p.1 + 1).factorial : ℂ)
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y r out →
    ∀ U, (monomialBasis d).coord U (∑' k, log k) =
      (∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)},
        term ⟨m, fun j => Sum.inl (P.val j).val⟩ U) +
      ∑' p, if torusFirstStepImageTorusLarge T (min A.cstar (18 * A.shapeConstant)⁻¹) p
        then term p U else 0 := by
  intro log I X G term hlog htuples U
  let e : RGTorusPattern T ≃ TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) :=
    { toFun := Sum.inl
      invFun := torusFirstTreesInputPattern
      left_inv := fun _ => rfl
      right_inv := by
        intro p
        cases p with
        | inl P => rfl
        | inr edge => exact (Finset.notMem_empty edge.val edge.property).elim }
  let E : FirstTreeInputTupleIndex (RGTorusPattern T) ≃ I :=
    Equiv.sigmaCongrRight (fun _ => Equiv.piCongrRight (fun _ => e))
  let f (p : I) := term p U
  have hf : Summable (fun p => ‖f p‖) := E.summable_iff.mp (htuples U)
  have hX : (∑ P : RGTorusPattern T, X P) = witnessSpatialInteraction A β ξ hT cut y r out :=
    (witnessSpatialInteraction_eq_sum A β ξ hT cut y r out).symm
  have horder (k : ℕ) : (monomialBasis d).coord U (log (k + 1)) =
      ∑ p : Fin (k + 1) → TorusFirstTreesInput T ∅, f ⟨k, p⟩ := by
    have he := (firstSourceGaussianTupleCumulant_log_coefficient (m := k + 1) G X).symm
    rw [hX] at he
    change log (k + 1) = _ at he
    rw [he, map_sum]
    let ek : (Fin (k + 1) → RGTorusPattern T) ≃ (Fin (k + 1) → TorusFirstTreesInput T ∅) :=
      Equiv.piCongrRight (fun _ => e)
    rw [← ek.sum_comp (fun p => f ⟨k, p⟩)]
    exact Finset.sum_congr rfl fun p _ => by
      simp only [f, term, map_smul, smul_eq_mul, div_eq_mul_inv]
      exact mul_comm _ _
  let coord : Algebra d →L[ℂ] ℂ := (monomialBasis d).coord U |>.toContinuousLinearMap
  have hs := (firstSourceExternal_norm_summable_of_coordinates log hlog).of_norm
  have hsc : HasSum (fun k => (monomialBasis d).coord U (log k))
      ((monomialBasis d).coord U (∑' k, log k)) := hs.hasSum.map coord coord.continuous
  have htotal : (monomialBasis d).coord U (∑' k, log k) = ∑' p, f p := by
    have hz : log 0 = 0 := by simp [log, LastModeMovingCoordinates.ultravioletSiteLog,
      firstSourceOrdinaryLogCoefficient]
    have hprefix := hsc.summable.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, hz, map_zero, zero_add, hsc.tsum_eq] at hprefix
    rw [← hprefix, hf.of_norm.tsum_sigma]
    simpa only [tsum_fintype] using tsum_congr horder
  let large := torusFirstStepImageTorusLarge T (min A.cstar (18 * A.shapeConstant)⁻¹)
  let regular p := if large p then 0 else f p
  let exceptional p := if large p then f p else 0
  have hreg : Summable regular := by
    apply Summable.of_norm
    apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    by_cases h : large p <;> simp [regular, h]
  have hexc : Summable exceptional := by
    apply Summable.of_norm
    apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    by_cases h : large p <;> simp [exceptional, h]
  rw [htotal, ← lastMode_movingRegularTuple_tsum A T f hf.of_norm]
  change (∑' p, f p) = (∑' p, regular p) + ∑' p, exceptional p
  rw [← hreg.tsum_add hexc]
  exact tsum_congr fun p => by by_cases h : large p <;> simp [regular, exceptional, h]

end TiltedIsing.Impl.Transfer
