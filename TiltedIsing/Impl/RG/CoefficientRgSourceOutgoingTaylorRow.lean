-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMixedTaylor
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningMixedTaylor
import Mathlib.Tactic

/-! # Taylor allocations of a signed outgoing field row -/

public section

namespace TiltedIsing.Impl.RG

/-- In one signed field row the source-free subtraction removes exactly
the empty marked subset. This identity precedes integration over
positions and summation over arities. -/
theorem sourceRGOutgoingRow_sub_eq_markedSum
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (B : ℂ)
    (U δ : SourceRGRawKernel) :
    let row (K : Fin (r + 1) → SourceRGRawKernel) :=
      B * jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a mask K) z
    row (fun _ => sourceRGRawAdd U δ) - row (fun _ => U) =
      ∑ M ∈ Finset.univ.filter Finset.Nonempty,
        row (fun i => if i ∈ M then δ else U) := by
  classical
  intro row
  let A (i : Fin (r + 1)) (K : SourceRGRawKernel) :=
    sourceRGRawMaskedInput a mask (fun _ => K) i
      (fun l => (z ((a.words i).get l)).1) (fun l => (z ((a.words i).get l)).2)
  have hAdd (i) : A i (sourceRGRawAdd U δ) = A i δ + A i U := by
    dsimp only [A, sourceRGRawMaskedInput]
    split_ifs <;> simp [sourceRGRawAdd, add_comm]
  let term (M : Finset (Fin (r + 1))) := ∏ i, A i (if i ∈ M then δ else U)
  have hProd (M : Finset (Fin (r + 1))) :
      term M = (∏ i ∈ M, A i δ) * ∏ i ∈ Mᶜ, A i U := by
    have hI (i) : A i (if i ∈ M then δ else U) = if i ∈ M then A i δ else A i U := by
      split_ifs <;> rfl
    simp only [term, hI, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]
  change B * (∏ i, A i (sourceRGRawAdd U δ)) - B * (∏ i, A i U) =
    ∑ M ∈ Finset.univ.filter Finset.Nonempty, B * term M
  rw [← Finset.mul_sum, ← mul_sub]
  apply congrArg (B * ·)
  simp_rw [hAdd]
  rw [Fintype.prod_add, ← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin (r + 1))))]
  simp only [Finset.prod_empty, Finset.compl_empty, one_mul, add_sub_cancel_right]
  have hSets : (Finset.univ : Finset (Finset (Fin (r + 1)))).erase ∅ =
      Finset.univ.filter Finset.Nonempty := by
    ext M
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    exact Finset.nonempty_iff_ne_empty.symm
  rw [hSets]
  exact Finset.sum_congr rfl (fun M _ => (hProd M).symm)

/-- The exact derivative of one signed outgoing Wick row at a fixed marked
set. The same allocation covers contracted self and branching rows.
The complete word normalization and signed Wick coefficient sit outside the
source allocation sum. Each marked slot retains its own Taylor factorial
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGOutgoingRow_taylorReadout_eq_mixedChildren_of_analytic
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (M : Finset (Fin (r + 1)))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → E)
    (hAnalytic : ∀ n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) :
    let S := Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
      ∀ i, i ∈ M ↔ ∃ l, owner l = i)
    ∃ count : S → Fin (r + 1) → ℕ,
      ∃ labels : ∀ (owner : S) (i : Fin (r + 1)),
        Fin (count owner i) ≃ {l : Fin m // owner.val l = i},
      ∀ z : Fin (q + q + n) → JetLeg × (ℤ × ℤ),
        let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value (fun k => z (Fin.castAdd n k))
        let B := jetKernelOneStepDatumNormalization a * renormalizedVertexBBFChannel a C h.1.val h.2.val
        let row (A : CoefficientRgFiniteSource E) := B * jetKernelOneStepInputProduct a
          (sourceRGRawMaskedInput a mask (fun i =>
            if i ∈ M then sourceRGSourceFieldDifference D g H V
              (coefficientRgFirstStepSourceField w D.shell.p) j A
            else (sourceRGSourceFreeInput D g H V j).value)) z
        coefficientRgSourceTaylorReadout row e =
          ((m.factorial : ℂ)⁻¹) * B *
            ∑ owner : S, ∏ i, ((count owner i).factorial : ℂ) *
              sourceRGMixedRunningChild D g H V w j (mask i)
                (fun l => (z ((a.words i).get l)).1) (fun l => (z ((a.words i).get l)).2)
                (fun l => (e (labels owner i l).val).val) := by
  classical
  intro S
  choose count labels hDerivative using fun (owner : S) i =>
    sourceRGRunningAllocatedDerivative_eq_factorial_mul_of_analytic D g H V w j hAnalytic M
      owner.val (Finset.mem_filter.mp owner.property).2 e i
  refine ⟨count, labels, ?_⟩
  intro z C B row
  let A (i : Fin (r + 1)) (t : CoefficientRgFiniteSource E) :=
    sourceRGRawMaskedInput a mask (fun k =>
        if k ∈ M then sourceRGSourceFieldDifference D g H V
          (coefficientRgFirstStepSourceField w D.shell.p) j t
        else (sourceRGSourceFreeInput D g H V j).value) i
      (fun l => (z ((a.words i).get l)).1) (fun l => (z ((a.words i).get l)).2)
  have hA (i : Fin (r + 1)) : AnalyticAt ℂ (A i) 0 := by
    dsimp only [A, sourceRGRawMaskedInput]
    split_ifs
    · exact hAnalytic _ _ _
    · exact analyticAt_const
    · exact analyticAt_const
  have hZero := sourceRGSourceFieldDifference_zero D g H V
    (coefficientRgFirstStepSourceField w D.shell.p) (coefficientRgFirstStepSourceField_zero w _ E) j
  have hMarked (i : Fin (r + 1)) (hi : i ∈ M) : A i 0 = 0 := by
    simp [A, sourceRGRawMaskedInput, hi, hZero]
  have hOrdinary (i : Fin (r + 1)) (hi : i ∉ M) : ∃ c : ℂ, A i = fun _ => c := by
    refine ⟨A i 0, funext fun t => ?_⟩
    simp [A, sourceRGRawMaskedInput, hi]
  have hRow : row = fun t => B • ∏ i, A i t := rfl
  unfold coefficientRgSourceTaylorReadout
  rw [hRow, iteratedFDeriv_const_smul_apply'
    (Finset.univ.analyticAt_fun_prod (fun i _ => hA i)).contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  rw [iteratedFDeriv_prod_eq_sourceAllocations _ hA]
  rw [sourceAllocation_product_sum_eq_filtered M A hMarked hOrdinary, ← mul_assoc]
  apply congrArg (fun t : ℂ => ((m.factorial : ℂ)⁻¹) * B * t)
  let D₀ (owner : Fin m → Fin (r + 1)) :=
    ∏ i, sourceDirectionalDerivative
      (sourceAllocatedDirections owner (fun l => Pi.single (e l) (1 : ℂ)) i) (A i) 0
  calc
    _ = ∑ owner ∈ S, D₀ owner :=
      Finset.sum_congr (Finset.filter_congr_decidable _ _ _) (fun _ _ => rfl)
    _ = ∑ owner : S, D₀ owner.val := (Finset.sum_coe_sort S D₀).symm
    _ = _ := ?_
  apply Finset.sum_congr rfl
  intro owner _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ M <;>
    simpa only [A, sourceRGRawMaskedInput, hi, ite_true, ite_false] using hDerivative owner i
      (fun l => (z ((a.words i).get l)).1) (fun l => (z ((a.words i).get l)).2) (mask i)

/-- For a sole marked slot the entire ordered source tuple stays on that
slot. The other slots and the signed normalized Wick coefficient are a
scalar multiplier, so this term can keep a merger scale attached to
the child's coefficient. The identity holds at any positive order,
including for two labels at the same physical edge. -/
theorem sourceRGOutgoingRow_singleMarked_taylorReadout_of_analytic
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (B : ℂ) (i : Fin (r + 1))
    {E : Finset CoefficientRgEdge} (U : SourceRGRawKernel)
    (δ : CoefficientRgFiniteSource E → SourceRGRawKernel)
    {m : ℕ} (e : Fin m → E) :
    let word (l : Fin (r + 1)) (K : SourceRGRawKernel) :=
      sourceRGRawMaskedInput a mask (fun _ => K) l
        (fun k => (z ((a.words l).get k)).1) (fun k => (z ((a.words l).get k)).2)
    AnalyticAt ℂ (fun A => word i (δ A)) 0 →
    coefficientRgSourceTaylorReadout (fun A =>
      B * jetKernelOneStepInputProduct a
        (sourceRGRawMaskedInput a mask (fun l => if l = i then δ A else U)) z) e =
      (B * ∏ l ∈ Finset.univ.erase i, word l U) *
        coefficientRgSourceTaylorReadout (fun A => word i (δ A)) e := by
  classical
  intro word hAnalytic
  let W := B * ∏ l ∈ Finset.univ.erase i, word l U
  have he : (fun A => B * jetKernelOneStepInputProduct a
      (sourceRGRawMaskedInput a mask (fun l => if l = i then δ A else U)) z) =
      fun A => W • word i (δ A) := by
    funext A
    change B * (∏ l, word l (if l = i then δ A else U)) = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hp : (∏ l ∈ Finset.univ.erase i, word l (if l = i then δ A else U)) =
        ∏ l ∈ Finset.univ.erase i, word l U := by
      apply Finset.prod_congr rfl
      intro l hl
      rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
    rw [hp, ite_eq_left rfl, smul_eq_mul, show W = B * ∏ l ∈ Finset.univ.erase i, word l U from rfl]
    exact (mul_assoc _ _ _).symm
  rw [he]
  unfold coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_const_smul_apply' hAnalytic.contDiffAt]
  simp only [smul_apply, smul_eq_mul, W]
  ac_rfl

end TiltedIsing.Impl.RG

end
