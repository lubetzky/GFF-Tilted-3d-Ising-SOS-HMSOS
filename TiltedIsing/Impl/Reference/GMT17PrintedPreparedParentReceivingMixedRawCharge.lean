-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedFastCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeQuadratic
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementTest
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchorTransport
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPreparedResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedAnchorRepin
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildProbe
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeQuadratic
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import Mathlib.Tactic

/-! # Charge balance for the raw mixed branch at arbitrary positive probes -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem wordTest_chargeSum_eq_alternating (D : InfraredShellData)
    {l n : ℕ} (hl : 1 ≤ l) (q : Probe l n) (V : Fin n → PlaneField) :
    let L (i : Fin n) : PlaneField →ₗ[ℂ] ℂ :=
      Finsupp.linearCombination ℂ fun u : Leg =>
        let y := chartChargeCoordinate (q.color i) u.1
        (preparedParentCellPacket D (q.packet i) (q.color i)).value ⟨y.1, y.2⟩
    let T := (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap L
    (∑ γ : Fin n → Fin 4, wordTest (preparedParentChargeProbe q γ) V) =
      MultilinearMap.alternatization
        (T.compLinearMap fun i => printedColorMap (printedChargeRow (q.color i))) V := by
  classical
  intro L T
  rw [← show (fun i => printedFieldTranslate 0 (V i)) = V by
      simp only [printedFieldTranslate_zero_apply],
    preparedParent_wordTest_chargeSum D hl, Matrix.det_apply', MultilinearMap.alternatization_apply]
  simp only [Matrix.of_apply, MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    T, MultilinearMap.mkPiAlgebra_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro π _
  apply congrArg ((π.sign : ℂ) * ·)
  apply Finset.prod_congr rfl
  intro i _
  have he : preparedParentRestoredCellFieldTest D q 0 i =
      (L i).comp (printedColorMap (printedChargeRow (q.color i))) := by
    apply Finsupp.basisSingleOne.ext
    intro u
    change preparedParentRestoredCellFieldTest D q 0 i (planeFieldAt u) =
      L i (printedColorMap (printedChargeRow (q.color i)) (planeFieldAt u))
    have hf := cellCharge_linear_test_eq_at
      (preparedParentCellPacket D (q.packet i) (q.color i)) 0 u
    rw [printedFieldTranslate_zero_apply] at hf
    rw [hf]
    have ht := preparedParentCellPointTest_cellProbe D q i (q.color i) u 0
    simpa only [preparedParentCellProbe, ite_true] using ht.symm
  have he' := DFunLike.congr_fun he (V (π i))
  simpa only [printedFieldTranslate_zero_apply, LinearMap.comp_apply] using he'

private theorem anchorTest_chargeSum_eq_response (D : InfraredShellData)
    {l d : ℕ} (hl : 1 ≤ l) (q : Probe l (2 * (d + 1))) (F : TreeWords) (t : Position) :
    let L (i : Fin (2 * (d + 1))) : PlaneField →ₗ[ℂ] ℂ :=
      Finsupp.linearCombination ℂ fun u : Leg =>
        let y := chartChargeCoordinate (q.color i) u.1
        (preparedParentCellPacket D (q.packet i) (q.color i)).value ⟨y.1, y.2⟩
    let T := (MultilinearMap.mkPiAlgebra ℂ (Fin (2 * (d + 1))) ℂ).compLinearMap L
    let A := MultilinearMap.alternatization
      (T.compLinearMap fun i => printedColorMap (printedChargeRow (q.color i)))
    (∑ γ, F.anchorTest (preparedParentChargeProbe q γ) t) =
      F.response d (A.toMultilinearMap.compLinearMap fun _ => printedFieldTranslate t) := by
  classical
  intro L T A
  induction F with
  | nil => simp [TreeWords.anchorTest, TreeWords.read, TreeWords.sumWords, TreeWords.response]
  | cons M F ih =>
    obtain ⟨m, M⟩ := M
    simp only [anchorTest_cons, TreeWords.response, List.map_cons, List.sum_cons] at *
    rw [Finset.sum_add_distrib, ih]
    congr 1
    by_cases hm : m = d
    · subst m
      simp only [dite_true, ← Finset.mul_sum, MultilinearMap.compLinearMap_apply,
        AlternatingMap.coe_multilinearMap]
      exact congrArg (M.weight * ·)
        (wordTest_chargeSum_eq_alternating D hl q (fun i => printedFieldTranslate t (M.field i)))
    · simp [hm]

private theorem mixedBranch_raw_response_eq_zero {j k d : ℕ}
    (a : ℝ) (s : ShellHistory (j + 1)) (trees : Fin (k + 2) → Unit ⊕ ShellTree j)
    (htrees : ∀ i, match trees i with | .inl _ => True | .inr τ => τ.OnlyInherited j)
    (hzero : (s 0).2 = 0) (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1)
    (p : ShellTree.Positions (j + 1) (.inr ⟨k, trees⟩)) (x : Position)
    (α : Fin (2 * (d + 1)) → Fin 4) (hα : ¬ InfraredBalancedLabels α)
    (T : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    (ShellTree.words a (j + 1) s (.inr ⟨k, trees⟩) x p).response d
      (MultilinearMap.alternatization
        (T.compLinearMap fun i => printedColorMap (printedChargeRow (α i)))) = 0 := by
  let here := s (Fin.last (j + 1))
  let past : ShellHistory j := s ∘ Fin.castSucc
  let P (t : Unit ⊕ ShellTree j) : Type :=
    match t with
    | .inl _ => Unit
    | .inr τ => τ.Positions j
  let W (t : Unit ⊕ ShellTree j) (y : Position) : P t → TreeWords :=
    match t with
    | .inl _ => fun _ => localWord here.1 y
    | .inr τ => fun u => (τ.words a j past y u).flatMap (prepareWord here.2)
  let K (i : Fin (k + 2)) :=
    Fin.cases (motive := fun _ => TreeWords) (W (trees 0) x p.1)
      (fun l => W (trees l.succ) (x + (p.2 l).1) (p.2 l).2) i
  have hW (t : Unit ⊕ ShellTree j) (y : Position)
      (ht : match t with | .inl _ => True | .inr τ => τ.OnlyInherited j) (u : P t) :
      (W t y u).OrderedChargeBalanced ∨ ∃ w' x', W t y u = localWord w' x' := by
    rcases t with _ | τ
    · exact Or.inr ⟨here.1, y, rfl⟩
    · exact Or.inl (printedPreparedTree_orderedChargeBalanced_of_onlyInherited
        a j past τ ht hzero (fun i => hguard i.castSucc) u y here.2)
  have hK (i : Fin (k + 2)) : (K i).OrderedChargeBalanced ∨ ∃ w' x', K i = localWord w' x' := by
    refine Fin.cases ?_ (fun l => ?_) i
    · exact hW (trees 0) x (htrees 0) p.1
    · exact hW (trees l.succ) (x + (p.2 l).1) (htrees l.succ) (p.2 l).2
  have hwords : ShellTree.words a (j + 1) s (.inr ⟨k, trees⟩) x p =
      placedChildren (P := fun i => P (trees i)) (j + 1) here.2 x p (fun i => W (trees i)) := by
    rw [ShellTree.words]
    congr 1
    funext i
    cases trees i <;> rfl
  rw [hwords]
  change (contractChildren (j + 1) here.2 (s := k + 1) K).response d _ = _
  simp only [contractChildren, Nat.succ_ne_zero, ite_false, List.nil_append]
  exact printedContractFastMixedChildren_alternatization_eq_zero _ _ (hguard _) K hK α hα T

/-- The raw quadratic charge cancellation holds even on the preceding
positive-shell ball. Each fixed physical placement cancels in its
signed retained response. -/
theorem printedPreparedMixedBranch_rawQuadratic_eq_zero {j k l : ℕ} (D : InfraredShellData)
    (a : ℝ) (s : ShellHistory (j + 1)) (trees : Fin (k + 2) → Unit ⊕ ShellTree j)
    (htrees : ∀ i, match trees i with | .inl _ => True | .inr τ => τ.OnlyInherited j)
    (hzero : (s 0).2 = 0) (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (q : Probe (l + 1) 2) (hq : ¬ InfraredBalancedLabels q.color) :
    let τ : ShellTree (j + 1) := .inr ⟨k, trees⟩
    (∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
      (printedPreparedTreeQuadraticSymbol a (j + 1) s τ γ)) = 0 := by
  classical
  intro τ
  let F (p : τ.Positions (j + 1)) : TreeWords := τ.words a (j + 1) s 0 p
  let L (i : Fin 2) : PlaneField →ₗ[ℂ] ℂ :=
    Finsupp.linearCombination ℂ fun u : Leg =>
      let y := chartChargeCoordinate (q.color i) u.1
      (preparedParentCellPacket D (q.packet i) (q.color i)).value ⟨y.1, y.2⟩
  let T := (MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap L
  let A := MultilinearMap.alternatization
    (T.compLinearMap fun i => printedColorMap (printedChargeRow (q.color i)))
  have hanchor (p : τ.Positions (j + 1)) (t : Position) :
      (∑ γ : Fin 2 → Fin 4, TreeWords.anchorTest (d := 0) (F p) (preparedParentChargeProbe q γ) t) = 0 := by
    have htr := printedTreeWords_translateFrom_response a (j + 1) s τ p 0 t 0 A.toMultilinearMap
    rw [zero_add, response_map_translatePrintedWord] at htr
    have hbalanced := mixedBranch_raw_response_eq_zero (d := 0) a s trees htrees hzero hguard p t q.color hq T
    rw [anchorTest_chargeSum_eq_response (d := 0) D (by omega : 1 ≤ l + 1) q]
    change _ = _ at htr
    exact htr.symm.trans hbalanced
  let countPositions : Countable (τ.Positions (j + 1)) := τ.countable_positions (j + 1)
  have hm := treePlacement_quadratic_symbolMass a (j + 1) s τ hZ hD
  have hf (γ : Fin 2 → Fin 4) := treeWords_hasSum_torusPairing_of_symbolMass
    (d := 0) F (preparedParentChargeProbe q γ) hm
  have he (γ : Fin 2 → Fin 4) :
      torusPairing (preparedParentChargeProbe q γ)
        (printedPreparedTreeQuadraticSymbol a (j + 1) s τ γ) =
      ∑' p, torusPairing (preparedParentChargeProbe q γ) ((F p).symbol 0 γ) :=
    (hf γ).tsum_eq.symm
  simp only [he]
  have hs (γ : Fin 2 → Fin 4) :
      Summable (fun p => torusPairing (preparedParentChargeProbe q γ) ((F p).symbol 0 γ)) :=
    (hf γ).summable
  rw [← Summable.tsum_finsetSum (fun γ _ => hs γ)]
  refine (tsum_congr fun p => ?_).trans tsum_zero
  have ht (γ : Fin 2 → Fin 4) := (F p).hasSum_anchorTest
    (d := 0) (preparedParentChargeProbe q γ)
  have he' (γ : Fin 2 → Fin 4) :
      torusPairing (preparedParentChargeProbe q γ) ((F p).symbol 0 γ) =
        ∑' t, TreeWords.anchorTest (d := 0) (F p) (preparedParentChargeProbe q γ) t :=
    (ht γ).tsum_eq.symm
  simp only [he']
  rw [← Summable.tsum_finsetSum (fun γ _ => (ht γ).summable)]
  simp only [hanchor, tsum_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
