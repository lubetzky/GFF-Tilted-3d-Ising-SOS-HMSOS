-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningHistories
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # Retained selections and colors of the native running field -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The complete-degree sum at one labelled allocation counts the retained
subsets and compatible Wick histories. The disjoint colour masks carry no
extra multiplicity. The factor from the fixed physical marks is
`(Cpoint * s^3)^(marked.card - 1)` in place of the corresponding integrated
rows (Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem runningSourceAllocation_selection_le_of_fixedRows
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hCpoint : 0 ≤ Cpoint) (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    {r m : ℕ} (degree retained : Fin (r + 1) → ℕ)
    (owner : Fin m → Fin (r + 1)) (rootMark : Fin m) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i}) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    U.FiniteAt κ ρ s →
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
    (∀ n m (e : Fin m → CoefficientRgEdge), 2 ≤ n → 0 < m →
      let full := T.runningSourceFixedRow j κ (n := n) (fun _ => True) e
      Summable full ∧ (∑' z, full z) ≤ (n.factorial : ℝ) * B n m e) →
    let marked := Finset.univ.image owner
    let numPairs := (Finset.univ.sum (fun i => degree i + 2) - Finset.univ.sum retained) / 2
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    let row (S : I) (b : JetKernelOneStepColorFiber degree retained S)
        (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :=
      T.runningSourceAllocationRow j κ (datum S b) owner e count labels h
    let cap (i : Fin (r + 1)) :=
      if count i = 0 then (U.degreeNorm κ s (degree i)).toReal
      else B (degree i + 2) (count i) (fun k => e (labels i k).val)
    (∀ S b h, Summable (row S b h)) ∧
      (∑ S, ∑ b, ∑ h, ∑' z, row S b h z) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun i => degree i + 2 - retained i)) : ℝ) *
        ((Cgram * s) ^ (numPairs - r) *
          ((Cpoint * s ^ 3) ^ (marked.card - 1) * (Cint * s) ^ (r + 1 - marked.card))) *
        (∏ i, ((degree i + 2).choose (retained i) : ℝ)) * ∏ i, cap i := by
  classical
  intro s U hU hAnalytic hB marked numPairs I datum row cap
  let tuple (i : Fin (r + 1)) (k : Fin (count i)) := e (labels i k).val
  let mass (i : Fin (r + 1)) (c : Fin (degree i + 2) → Bool) :=
    if count i = 0 then (U.maskedDegreeNorm κ s (degree i) (jetKernelOneStepWordColorMask c)).toReal
    else (∑' z, T.runningSourceFixedRow j κ
      (jetKernelOneStepWordColorMask c) (tuple i) z) / ((degree i + 2).factorial : ℝ)
  have hmass (i : Fin (r + 1)) (c : Fin (degree i + 2) → Bool) : 0 ≤ mass i c := by
    dsimp only [mass]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact div_nonneg (tsum_nonneg fun z => T.runningSourceFixedRow_nonneg j κ _ _ z)
        (by positivity)
  have hCap (i : Fin (r + 1)) : ∑ c, mass i c ≤ cap i := by
    by_cases hm : count i = 0
    · simp only [mass, cap, hm, ite_true]
      exact le_of_eq (hU.sum_wordColorMask_toReal hρ G.scale_pos (degree i))
    · simp only [mass, cap, hm, ite_false]
      obtain ⟨hSum, hBound⟩ := hB (degree i + 2) (count i) (tuple i) (by omega) (Nat.pos_of_ne_zero hm)
      rw [(T.runningSourceFixedRow_colorSum_of_summable j κ (tuple i) hSum).2]
      exact (div_le_iff₀ (by positivity)).mpr (hBound.trans_eq (mul_comm _ _))
  let treeCount : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
    (fun i => degree i + 2 - retained i))
  let fac := treeCount * ((Cgram * s) ^ (numPairs - r) *
    ((Cpoint * s ^ 3) ^ (marked.card - 1) * (Cint * s) ^ (r + 1 - marked.card)))
  have hfac : 0 ≤ fac := by
    have := G.gram_pos
    have := G.scale_pos
    have := G.line_pos
    dsimp only [fac, treeCount]
    positivity
  have hDatum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :
      (∀ h, Summable (row S b h)) ∧
        (∑ h, ∑' z, row S b h z) ≤ fac * ∏ i, mass i (b.val i) := by
    let d := datum S b
    have hq : d.pairs = numPairs := by
      have hh := d.total_degree
      rw [d.external_eq] at hh
      have hd : d.degree = degree := rfl
      have he : d.retained = retained := rfl
      rw [hd, he] at hh
      change d.pairs = ((∑ i, (degree i + 2)) - (∑ i, retained i)) / 2
      rw [hh, Nat.add_sub_cancel]
      omega
    have h := T.runningSourceAllocation_histories_le_of_fixedRows j σ hσ hMarked hρ hCpoint G hpoint
      d owner rootMark e count labels hU hAnalytic (fun i hm => by
        have hp := hB (degree i + 2) (count i) (tuple i) (by omega) hm
        exact (T.runningSourceFixedRow_colorSum_of_summable j κ (tuple i) hp.1).1 (b.val i))
    refine ⟨h.1, h.2.trans_eq ?_⟩
    change treeCount * ((Cgram * s) ^ (d.pairs - r) *
      ((Cpoint * s ^ 3) ^ (marked.card - 1) * (Cint * s) ^ (r + 1 - marked.card))) * _ =
      fac * _
    rw [hq]
    rfl
  refine ⟨fun S b h => (hDatum S b).1 h, ?_⟩
  have hSelection (S : I) : (∑ b, ∑ h, ∑' z, row S b h z) ≤ fac * ∏ i, cap i := by
    refine (Finset.sum_le_sum fun b _ => (hDatum S b).2).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hfac
    let full (b : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool) := ∏ i, mass i (b i)
    calc
      _ ≤ ∑ b, full b := by
        let emb : JetKernelOneStepColorFiber degree retained S ↪ _ :=
          ⟨Subtype.val, Subtype.val_injective⟩
        change (∑ b : JetKernelOneStepColorFiber degree retained S, full (emb b)) ≤ _
        rw [← Finset.sum_map]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun b _ _ => Finset.prod_nonneg fun i _ => hmass i (b i))
      _ ≤ _ := by
        rw [show (∑ b, full b) = ∏ i, ∑ c, mass i c from (Fintype.prod_sum mass).symm]
        exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun c _ => hmass i c)
          (fun i _ => hCap i)
  apply (Finset.sum_le_sum fun S _ => hSelection S).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I,
    jetKernelOneStepSelections_card, Nat.cast_prod]
  dsimp only [fac, treeCount]
  ring

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

