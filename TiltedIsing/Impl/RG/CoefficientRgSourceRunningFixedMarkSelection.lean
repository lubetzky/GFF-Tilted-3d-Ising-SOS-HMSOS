-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCount
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # Complete field degrees of the fixed-tuple outgoing channel -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- The complete color patterns partition the mixed rooted mass,
with the jet weight and the fixed physical source tuple inside each
color fibre. -/
theorem sourceRGMixedRunningFixedMarkRow_color_sum_of_summable
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {f m : ℕ} (e : Fin m → CoefficientRgEdge) :
    let all := sourceRGMixedRunningFixedMarkRow D g H V w j κ (f := f) (fun _ => True) e
    let row (color : Fin f → Bool) := sourceRGMixedRunningFixedMarkRow D g H V w j κ
      (jetKernelOneStepWordColorMask color) e
    Summable all →
    (∀ b, Summable (row b)) ∧
      (∑ b, (∑' z, row b z) / (f.factorial : ℝ)) = (∑' z, all z) / (f.factorial : ℝ) := by
  classical
  intro all row hAll
  let color (α : Fin f → JetLeg) (k : Fin f) := decide ((α k).1.val % 2 = 0)
  have hrow (b) (z) : row b z =
      if color (fun k => (z k).1) = b then all z else 0 := by
    have hmask := jetKernelOneStepWordColorMask_iff b (fun k => (z k).1)
    dsimp only [row, all, sourceRGMixedRunningFixedMarkRow, sourceRGMixedRunningChild]
    by_cases hb : color (fun k => (z k).1) = b
    · rw [ite_eq_left (hmask.mpr hb), ite_eq_left hb, ite_eq_left trivial]
    · rw [ite_eq_right (fun hm => hb (hmask.mp hm)), ite_eq_right hb, mul_zero, norm_zero, zero_mul]
  have hnn (z) : 0 ≤ all z := by
    dsimp only [all, sourceRGMixedRunningFixedMarkRow]
    positivity
  have hs (b) : Summable (row b) := hAll.of_nonneg_of_le
    (fun z => by rw [hrow]; split_ifs; exacts [hnn z, le_rfl])
    (fun z => by rw [hrow]; split_ifs; exacts [le_rfl, hnn z])
  refine ⟨hs, ?_⟩
  rw [← Finset.sum_div, ← Summable.tsum_finsetSum (fun b _ => hs b)]
  congr 1
  apply tsum_congr
  intro z
  simp [hrow]

/-- The complete-degree sum at one labelled allocation counts the retained
subsets and compatible Wick histories. The disjoint colour masks carry no
extra multiplicity. The factor from the fixed physical marks is
`(Cpoint * s^3)^(marked.card - 1)` in place of the corresponding integrated
rows (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGOutgoingFixedMarkColorRows_selection_sum_le_of_fixedMarkBudget
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (hCpoint : 0 ≤ Cpoint) (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    {r m : ℕ} (degree retained : Fin (r + 1) → ℕ)
    (owner : Fin m → Fin (r + 1)) (rootMark : Fin m) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i}) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningFixedMarkBudget D g H V w j κ B →
    let marked := Finset.univ.image owner
    let numPairs := (Finset.univ.sum (fun i => degree i + 2) - Finset.univ.sum retained) / 2
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    let row (S : I) (b : JetKernelOneStepColorFiber degree retained S)
        (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :=
      sourceRGOutgoingFixedMarkColorRow D g H V w j κ (datum S b) owner e count labels h
    let cap (i : Fin (r + 1)) :=
      if count i = 0 then ((sourceRGSourceFreeInput D g H V j).degreeNorm κ s (degree i)).toReal
      else B (degree i + 2) (count i) (fun k => e (labels i k).val)
    (∀ S b h, Summable (row S b h)) ∧
      (∑ S, ∑ b, ∑ h, ∑' z, row S b h z) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun i => degree i + 2 - retained i)) : ℝ) *
        ((Cgram * s) ^ (numPairs - r) *
          ((Cpoint * s ^ 3) ^ (marked.card - 1) * (Cint * s) ^ (r + 1 - marked.card))) *
        (∏ i, ((degree i + 2).choose (retained i) : ℝ)) * ∏ i, cap i := by
  classical
  intro s w hAnalytic hB marked numPairs I datum row cap
  let U := sourceRGSourceFreeInput D g H V j
  let tuple (i : Fin (r + 1)) (k : Fin (count i)) := e (labels i k).val
  let mass (i : Fin (r + 1)) (c : Fin (degree i + 2) → Bool) :=
    if count i = 0 then (U.maskedDegreeNorm κ s (degree i) (jetKernelOneStepWordColorMask c)).toReal
    else (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ
      (jetKernelOneStepWordColorMask c) (tuple i) z) / ((degree i + 2).factorial : ℝ)
  have hmass (i : Fin (r + 1)) (c : Fin (degree i + 2) → Bool) : 0 ≤ mass i c := by
    dsimp only [mass]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact div_nonneg (tsum_nonneg fun z => by
        unfold sourceRGMixedRunningFixedMarkRow
        positivity) (by positivity)
  have hCap (i : Fin (r + 1)) : ∑ c, mass i c ≤ cap i := by
    by_cases hm : count i = 0
    · simp only [mass, cap, hm, ite_true]
      exact le_of_eq (hU.sum_wordColorMask_toReal hρ G.scale_pos (degree i))
    · simp only [mass, cap, hm, ite_false]
      obtain ⟨hSum, hBound⟩ := hB (degree i + 2) (count i) (tuple i) (by omega) hm
      rw [(sourceRGMixedRunningFixedMarkRow_color_sum_of_summable D g H V w j κ (tuple i) hSum).2]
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
    have h := sourceRGOutgoingFixedMarkColorRow_histories_le_of_fixedMarkBudget Q Kf L M sites y
      D g H V j hρ hCpoint G hpoint hU B d owner rootMark e count labels hAnalytic hB
    refine ⟨h.1, h.2.trans_eq ?_⟩
    change treeCount * ((Cgram * s) ^ (d.pairs - r) *
      (((Cpoint * s ^ 3) ^ (marked.card - 1) * (Cint * s) ^ (r + 1 - marked.card))) * _) =
      fac * _
    rw [hq]
    dsimp only [fac, d, datum, jetKernelOneStepDatumOfFiber, mass, tuple, U]
    simp only [mul_assoc]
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

end TiltedIsing.Impl.RG

end
