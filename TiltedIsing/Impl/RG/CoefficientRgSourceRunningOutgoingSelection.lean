-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingCount
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import Mathlib.Tactic

/-! # Sum of all retained selections at fixed incoming and outgoing degrees -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- Sum the spatial rows over all colors, histories and actual retained
subsets at fixed input degrees and labelled source allocation. The
complement counts are paid by the Wick tree bound. The only selection
multiplicity is the binomial count of the retained subsets, for both
the contracted one-child operator and the branching operator. -/
theorem sourceRGOutgoingColorRows_selection_sum_le_of_sampledBudgets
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
    (B : ℕ → ℕ → ℝ)
    {r m : ℕ} (degree retained : Fin (r + 1) → ℕ)
    (owner : Fin m → Fin (r + 1)) (typ : Fin m → Fin 3)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i}) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ B m →
    let numPairs := (Finset.univ.sum (fun i => degree i + 2) - Finset.univ.sum retained) / 2
    let mass (i : Fin (r + 1)) := (∑' z, sourceRGMixedRunningRootedRow D g H V w j κ
      (0 : Fin (degree i + 2)) (fun _ => True)
      (fun k => typ (labels i k).val) z) / ((degree i + 2).factorial : ℝ)
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    let row (S : I) (b : JetKernelOneStepColorFiber degree retained S)
        (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :=
      sourceRGOutgoingColorRow D g H V w j κ (datum S b)
        ⟨0, lt_of_lt_of_le Nat.zero_lt_two (datum S b).nonconstant⟩ owner typ count labels h
    (∀ S b h, Summable (row S b h)) ∧
      (∑ S, ∑ b, ∑ h, ∑' v, row S b h v) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun i => degree i + 2 - retained i)) : ℝ) *
        ((Cgram * s) ^ (numPairs - r) * (Cint * s) ^ r) *
        (∏ i, ((degree i + 2).choose (retained i) : ℝ)) * ∏ i, mass i := by
  classical
  intro s w hAnalytic hMarked numPairs mass I datum row
  let treeCount : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
    (fun i => degree i + 2 - retained i))
  let fac : ℝ := treeCount * ((Cgram * s) ^ (numPairs - r) * (Cint * s) ^ r)
  let srcType (i : Fin (r + 1)) (k : Fin (count i)) := typ (labels i k).val
  have hfac : 0 ≤ fac := by
    have := G.gram_pos
    have := G.scale_pos
    have := G.line_pos
    dsimp only [fac, treeCount]
    positivity
  have hAll (i : Fin (r + 1)) : Summable (sourceRGMixedRunningRootedRow D g H V w j κ
      (0 : Fin (degree i + 2)) (fun _ => True) (srcType i)) :=
    (sourceRGMixedRunningChild_mass_le_of_sampledBudgetAtOrder D g H V w j G.kappa_nonneg hρ hU B
      (degree i + 2) (degree i) (count i) (hMarked _ (by
        simpa only [← Fintype.card_congr (labels i), Fintype.card_fin] using sourceRGAllocation_count_le owner i) _) rfl 0 (fun _ => True) (srcType i)).1
  have hDatum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :
      (∀ h, Summable (row S b h)) ∧
        (∑ h, ∑' v, row S b h v) ≤ fac *
          ∏ i, (∑' z, sourceRGMixedRunningRootedRow D g H V w j κ
            (0 : Fin (degree i + 2)) (jetKernelOneStepWordColorMask (b.val i))
            (srcType i) z) / ((degree i + 2).factorial : ℝ) := by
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
    have h := sourceRGOutgoingColorRow_histories_le_of_sampledBudgets Q Kf L M sites y D g H V j
      hρ G hpoint hU B d ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
      owner typ count labels hAnalytic hMarked
    refine ⟨h.1, h.2.trans_eq ?_⟩
    change treeCount *
      ((Cgram * s) ^ (d.pairs - r) * (Cint * s) ^ r * _) = fac * _
    rw [hq]
    dsimp only [fac, d, datum, jetKernelOneStepDatumOfFiber, srcType]
    simp only [mul_assoc]
    rfl
  refine ⟨fun S b h => (hDatum S b).1 h, ?_⟩
  have hSelection (S : I) : (∑ b, ∑ h, ∑' v, row S b h v) ≤ fac * ∏ i, mass i := by
    refine (Finset.sum_le_sum fun b _ => (hDatum S b).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sourceRGMixedRunningRootedRow_colorFiber_sum_le_of_summable D g H V w j κ
        degree retained S count srcType hAll).2 hfac
  apply (Finset.sum_le_sum fun S _ => hSelection S).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I,
    jetKernelOneStepSelections_card, Nat.cast_prod]
  dsimp only [fac, treeCount]
  ring

end TiltedIsing.Impl.RG

end
