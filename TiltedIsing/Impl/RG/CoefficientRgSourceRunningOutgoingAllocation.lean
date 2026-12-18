-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingSelection
public import TiltedIsing.Impl.RG.CoefficientRgSourceAllocationProfiles
import Mathlib.Tactic

/-! # Source order profiles in the counted outgoing channels -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- For the sampled outgoing channels, the labelled allocation sum is
bounded by the product convolution of the uncoupled child masses at
the prescribed source order. Ordinary slots use the unmasked mass of
the trimmed input. Marked slots keep their source orders and the
Taylor factorial normalization has no remaining combinatorial factor. -/
theorem sourceRGOutgoingColorRows_allocation_sum_le_of_sampledBudgets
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
    {r m : ℕ} (degree retained : Fin (r + 1) → ℕ) (typ : Fin m → Fin 3) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ B m →
    let numPairs := (Finset.univ.sum (fun i => degree i + 2) - Finset.univ.sum retained) / 2
    let A (i : Fin (r + 1)) (l : ℕ) :=
      if l = 0 then ((sourceRGSourceFreeInput D g H V j).degreeNorm κ s (degree i)).toReal
      else B (degree i + 2) l
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    let count (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
      Fintype.card {k : Fin m // owner k = i}
    ∀ (labels : ∀ (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)),
      Fin (count owner i) ≃ {k : Fin m // owner k = i}),
    let row (owner : Fin m → Fin (r + 1)) (S : I) (b : JetKernelOneStepColorFiber degree retained S)
        (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :=
      sourceRGOutgoingColorRow D g H V w j κ (datum S b)
        ⟨0, lt_of_lt_of_le Nat.zero_lt_two (datum S b).nonconstant⟩ owner typ (count owner) (labels owner) h
    (∑ owner, ((∏ i, ((count owner i).factorial : ℝ)) / (m.factorial : ℝ)) *
      ∑ S, ∑ b, ∑ h, ∑' v, row owner S b h v) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun i => degree i + 2 - retained i)) : ℝ) *
      ((Cgram * s) ^ (numPairs - r) * (Cint * s) ^ r) *
      (∏ i, ((degree i + 2).choose (retained i) : ℝ)) *
      ∑ c ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, A i (c i) := by
  classical
  intro s w hAnalytic hMarked numPairs A I datum count labels row
  let C := (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => degree i + 2 - retained i)) : ℝ) *
    ((Cgram * s) ^ (numPairs - r) * (Cint * s) ^ r) *
    (∏ i, ((degree i + 2).choose (retained i) : ℝ))
  have hC : 0 ≤ C := by
    have := G.scale_pos
    have := G.line_pos
    have := G.gram_pos
    dsimp only [C]
    positivity
  let alloc (owner : Fin m → Fin (r + 1)) :=
    (∏ i, ((count owner i).factorial : ℝ)) / (m.factorial : ℝ)
  let full (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
    (∑' z, sourceRGMixedRunningRootedRow D g H V w j κ
      (0 : Fin (degree i + 2)) (fun _ => True)
      (fun k => typ (labels owner i k).val) z) / ((degree i + 2).factorial : ℝ)
  have hFull (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :
      full owner i ≤ A i (count owner i) := by
    have h := sourceRGMixedRunningChild_mass_le_of_sampledBudgetAtOrder D g H V w j G.kappa_nonneg hρ hU
      B (degree i + 2) (degree i) (count owner i)
      (hMarked _ (sourceRGAllocation_count_le owner i) _) rfl 0 (fun _ => True)
      (fun k => typ (labels owner i k).val)
    have hmask : (sourceRGSourceFreeInput D g H V j).maskedDegreeNorm κ s (degree i)
        (fun _ => True) = (sourceRGSourceFreeInput D g H V j).degreeNorm κ s (degree i) := by
      simp only [JetKernel.maskedDegreeNorm, JetKernel.degreeNorm, ite_true]
    have hf : (0 : ℝ) < (degree i + 2).factorial := by positivity
    apply (div_le_iff₀ hf).mpr
    rw [mul_comm]
    have hBound := h.2
    change (∑' z, sourceRGMixedRunningRootedRow D g H V w j κ
      (0 : Fin (degree i + 2)) (fun _ => True) (fun k => typ (labels owner i k).val) z) ≤
      ((degree i + 2).factorial : ℝ) *
        (if count owner i = 0 then
          ((sourceRGSourceFreeInput D g H V j).maskedDegreeNorm κ s (degree i) (fun _ => True)).toReal
         else B (degree i + 2) (count owner i)) at hBound
    simpa only [full, A, hmask] using hBound
  calc
    _ ≤ ∑ owner, alloc owner * (C * ∏ i, A i (count owner i)) := by
      apply Finset.sum_le_sum
      intro owner _
      have halloc : 0 ≤ alloc owner := by dsimp only [alloc]; positivity
      apply mul_le_mul_of_nonneg_left _ halloc
      have h := sourceRGOutgoingColorRows_selection_sum_le_of_sampledBudgets Q Kf L M sites y D g H V j
        hρ G hpoint hU B degree retained owner typ (count owner) (labels owner) hAnalytic hMarked
      apply h.2.trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.prod_le_prod₀ _ (fun i _ => hFull owner i)
      intro i _
      exact div_nonneg (tsum_nonneg fun z => by
        simp only [sourceRGMixedRunningRootedRow]
        positivity) (by positivity)
    _ = C * ∑ owner, alloc owner * ∏ i, A i (count owner i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro owner _
      ring
    _ = _ := congrArg (C * ·) (sourceAllocation_factorialWeight_sum_eq_profiles m A)

end TiltedIsing.Impl.RG

end
