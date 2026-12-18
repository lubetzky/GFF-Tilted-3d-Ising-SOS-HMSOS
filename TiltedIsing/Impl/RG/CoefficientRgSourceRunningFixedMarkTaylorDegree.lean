-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkTaylor
import Mathlib.Tactic

/-! # The signed fixed-tuple Taylor estimate at complete and retained degrees -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- The signed Taylor mass at fixed complete and retained degrees is
bounded by the labelled allocation sum. Each allocation retains the
diameter weight and the scale savings for its own marked children.
The complete-word factorials cancel before the Wick counts and the
retained permutation average (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGOutgoingFixedMarkTaylorDegree_sum_le_of_fixedMarkBudget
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
    {E : Finset CoefficientRgEdge} (rootMark : Fin m) (e : Fin m → E) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (F : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource F =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) →
    SourceRGRunningFixedMarkBudget D g H V w j κ B →
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := sourceRGSourceFreeInput D g H V j
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    let ec := Subtype.val ∘ e
    let count (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin m // o k = i}
    ∀ (labels : ∀ (o : Fin m → Fin (r + 1)) i, Fin (count o i) ≃ {k : Fin m // o k = i}),
    let cap (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
      if count o i = 0 then (U.degreeNorm κ s (degree i)).toReal
      else B (degree i + 2) (count o i) (fun l => ec (labels o i l).val)
    let f (S : I) (b : JetKernelOneStepColorFiber degree retained S)
        (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex)
        (π : Equiv.Perm (Fin (datum S b).external))
        (u : (Fin ((datum S b).pairs + (datum S b).pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin (datum S b).external → JetLeg × (ℤ × ℤ))) :=
      let α := fun k => (u.2 k).1
      let x := fun k => (u.2 k).2
      (s ^ 2) ^ r * s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x ec *
        ‖coefficientRgSourceTaylorReadout (fun t =>
          sourceRGOutgoingWickTerm (sourceRGPairing D g j) (datum S b)
            (fun _ => sourceRGRawAdd U.value (δ t)) α x (π, u.1, h)) e‖
    let degrees := (Finset.univ.sum (fun i => degree i + 2) - Finset.univ.sum retained) / 2
    (∀ S b h π, Summable (f S b h π)) ∧
      (∑ S, ∑ b, ∑ h, (∑ π, ∑' u, f S b h π u) / ((datum S b).external.factorial : ℝ)) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i)) : ℝ) *
        (Cgram * s) ^ (degrees - r) * (∏ i, ((degree i + 2).choose (retained i) : ℝ)) *
        ∑ o : Fin m → Fin (r + 1), ((∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)) *
          ((Cpoint * s ^ 3) ^ ((Finset.univ.image o).card - 1) *
            (Cint * s) ^ (r + 1 - (Finset.univ.image o).card)) * ∏ i, cap o i := by
  classical
  intro s w hAnalytic hB δ U I datum ec count labels cap f degrees
  let row (o : Fin m → Fin (r + 1)) (S : I) (b : JetKernelOneStepColorFiber degree retained S)
      (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :=
    sourceRGOutgoingFixedMarkColorRow D g H V w j κ (datum S b) o ec (count o) (labels o) h
  let alloc (o : Fin m → Fin (r + 1)) := (∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)
  let line (o : Fin m → Fin (r + 1)) :=
    (Cpoint * s ^ 3) ^ ((Finset.univ.image o).card - 1) *
      (Cint * s) ^ (r + 1 - (Finset.univ.image o).card)
  let T : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i))
  let N := ∏ i, ((degree i + 2).choose (retained i) : ℝ)
  let G₀ := (Cgram * s) ^ (degrees - r)
  have hCount (o : Fin m → Fin (r + 1)) :
      (∀ S b h, Summable (row o S b h)) ∧
        (∑ S, ∑ b, ∑ h, ∑' z, row o S b h z) ≤ T * (G₀ * line o) * N * ∏ i, cap o i :=
    sourceRGOutgoingFixedMarkColorRows_selection_sum_le_of_fixedMarkBudget Q Kf L M sites y
      D g H V j hρ G hpoint hU hCpoint B degree retained o rootMark ec (count o) (labels o)
      hAnalytic hB
  have hWick (S : I) (b : JetKernelOneStepColorFiber degree retained S)
      (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :
      (∀ π, Summable (f S b h π)) ∧
        (∑ π, ∑' u, f S b h π u) / ((datum S b).external.factorial : ℝ) ≤
          ∑ o, alloc o * ∑' z, row o S b h z :=
    sourceRGOutgoingFixedMarkWickTerms_sum_le_of_fixedRows D g H V w j κ e (datum S b) h
      hAnalytic labels (fun o => (hCount o).1 S b h)
  refine ⟨fun S b h => (hWick S b h).1, ?_⟩
  calc
    _ ≤ ∑ S, ∑ b, ∑ h, ∑ o, alloc o * ∑' z, row o S b h z :=
      Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun h _ =>
        (hWick S b h).2
    _ = ∑ o, alloc o * ∑ S, ∑ b, ∑ h, ∑' z, row o S b h z := by
      simp only [Finset.mul_sum]
      calc
        _ = ∑ S, ∑ b, ∑ o, ∑ h, alloc o * ∑' z, row o S b h z :=
          Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ S, ∑ o, ∑ b, ∑ h, alloc o * ∑' z, row o S b h z :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ ∑ o, alloc o * (T * (G₀ * line o) * N * ∏ i, cap o i) :=
      Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hCount o).2 (by
        unfold alloc
        positivity)
    _ = _ := by
      change _ = T * G₀ * N * ∑ o, alloc o * line o * ∏ i, cap o i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by ring

end TiltedIsing.Impl.RG

end
