-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingMass
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialRunningBudget
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import Mathlib.Tactic

/-! # Exact color masses of the mixed outgoing channel -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The rooted mass of a mixed child is independent of the fermion
pivot. The physical marks move with the field word under reanchoring. -/
theorem sourceRGMixedRunningRootedRow_tsum_pivot_of_analytic
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) (κ : ℝ)
    {f m : ℕ} (pivot other : Fin f) (mask : (Fin f → JetLeg) → Prop) (typ : Fin m → Fin 3) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E : Finset CoefficientRgEdge) α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A f α x) 0) →
    (∑' z, sourceRGMixedRunningRootedRow D g H V w j κ pivot mask typ z) =
      ∑' z, sourceRGMixedRunningRootedRow D g H V w j κ other mask typ z := by
  intro w hAnalytic
  let E := sourceRGReanchorFieldOffsets (J := Fin m) (L := JetLeg) (X := ℤ × ℤ) pivot other
  rw [← E.tsum_eq (sourceRGMixedRunningRootedRow D g H V w j κ other mask typ)]
  apply tsum_congr
  intro z
  let α := fun k => (z.1.val k).1
  let x := fun k => (z.1.val k).2
  let e (k : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (z.2 k), typ k)
  let t := -(x other)
  let X := Set.range (fun k => rgIntegerDisplacement (x k)) ∪
    Set.range (fun k => rgIntegerDisplacement (z.2 k))
  have hFourier (u : ℤ × ℤ) :
      selectedPatchFourierCoord (u + t) =
        selectedPatchFourierCoord u + selectedPatchFourierCoord t := by
    ext <;> simp [selectedPatchFourierCoord, add_comm]
  have ht : selectedPatchFourierCoord (selectedPatchFourierCoord t) = t := by
    ext <;> simp [selectedPatchFourierCoord]
  have hadd (u : ℤ × ℤ) : rgIntegerDisplacement (u + t) =
      rgIntegerDisplacement u + rgIntegerDisplacement t := by
    ext <;> simp [rgIntegerDisplacement, Int.cast_add]
  have hX : (Set.range (fun k => rgIntegerDisplacement ((E z).1.val k).2) ∪
      Set.range (fun k => rgIntegerDisplacement ((E z).2 k))) =
      (fun p => p + rgIntegerDisplacement t) '' X := by
    dsimp only [E, sourceRGReanchorFieldOffsets, Equiv.coe_fn_mk, X, x]
    simp only [sub_eq_add_neg, ← show t = -(z.1.val other).2 from rfl, hadd,
      Set.image_union, ← Set.range_comp]
    rfl
  have htrans := norm_sourceRGMixedRunningChild_translate_of_analytic Q Kf L M sites y D g H V j
    mask α x e (selectedPatchFourierCoord t) (fun E u => hAnalytic E α u)
  simp only [ht] at htrans
  have he (k : Fin m) : (selectedPatchFourierCoord ((E z).2 k), typ k) =
      ((e k).1 + selectedPatchFourierCoord t, (e k).2) := hFourier (z.2 k) ▸ rfl
  simp only [sourceRGMixedRunningRootedRow, hX, (isometry_add_right _).diam_image, norm_mul, he]
  change _ * ‖sourceRGMixedRunningChild D g H V w j mask α x e‖ * _ =
    _ * ‖sourceRGMixedRunningChild D g H V w j mask α (fun k => x k + t)
      (fun k => ((e k).1 + selectedPatchFourierCoord t, (e k).2))‖ * _
  rw [htrans]
  rfl

/-- The complete color patterns partition the mixed rooted mass,
including the case of a source-free child at the trim. The jet
weight and the labelled-offset sum are inside each color fiber. -/
theorem sourceRGMixedRunningRootedRow_color_sum_of_summable
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {f m : ℕ} (pivot : Fin f) (typ : Fin m → Fin 3) :
    let all := sourceRGMixedRunningRootedRow D g H V w j κ pivot (fun _ => True) typ
    let row (color : Fin f → Bool) := sourceRGMixedRunningRootedRow D g H V w j κ pivot
      (fun α => ∀ k, ((α k).1.val % 2 = 0 ↔ color k = true)) typ
    Summable all →
    (∀ b, Summable (row b)) ∧
      (∑ b, (∑' z, row b z) / (f.factorial : ℝ)) = (∑' z, all z) / (f.factorial : ℝ) := by
  classical
  intro all row hAll
  let color (α : Fin f → JetLeg) (k : Fin f) := decide ((α k).1.val % 2 = 0)
  have hrow (b) (z) : row b z =
      if color (fun k => (z.1.val k).1) = b then all z else 0 := by
    have hmask := jetKernelOneStepWordColorMask_iff b (fun k => (z.1.val k).1)
    dsimp only [jetKernelOneStepWordColorMask] at hmask
    dsimp only [row, all, sourceRGMixedRunningRootedRow, sourceRGMixedRunningChild]
    by_cases hb : color (fun k => (z.1.val k).1) = b
    · rw [ite_eq_left (hmask.mpr hb), ite_eq_left hb, ite_eq_left trivial]
    · rw [ite_eq_right (fun hm => hb (hmask.mp hm)), ite_eq_right hb, mul_zero, norm_zero, zero_mul]
  have hnn (z) : 0 ≤ all z := by
    dsimp only [all, sourceRGMixedRunningRootedRow]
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

/-- At fixed retained selection the admissible canonical color fiber
uses at most the product of the complete mixed masses. Excluding an
unbalanced sector or a sector with too few retained legs only drops
nonnegative terms. -/
theorem sourceRGMixedRunningRootedRow_colorFiber_sum_le_of_summable
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {r : ℕ} (degree retained : Fin r → ℕ)
    (S : JetKernelOneStepSelections (fun i => degree i + 2) retained)
    (marks : Fin r → ℕ) (typ : ∀ i, Fin (marks i) → Fin 3) :
    let all (i : Fin r) := sourceRGMixedRunningRootedRow D g H V w j κ
      (0 : Fin (degree i + 2)) (fun _ => True) (typ i)
    let row (i : Fin r) (color : Fin (degree i + 2) → Bool) :=
      sourceRGMixedRunningRootedRow D g H V w j κ
        (0 : Fin (degree i + 2)) (jetKernelOneStepWordColorMask color) (typ i)
    (∀ i, Summable (all i)) →
    (∀ i c, Summable (row i c)) ∧
      (∑ b : JetKernelOneStepColorFiber degree retained S,
        ∏ i, (∑' z, row i (b.val i) z) / ((degree i + 2).factorial : ℝ)) ≤
        ∏ i, (∑' z, all i z) / ((degree i + 2).factorial : ℝ) := by
  classical
  intro all row hAll
  have hpart (i : Fin r) :=
    sourceRGMixedRunningRootedRow_color_sum_of_summable D g H V w j κ
      (0 : Fin (degree i + 2)) (typ i) (hAll i)
  refine ⟨fun i c => (hpart i).1 c, ?_⟩
  let full (b : (i : Fin r) → Fin (degree i + 2) → Bool) :=
    ∏ i, (∑' z, row i (b i) z) / ((degree i + 2).factorial : ℝ)
  calc
    _ ≤ ∑ b, full b := by
      let emb : JetKernelOneStepColorFiber degree retained S ↪ _ :=
        ⟨Subtype.val, Subtype.val_injective⟩
      change (∑ b : JetKernelOneStepColorFiber degree retained S, full (emb b)) ≤ _
      rw [← Finset.sum_map]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro b _ _
      exact Finset.prod_nonneg fun i _ => div_nonneg
        (tsum_nonneg fun z => by simp only [row, sourceRGMixedRunningRootedRow]; positivity)
        (by positivity)
    _ = _ := by
      rw [show (∑ b, full b) =
        ∏ i, ∑ c, (∑' z, row i c z) / ((degree i + 2).factorial : ℝ) from
        (Fintype.prod_sum (fun i (c : Fin (degree i + 2) → Bool) =>
          (∑' z, row i c z) / ((degree i + 2).factorial : ℝ))).symm]
      apply Finset.prod_congr rfl
      intro i _
      exact (hpart i).2

end TiltedIsing.Impl.RG

end
