-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants
import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickCoordinateTaylor
import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickBranching
import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickSelf
import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingMajorant
import Mathlib.Tactic

/-! # The ordinary Wick rows of the sampled fixed-source step -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

private theorem ordinaryCountedMajorants
    {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) {κ ρ s a τ ratio : ℝ}
    (hs : 0 < s) (hρ : 0 < ρ) (hU : U.FiniteAt κ ρ s)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hRatio : 0 ≤ ratio)
    (hSelf : a + τ ≤ 4 / 5) (hBranch : a + 4 * τ ≤ 1)
    (hSmall : ratio * (U.normAt κ ρ s).toReal ≤ 1 / 4) (N : ℕ) :
    let A (d m : ℕ) := (s ^ 2)⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
      (if m = 0 then (U.degreeNorm κ s d).toReal else 0) * ((N : ℝ) * 0) ^ m
    (Summable fun u : ℕ × ℕ => jetKernelOneStepCountedSelf u.1 a τ * A u.1 u.2) ∧
    Summable fun u : Σ r : ℕ, (Fin (r + 2) → ℕ) × ℕ =>
      jetKernelOneStepCountedBranching (fun i => u.2.1 i + 2) a τ ratio *
        ∑ c ∈ (Finset.univ : Finset (Fin (u.1 + 2))).piAntidiag u.2.2,
          ∏ i, A (u.2.1 i) (c i) := by
  intro A
  have hA (d m : ℕ) : 0 ≤ A d m := by
    dsimp only [A]
    split_ifs <;> positivity
  have hA0 (d : ℕ) : A d 0 = U.oneStepInputDegreeMass κ ρ s (d + 2) := by
    rw [JetKernel.oneStepInputDegreeMass_add_two, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hPow : s ^ (((d + 2 : ℕ) : ℝ) / 2 - 2) =
        (s ^ 2)⁻¹ * (Real.sqrt s) ^ (d + 2) := by
      rw [Real.rpow_sub hs, Real.rpow_two, Real.rpow_div_two_eq_sqrt _ hs.le, Real.rpow_natCast]
      ring
    push_cast at hPow
    simp only [A, ite_true, pow_zero, mul_one, hPow]
    ring
  have hAsucc (d m : ℕ) : A d (m + 1) = 0 := by simp [A]
  have hAD (d : ℕ) : Summable (A d) := by
    exact (summable_nat_add_iff 1).mp (by simp only [hAsucc, summable_zero])
  have hAT (d : ℕ) : (∑' m, A d m) = U.oneStepInputDegreeMass κ ρ s (d + 2) := by
    rw [← (hAD d).sum_add_tsum_nat_add 1, Finset.sum_range_one, hA0]
    simp only [hAsucc, tsum_zero, add_zero]
  have hTail : Summable (fun d => U.oneStepInputDegreeMass κ ρ s (d + 2)) :=
    (summable_nat_add_iff 2).mpr hU.oneStepInputDegreeMass_summable
  have hAs : Summable fun u : ℕ × ℕ => A u.1 u.2 :=
    (summable_prod_of_nonneg (fun u : ℕ × ℕ => hA u.1 u.2)).mpr
      ⟨hAD, by simpa only [hAT] using hTail⟩
  have hMass : (∑' d, ∑' m, A d m) ≤ (U.normAt κ ρ s).toReal := by
    simp only [hAT, ← hU.tsum_oneStepInputDegreeMass]
    exact tsum_comp_le_tsum_of_inj hU.oneStepInputDegreeMass_summable
      (U.oneStepInputDegreeMass_nonneg κ ρ s) (show Function.Injective (fun d : ℕ => d + 2) from fun _ _ h => Nat.add_right_cancel h)
  have hSmall' : ratio * (∑' d, ∑' m, A d m) / 2 < 1 :=
    ((div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hMass hRatio).trans hSmall)
      (by norm_num : (0 : ℝ) ≤ 2))).trans_lt (by norm_num)
  exact ⟨sourceRGOutgoing_countedSelf_summable_of_childMajorant A hA hAs ha hτ hSelf,
    sourceRGOutgoing_countedBranching_summable_of_childMajorant A hA hAs ha hτ hRatio hBranch hSmall'⟩

set_option backward.isDefEq.respectTransparency false in
/-- At Taylor order zero, the sampled ordinary norm and reserves give
both absolute sums in the fixed-word budget. The marked rows are used
only at positive Taylor orders. The radius drops out of order zero. -/
theorem sourceRGOrdinaryWickWordBudget_of_sampledBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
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
    {E : Finset CoefficientRgEdge} (R : NNReal) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let U := sourceRGSourceFreeInput D g H V j
    let ζ := H.normalization j
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    let δ := sourceRGSourceFieldDifference D g H V
      (coefficientRgFirstStepSourceField w D.shell.p) (F := E) j
    U.FiniteAt κ ρ s →
    (Cint / Cgram) * (U.normAt κ ρ s).toReal ≤ 1 / 4 →
    ζ ≠ 0 →
    a + τ ≤ 4 / 5 →
    a + 4 * τ ≤ 1 →
    (∀ (E' : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ
      (fun t : CoefficientRgFiniteSource E' => sourceRGSourceFieldDifference D g H V
        (coefficientRgFirstStepSourceField w D.shell.p) j t n α x) 0) →
    SourceRGOrdinaryWickWordBudget (sourceRGPairing D g j)
      (fun t => sourceRGRawAdd U.value (δ t)) ρ s ζ R := by
  classical
  intro s w U ζ a τ δ hU hSmall hζ hSelf hBranch hAnalytic
  let B : ℕ → ℕ → ℝ := fun _ _ => 0
  have hZero : SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ B 0 := by
    intro l hl f hn
    exact (hn (Nat.eq_zero_of_le_zero hl)).elim
  have hMarked (m : ℕ) (h : (0 : ℝ) ^ m ≠ 0) :
      SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ B m := by
    cases m with
    | zero => exact hZero
    | succ m => simp at h
  let input (t : CoefficientRgFiniteSource E) := sourceRGRawAdd U.value (δ t)
  obtain ⟨hS, hB⟩ := ordinaryCountedMajorants U G.scale_pos hρ hU
    (by unfold a; positivity) (by unfold τ; positivity)
    (div_nonneg G.line_pos.le G.gram_pos.le) hSelf hBranch hSmall E.card
  let e₀ : Fin 0 → E := Fin.elim0
  refine ⟨?_, ?_⟩
  · intro r d α x
    have h := sourceRGOutgoingWickTerm_taylorMass_summable_of_sampledBudgets
      Q Kf L M sites y D g H V j hρ G hpoint hU B e₀ d α x hAnalytic hZero
    simpa only [coefficientRgSourceTaylorReadout_zero_order] using h
  · intro n α x
    let labels {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (i : Fin d.external) :=
      if h : d.external = n then α (Fin.cast h i) else (0, JetMultiIndex.zero)
    let sitesAt {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (i : Fin d.external) :=
      if h : d.external = n then x (Fin.cast h i) else 0
    have hs₀ := sourceRGOutgoingWickBasisMass_self_summable_of_sampledBudgets
      Q Kf L M sites y D g H V j hρ G hpoint hU B (by simp [B]) (E := E)
      (R := 0) le_rfl hAnalytic hMarked hζ hS (fun u => labels u.datum) (fun u => sitesAt u.datum)
    have hb₀ := sourceRGOutgoingWickBasisMass_branching_summable_of_sampledBudgets
      Q Kf L M sites y D g H V j hρ G hpoint hU B (by simp [B]) (E := E)
      (R := 0) le_rfl hAnalytic hMarked hζ hB (fun d => labels d) (fun d => sitesAt d)
    let insertZero (u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)) :
        Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ := ⟨u.1, u.2, 0⟩
    have hi : Function.Injective insertZero := by
      intro u v h
      exact congrArg (fun z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ =>
        (⟨z.1, z.2.1⟩ : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2))) h
    have hRadius {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :
        sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) d input (labels d) (sitesAt d)
          ρ s ζ 0 0 =
        sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) d input (labels d) (sitesAt d)
          ρ s ζ R 0 := by simp only [sourceRGOutgoingWickBasisMass, pow_zero]
    constructor
    · change Summable fun u : JetKernelOneStepCanonicalSelfIndex =>
        sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) u.datum input
          (labels u.datum) (sitesAt u.datum) ρ s ζ R 0
      simp_rw [← hRadius]
      exact hs₀.prod_symm.prod_factor 0
    · change Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) =>
        sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) u.2 input
          (labels u.2) (sitesAt u.2) ρ s ζ R 0
      have ht := hb₀.comp_injective hi
      change Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) =>
        sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) u.2 input
          (labels u.2) (sitesAt u.2) ρ s ζ 0 0 at ht
      exact ht.congr (fun u => hRadius u.2)

end TiltedIsing.Impl.RG

end
