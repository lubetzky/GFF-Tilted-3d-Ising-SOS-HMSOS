-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickRetained
public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import all TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickRetained
import TiltedIsing.Impl.RG.JetKernelOneStepAbstractSelf
import Mathlib.Tactic

/-! # Joint sum of contracted single-input Wick Taylor coefficients -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

private abbrev SelfFiber (f : ℕ) :=
  Σ c : {c // c ∈ Finset.range (f + 1)},
    Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val),
      JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S

private def outgoingSelfIndexEquiv :
    (JetKernelOneStepCanonicalSelfIndex × ℕ) ≃ (Σ u : ℕ × ℕ, SelfFiber u.1) where
  toFun u := ⟨(u.1.1, u.2), u.1.2⟩
  invFun u := (⟨u.1.1, u.2⟩, u.1.2)
  left_inv := by rintro ⟨⟨f, v⟩, m⟩; rfl
  right_inv := by rintro ⟨⟨f, m⟩, v⟩; rfl

private theorem piAntidiag_fin_one (m : ℕ) :
    (Finset.univ : Finset (Fin 1)).piAntidiag m = {fun _ => m} := by
  classical
  ext p
  simp only [Finset.mem_piAntidiag, Fin.sum_univ_one, Finset.mem_univ, implies_true,
    forall_const, and_true, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  · intro h
    exact congrFun h 0

set_option backward.isDefEq.respectTransparency false in
/-- The signed self rows are summable jointly in input degree and source
order, with the two-contracted-field reserve from the self norm. -/
theorem sourceRGOutgoingWickBasisMass_self_summable_of_sampledBudgets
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
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : ℕ → ℕ → ℝ) (hB : ∀ d m, 0 ≤ B d m)
    {E : Finset CoefficientRgEdge} {R : ℝ} (hR : 0 ≤ R) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E' : Finset CoefficientRgEdge) n a u, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E' =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n a u) 0) →
    (∀ m, R ^ m ≠ 0 → SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ B m) →
    H.normalization j ≠ 0 →
    let input (t : CoefficientRgFiniteSource E) := sourceRGRawAdd
      (sourceRGSourceFreeInput D g H V j).value
      (sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p) j t)
    let a := 1 / Real.sqrt (2 * ‖H.normalization j‖)
    let τ := Real.sqrt Cgram / ρ
    let A (d m : ℕ) := (s ^ 2)⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
      (if m = 0 then ((sourceRGSourceFreeInput D g H V j).degreeNorm κ s d).toReal
        else B (d + 2) m) * ((E.card : ℝ) * R) ^ m
    (Summable fun u : ℕ × ℕ => jetKernelOneStepCountedSelf u.1 a τ * A u.1 u.2) →
    ∀ (α : ∀ u : JetKernelOneStepCanonicalSelfIndex, Fin u.datum.external → JetLeg)
      (x : ∀ u : JetKernelOneStepCanonicalSelfIndex, Fin u.datum.external → ℤ × ℤ),
    Summable fun u : JetKernelOneStepCanonicalSelfIndex × ℕ =>
      sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) u.1.datum input
        (α u.1) (x u.1) ρ s (H.normalization j) R u.2 := by
  classical
  intro s w hAnalytic hMarked hζ input a τ A hSum α x
  have hs : 0 < s := G.scale_pos
  have hgram := G.gram_pos
  have hA (d l : ℕ) : 0 ≤ A d l := by
    dsimp only [A]
    apply mul_nonneg _ (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hR) _)
    apply mul_nonneg (by positivity)
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact hB _ _
  let lhs (u : JetKernelOneStepCanonicalSelfIndex × ℕ) :=
    sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) u.1.datum input
      (α u.1) (x u.1) ρ s (H.normalization j) R u.2
  let row := lhs ∘ outgoingSelfIndexEquiv.symm
  have hNonneg (u) : 0 ≤ lhs u :=
    sourceRGOutgoingWickBasisMass_nonneg _ _ _ _ _ _ _ hρ.le hs.le hR
  change Summable lhs
  apply outgoingSelfIndexEquiv.symm.summable_iff.mp
  change Summable row
  apply (summable_sigma_of_nonneg (fun u => hNonneg (outgoingSelfIndexEquiv.symm u))).mpr
  refine ⟨fun _ => Summable.of_finite, hSum.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hNonneg _) ?_⟩
  rintro ⟨f, m⟩
  let cbox := Finset.range (f + 1)
  have hp (c : cbox) :
      ∑ S, ∑ b, lhs (⟨f, c, S, b⟩, m) ≤
        4 * ((f + 2).choose (c.val + 2) : ℝ) * a ^ (f - c.val) * τ ^ (c.val + 2) * A f m := by
    let d : Fin 1 → ℕ := fun _ => f
    let e : {e // e ∈ jetKernelOneStepRetainedBox d} := ⟨fun _ => f - c.val, by
      apply Fintype.mem_piFinset.mpr
      intro i
      exact Finset.mem_range.mpr (show f - c.val < f + 2 + 1 by omega)⟩
    have hc : c.val ≤ f := by
      have := Finset.mem_range.mp c.property
      omega
    have he : f + 2 - (f - c.val) = c.val + 2 := by omega
    have hchoose : (f + 2).choose (f - c.val) = (f + 2).choose (c.val + 2) := by
      rw [← he]
      exact (Nat.choose_symm (by omega)).symm
    have h := sourceRGOutgoingWickBasisMass_retained_sum_le_of_sampledBudgets Q Kf L M sites y
      D g H V j hρ G hpoint hU B hB (E := E) hR (r := 0) (m := m) d e hAnalytic (hMarked m) hζ
      (fun S b => α ⟨f, c, S, b⟩) (fun S b => x ⟨f, c, S, b⟩)
    let T := (Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => c.val + 2)) : ℝ)
    have hT : T ≤ 1 := by
      dsimp only [T]
      exact_mod_cast jetKernelOneStep_single_assignment_count (fun _ : Fin 1 => c.val + 2)
    have hh : (∑ S, ∑ b, lhs (⟨f, c, S, b⟩, m)) ≤
        4 * T * (((f + 2).choose (c.val + 2) : ℝ) * a ^ (f - c.val) * τ ^ (c.val + 2)) *
          A f m := by
      change (∑ S, ∑ b, lhs (⟨f, c, S, b⟩, m)) ≤
        (4 * (Cint / Cgram) ^ (0 : ℕ) / ((1 : ℕ).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => f + 2 - (f - c.val))) : ℝ) *
        (∏ _ : Fin 1, ((f + 2).choose (f - c.val) : ℝ) * a ^ (f - c.val) * τ ^ (f + 2 - (f - c.val))) *
          ∑ u ∈ (Finset.univ : Finset (Fin 1)).piAntidiag m, ∏ i : Fin 1, A f (u i) at h
      simpa only [T, he, hchoose, piAntidiag_fin_one, Finset.sum_singleton,
        Fin.prod_univ_one, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, div_one] using h
    refine hh.trans ?_
    have h' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 4))
        (by dsimp only [a, τ]; positivity : 0 ≤
          ((f + 2).choose (c.val + 2) : ℝ) * a ^ (f - c.val) * τ ^ (c.val + 2))) (hA f m)
    convert h' using 1 <;> ring
  change (∑' v : SelfFiber f, row ⟨(f, m), v⟩) ≤ jetKernelOneStepCountedSelf f a τ * A f m
  have hSplit : (∑' v : SelfFiber f, row ⟨(f, m), v⟩) =
      ∑ c : cbox, ∑ S, ∑ b, lhs (⟨f, c, S, b⟩, m) := by
    rw [tsum_fintype, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    rw [Fintype.sum_sigma]
    rfl
  rw [hSplit]
  refine (Finset.sum_le_sum fun c _ => hp c).trans_eq ?_
  refine (Finset.sum_coe_sort cbox (fun c => 4 * ((f + 2).choose (c + 2) : ℝ) *
    a ^ (f - c) * τ ^ (c + 2) * A f m)).trans ?_
  simp only [jetKernelOneStepCountedSelf, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  ring

end TiltedIsing.Impl.RG

end
