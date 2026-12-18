-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickRetained
public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import all TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickRetained
import Mathlib.Tactic

/-! # Joint sum of branching Wick Taylor coefficients -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

private abbrev RetainedFiber {r : ℕ} (degree : Fin r → ℕ) :=
  Σ e : {e // e ∈ jetKernelOneStepRetainedBox degree},
    Σ S : JetKernelOneStepSelections (fun i => degree i + 2) e.val,
      JetKernelOneStepColorFiber degree e.val S

private noncomputable def outgoingBranchIndexEquiv :
    (Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ) ≃
      (Σ u : (Σ r : ℕ, (Fin (r + 2) → ℕ) × ℕ), RetainedFiber u.2.1) where
  toFun u :=
    let v := jetKernelOneStepCanonicalEquiv (by omega : 0 < u.1 + 2) u.2.1
    ⟨⟨u.1, v.1, u.2.2⟩, v.2⟩
  invFun u := ⟨u.1.1,
    (jetKernelOneStepCanonicalEquiv (by omega : 0 < u.1.1 + 2)).symm ⟨u.1.2.1, u.2⟩,
    u.1.2.2⟩
  left_inv := by
    rintro ⟨r, d, m⟩
    exact congrArg (fun v => (⟨r, (v, m)⟩ : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ))
      ((jetKernelOneStepCanonicalEquiv (by omega : 0 < r + 2)).symm_apply_apply d)
  right_inv := by
    rintro ⟨⟨r, d, m⟩, v⟩
    exact congrArg (fun z : JetKernelOneStepCanonicalIndex (r + 2) =>
      (⟨⟨r, (z.1, m)⟩, z.2⟩ : Σ u : (Σ r : ℕ, (Fin (r + 2) → ℕ) × ℕ), RetainedFiber u.2.1))
      ((jetKernelOneStepCanonicalEquiv (by omega : 0 < r + 2)).apply_symm_apply ⟨d, v⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Absolute convergence of the branching Wick mass
at the proposed radius. The sum ranges over all arities and complete
degrees, and keeps each actual retained selection and color once. -/
theorem sourceRGOutgoingWickBasisMass_branching_summable_of_sampledBudgets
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
    (Summable fun u : Σ r : ℕ, (Fin (r + 2) → ℕ) × ℕ =>
      jetKernelOneStepCountedBranching (fun i => u.2.1 i + 2) a τ (Cint / Cgram) *
        ∑ c ∈ (Finset.univ : Finset (Fin (u.1 + 2))).piAntidiag u.2.2,
          ∏ i, A (u.2.1 i) (c i)) →
    ∀ (α : ∀ {r} (d : JetKernelOneStepColorDatum (r + 2)), Fin d.external → JetLeg)
      (x : ∀ {r} (d : JetKernelOneStepColorDatum (r + 2)), Fin d.external → ℤ × ℤ),
    Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ =>
      sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) u.2.1 input
          (α u.2.1) (x u.2.1) ρ s (H.normalization j) R u.2.2 := by
  classical
  intro s w hAnalytic hMarked hζ input a τ A hSum α x
  have hs : 0 < s := G.scale_pos
  let lhs (u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ) :=
    sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) u.2.1 input
        (α u.2.1) (x u.2.1) ρ s (H.normalization j) R u.2.2
  let row := lhs ∘ outgoingBranchIndexEquiv.symm
  have hNonneg (u) : 0 ≤ lhs u :=
    sourceRGOutgoingWickBasisMass_nonneg _ _ _ _ _ _ _ hρ.le hs.le hR
  change Summable lhs
  apply outgoingBranchIndexEquiv.symm.summable_iff.mp
  change Summable row
  apply (summable_sigma_of_nonneg (fun u => hNonneg (outgoingBranchIndexEquiv.symm u))).mpr
  refine ⟨fun _ => Summable.of_finite, hSum.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hNonneg _) ?_⟩
  rintro ⟨r, degree, m⟩
  let P := ∑ c ∈ (Finset.univ : Finset (Fin (r + 2))).piAntidiag m, ∏ i, A (degree i) (c i)
  let C := 4 * (Cint / Cgram) ^ (r + 1) / (((r + 2).factorial : ℝ))
  let term (e : Fin (r + 2) → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - e i)) : ℝ) *
      (∏ i, ((degree i + 2).choose (e i) : ℝ) * a ^ (e i) * τ ^ (degree i + 2 - e i))
  let datum (e : {e // e ∈ jetKernelOneStepRetainedBox degree})
      (S : JetKernelOneStepSelections (fun i => degree i + 2) e.val)
      (b : JetKernelOneStepColorFiber degree e.val S) :=
    jetKernelOneStepDatumOfFiber (Nat.succ_pos (r + 1)) degree e.val S b
  have hterm (e : {e // e ∈ jetKernelOneStepRetainedBox degree}) :
      ∑ S, ∑ b, lhs ⟨r, datum e S b, m⟩ ≤ C * term e * P := by
    have h := sourceRGOutgoingWickBasisMass_retained_sum_le_of_sampledBudgets Q Kf L M sites y
      D g H V j hρ G hpoint hU B hB (E := E) hR (m := m) degree e hAnalytic (hMarked m) hζ
      (fun S b => α (datum e S b)) (fun S b => x (datum e S b))
    simpa only [lhs, term, C, P, A, ← mul_assoc] using h
  change (∑' v : RetainedFiber degree, row ⟨⟨r, degree, m⟩, v⟩) ≤
    jetKernelOneStepCountedBranching (fun i => degree i + 2) a τ (Cint / Cgram) * P
  have hSplit : (∑' v : RetainedFiber degree, row ⟨⟨r, degree, m⟩, v⟩) =
      ∑ e, ∑ S, ∑ b, lhs ⟨r, datum e S b, m⟩ := by
    rw [tsum_fintype, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.sum_sigma]
    rfl
  rw [hSplit]
  refine (Finset.sum_le_sum fun e _ => hterm e).trans_eq ?_
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  unfold jetKernelOneStepCountedBranching
  change C * (∑ e : {e // e ∈ jetKernelOneStepRetainedBox degree}, term e.val) = _
  congr 1
  exact Finset.sum_coe_sort (jetKernelOneStepRetainedBox degree) term

end TiltedIsing.Impl.RG

end
