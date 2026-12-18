-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickCounting
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingEngineering
import Mathlib.Tactic

/-! # Half-scale estimates on signed outgoing Wick coefficients -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

set_option backward.isDefEq.respectTransparency false in
/-- The actual Wick Taylor coefficients at a fixed allocation of retained
degrees fit the half-scale estimate. The retained derivative factor
stays on the left and the complete field factorial is already
cancelled in the input masses (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGOutgoingWickTerms_halfScale_sum_le_of_sampledBudgets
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
    (A : ℕ → ℕ → ℝ) {m r : ℕ} {E : Finset CoefficientRgEdge} (e : Fin m → E)
    (degree retained : Fin (r + 1) → ℕ) {q k : ℕ}
    (hTotal : (∑ i, (degree i + 2)) = 2 * q + 2 * k)
    (hRetained : (∑ i, retained i) = 2 * k)
    (hLe : ∀ i, retained i ≤ degree i + 2)
    (hTree : r ≤ q) (hζ : H.normalization j ≠ 0) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E' : Finset CoefficientRgEdge) n a u, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E' =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n a u) 0) →
    SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ A m →
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := (sourceRGSourceFreeInput D g H V j).value
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    ∀ (α : ∀ S b, Fin (datum S b).external → JetLeg)
      (x : ∀ S b, Fin (datum S b).external → ℤ × ℤ),
    let ζ := H.normalization j
    let W (i : Fin (r + 1)) := (s ^ 2)⁻¹ * ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2)
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    let B (i : Fin (r + 1)) (l : ℕ) :=
      if l = 0 then ((sourceRGSourceFreeInput D g H V j).degreeNorm κ s (degree i)).toReal
      else A (degree i + 2) l
    (ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ * ((s ^ 2) ^ r)⁻¹) *
      (∑ S, ∑ b, ∑ h : JetKernelOneStepWickHistories
          (datum S b).family.blackVertex (datum S b).family.whiteVertex,
        ((s ^ 2) ^ r * s ^ jetWordOrder (α S b) / ((datum S b).external.factorial : ℝ)) *
          ∑ π : Equiv.Perm (Fin (datum S b).external), ∑' z,
            ‖coefficientRgSourceTaylorReadout (fun t =>
              sourceRGOutgoingWickTerm (sourceRGPairing D g j) (datum S b)
                (fun _ => sourceRGRawAdd U (δ t)) (α S b) (x S b) (π, z, h)) e‖) ≤
      (4 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i)) : ℝ) *
      (∏ i, ((degree i + 2).choose (retained i) : ℝ) * a ^ (retained i) *
        τ ^ (degree i + 2 - retained i)) *
      ∑ c ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, W i * B i (c i) := by
  classical
  intro s w hAnalytic hMarked δ U I datum α x ζ W a τ B
  have hWick := sourceRGOutgoingWickTerms_selection_sum_le_of_sampledBudgets
    Q Kf L M sites y D g H V j hρ G hpoint hU A e degree retained hAnalytic hMarked α x
  have hEngineering := sourceRGOutgoingColorRows_halfScale_sum_le_of_sampledBudgets
    Q Kf L M sites y D g H V j hρ G hpoint hU A degree retained (fun l => (e l).val.2)
    hTotal hRetained hLe hTree hζ hAnalytic hMarked
    (fun owner i => (Fintype.equivFin {l : Fin m // owner l = i}).symm)
  have hs : 0 < s := G.scale_pos
  exact (mul_le_mul_of_nonneg_left hWick (by positivity)).trans hEngineering

end TiltedIsing.Impl.RG

end
