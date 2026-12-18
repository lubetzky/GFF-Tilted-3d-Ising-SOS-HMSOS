-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingAllocation
import TiltedIsing.Impl.RG.JetKernelOneStepEngineering
import Mathlib.Tactic

/-! # Half-scale engineering for the counted source channels -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The factor from field normalization and half-scale engineering
matches the retained and contracted degree reserves. The incoming side
uses the same dimensionless units in every child, independently of the
source order allocated to it. -/
theorem sourceRGOutgoing_halfScale_factor {r q k : ℕ}
    (f e : Fin (r + 1) → ℕ) (hf : (∑ i, f i) = 2 * q + 2 * k)
    (he : (∑ i, e i) = 2 * k) (hle : ∀ i, e i ≤ f i) (hq : r ≤ q)
    {ρ s Cgram Cint : ℝ} {ζ : ℂ} (hρ : 0 < ρ) (hs : 0 < s)
    (hgram : 0 < Cgram) (hζ : ζ ≠ 0) :
    (ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
        ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ * ((s ^ 2) ^ r)⁻¹) *
      ((Cgram * s) ^ (q - r) * (Cint * s) ^ r) =
    (4 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      (∏ i, (1 / Real.sqrt (2 * ‖ζ‖)) ^ (e i) *
        (Real.sqrt Cgram / ρ) ^ (f i - e i)) *
      ∏ i, (s ^ 2)⁻¹ * ρ ^ (f i) * (Real.sqrt s) ^ (f i) := by
  let A := ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
    ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt Cgram / ρ
  let ratio := Cint / Cgram
  have hEng : A * (Cgram * s) ^ q =
      (4 / ((r + 1).factorial : ℝ) * a ^ (2 * k) * τ ^ (2 * q)) *
        (s ^ 2)⁻¹ * ρ ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k) :=
    jetKernelOneStep_engineering_factor (r + 1) q k ρ s Cgram ζ hρ hs hgram hζ
  have hratio : Cint * s = ratio * (Cgram * s) := by
    dsimp only [ratio]
    field_simp [hgram.ne']
  have hP : (Cgram * s) ^ (q - r) * (Cint * s) ^ r = (Cgram * s) ^ q * ratio ^ r := by
    rw [hratio, mul_pow]
    calc
      _ = (Cgram * s) ^ (q - r + r) * ratio ^ r := by rw [pow_add]; ring
      _ = _ := by rw [Nat.sub_add_cancel hq]
  have hComplement : (∑ i, (f i - e i)) = 2 * q := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => hle i), hf, he, Nat.add_sub_cancel]
  change (A * ((s ^ 2) ^ r)⁻¹) * _ = (4 * ratio ^ r / _) * (∏ i, a ^ (e i) * τ ^ (f i - e i)) * _
  rw [hP]
  calc
    _ = A * (Cgram * s) ^ q * (((s ^ 2) ^ r)⁻¹ * ratio ^ r) := by ring
    _ = _ := by
      rw [hEng]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hf, he, hComplement]
      simp only [← inv_pow, pow_succ (s⁻¹ ^ 2) r]
      ring

/-- Place the full counted spatial allocation sum in the next shell's
engineering units. The ordinary and marked masses now have the same
field-degree weights, so the retained and contracted selection costs
can be summed with the ordinary counted reserves. The spatial and
derivative weights in the rows remain at the incoming shell, where
they dominate the corresponding weights at the half scale. -/
theorem sourceRGOutgoingColorRows_halfScale_sum_le_of_sampledBudgets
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
    {r m q k : ℕ} (degree retained : Fin (r + 1) → ℕ) (typ : Fin m → Fin 3)
    (hTotal : (∑ i, (degree i + 2)) = 2 * q + 2 * k)
    (hRetained : (∑ i, retained i) = 2 * k) (hLe : ∀ i, retained i ≤ degree i + 2)
    (hTree : r ≤ q) (hζ : H.normalization j ≠ 0) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ B m →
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
    let ζ := H.normalization j
    let E := ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ * ((s ^ 2) ^ r)⁻¹
    let W (i : Fin (r + 1)) := (s ^ 2)⁻¹ * ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2)
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    E * (∑ owner, ((∏ i, ((count owner i).factorial : ℝ)) / (m.factorial : ℝ)) *
      ∑ S, ∑ b, ∑ h, ∑' v, row owner S b h v) ≤
      (4 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i)) : ℝ) *
      (∏ i, ((degree i + 2).choose (retained i) : ℝ) * a ^ (retained i) *
        τ ^ (degree i + 2 - retained i)) *
      ∑ c ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, W i * A i (c i) := by
  classical
  intro s w hAnalytic hMarked A I datum count labels row ζ E W a τ
  have h := sourceRGOutgoingColorRows_allocation_sum_le_of_sampledBudgets Q Kf L M sites y D g H V j
    hρ G hpoint hU B degree retained typ hAnalytic hMarked labels
  dsimp only at h
  have hq : (Finset.univ.sum (fun i => degree i + 2) - Finset.univ.sum retained) / 2 = q := by
    rw [hTotal, hRetained, Nat.add_sub_cancel]
    omega
  rw [hq] at h
  have hE : 0 ≤ E := by
    have := G.scale_pos
    dsimp only [E]
    positivity
  refine (mul_le_mul_of_nonneg_left h hE).trans_eq ?_
  let T : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i))
  let U := ∏ i, ((degree i + 2).choose (retained i) : ℝ)
  let P := ∑ c ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, A i (c i)
  have hEng := sourceRGOutgoing_halfScale_factor (Cint := Cint) (fun i => degree i + 2) retained
    hTotal hRetained hLe hTree hρ G.scale_pos G.gram_pos hζ
  change E * ((Cgram * s) ^ (q - r) * (Cint * s) ^ r) =
    (4 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      (∏ i, a ^ (retained i) * τ ^ (degree i + 2 - retained i)) * ∏ i, W i at hEng
  have hP : (∑ c ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, W i * A i (c i)) =
      (∏ i, W i) * P := by
    simp only [P, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [hP]
  simp only [Finset.prod_mul_distrib]
  change E * (T * ((Cgram * s) ^ (q - r) * (Cint * s) ^ r) * U * P) = _
  calc
    _ = (E * ((Cgram * s) ^ (q - r) * (Cint * s) ^ r)) * T * U * P := by ring
    _ = _ := by rw [hEng]; simp only [Finset.prod_mul_distrib]; ring

end TiltedIsing.Impl.RG

end
