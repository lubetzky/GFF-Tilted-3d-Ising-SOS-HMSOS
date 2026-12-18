-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkTaylorDegree
import Mathlib.Tactic

/-! # Sampled Taylor degree masses in fixed-mark half-scale units -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The signed fixed-mark Wick mass in the next half-scale units. The
dimensionless ordinary input is the norm. Each nonempty allocation
uses the fixed-tuple norm, with one power of the shell scale retained
for each pinned child after the root (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGOutgoingFixedMarkTaylorDegree_halfScale_sum_le_of_fixedMarkBudget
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
    {E : Finset CoefficientRgEdge} (rootMark : Fin m) (e : Fin m → E)
    {q k : ℕ} (hTotal : (∑ i, (degree i + 2)) = 2 * q + 2 * k)
    (hRetained : (∑ i, retained i) = 2 * k) (hLe : ∀ i, retained i ≤ degree i + 2)
    (hTree : r ≤ q) (hζ : H.normalization j ≠ 0) :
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
    let a := 1 / Real.sqrt (2 * ‖H.normalization j‖)
    let τ := Real.sqrt Cgram / ρ
    let marked (o : Fin m → Fin (r + 1)) := Finset.univ.image o
    let incoming (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
      (if i ∈ marked o then s⁻¹ else (s ^ 2)⁻¹) *
        ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2) * cap o i
    let outgoing := ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 1) *
      ‖(H.normalization j)⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ * ((s ^ 2) ^ r)⁻¹
    (∀ S b h π, Summable (f S b h π)) ∧
      outgoing * (∑ S, ∑ b, ∑ h, (∑ π, ∑' u, f S b h π u) / ((datum S b).external.factorial : ℝ)) ≤
        (2 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i)) : ℝ) *
        (∏ i, ((degree i + 2).choose (retained i) : ℝ) * a ^ (retained i) *
          τ ^ (degree i + 2 - retained i)) *
        ∑ o : Fin m → Fin (r + 1), ((∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)) *
          ((Cpoint / Cint) * s) ^ ((marked o).card - 1) * ∏ i, incoming o i := by
  classical
  intro s w hAnalytic hB δ U I datum ec count labels cap f a τ marked incoming outgoing
  have h := sourceRGOutgoingFixedMarkTaylorDegree_sum_le_of_fixedMarkBudget
    Q Kf L M sites y D g H V j hρ G hpoint hU hCpoint B degree retained rootMark e hAnalytic hB labels
  dsimp only at h
  have hq : ((∑ i, (degree i + 2)) - ∑ i, retained i) / 2 = q := by
    rw [hTotal, hRetained, Nat.add_sub_cancel]
    omega
  have hout : 0 ≤ outgoing := by
    have := G.scale_pos
    unfold outgoing
    positivity
  refine ⟨h.1, (mul_le_mul_of_nonneg_left h.2 hout).trans_eq ?_⟩
  let T : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i))
  let N := ∏ i, ((degree i + 2).choose (retained i) : ℝ)
  let G₀ := (Cgram * s) ^ (q - r)
  let alloc (o : Fin m → Fin (r + 1)) := (∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)
  let line (o : Fin m → Fin (r + 1)) :=
    (Cpoint * s ^ 3) ^ ((marked o).card - 1) * (Cint * s) ^ (r + 1 - (marked o).card)
  let reserve := ∏ i, a ^ (retained i) * τ ^ (degree i + 2 - retained i)
  let C := 2 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)
  rw [hq]
  change outgoing * (T * G₀ * N * ∑ o, alloc o * line o * ∏ i, cap o i) = _
  have hproduct :
      (∏ i, ((degree i + 2).choose (retained i) : ℝ) * a ^ (retained i) *
        τ ^ (degree i + 2 - retained i)) = N * reserve := by
    dsimp only [N, reserve]
    simp only [← mul_assoc, Finset.prod_mul_distrib]
  rw [hproduct]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  have hm : (marked o).Nonempty := ⟨o rootMark, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have he := sourceRGOutgoingFixedMark_halfScale_factor (fun i => degree i + 2) retained
    hTotal hRetained hLe hTree (marked o) hm (Cpoint := Cpoint)
    hρ G.scale_pos G.gram_pos G.line_pos hζ
  let inUnits (i : Fin (r + 1)) := (if i ∈ marked o then s⁻¹ else (s ^ 2)⁻¹) *
    ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2)
  change outgoing * (G₀ * line o) =
    C * ((Cpoint / Cint) * s) ^ ((marked o).card - 1) * reserve * ∏ i, inUnits i at he
  have hIn : (∏ i, incoming o i) = (∏ i, inUnits i) * ∏ i, cap o i :=
    Finset.prod_mul_distrib
  rw [hIn]
  calc
    _ = (outgoing * (G₀ * line o)) * T * N * alloc o * ∏ i, cap o i := by ring
    _ = _ := by
      rw [he]
      ring

end TiltedIsing.Impl.RG

end
