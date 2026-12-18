-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningPairProfile
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkEngineering
import Mathlib.Tactic

/-! # The normalized native pair profile at the next half scale -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- In the outgoing inverse-length units, the native profile retains
one factor of the shell scale for each pinned child after the first.
The remaining factors are the ordinary incoming degree weights and the
retained and contracted field reserves (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWick_pairProfile_halfScale_le_of_fixedRows
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    {r : ℕ} {E : Finset CoefficientRgEdge} (e : Fin 2 → E) (rootMark : Fin 2)
    (B : (Fin 2 → Fin (r + 1)) → (n m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (degree retained : Fin (r + 1) → ℕ) {q k : ℕ}
    (hTotal : (∑ i, (degree i + 2)) = 2 * q + 2 * k)
    (hRetained : (∑ i, retained i) = 2 * k) (hLe : ∀ i, retained i ≤ degree i + 2)
    (hTree : r ≤ q) (hζ : T.prescription.normalization j ≠ 0) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let split (o : Fin 2 → Fin (r + 1)) := 2 ≤ (Finset.univ.image o).card
    let rate (o : Fin 2 → Fin (r + 1)) := if split o then 2 * κ else κ
    let amp (o : Fin 2 → Fin (r + 1)) :=
      if split o then Real.exp (-(κ / Real.sqrt 2 * Real.sqrt
        (s * coefficientRgEdgeTupleDiameter (Subtype.val ∘ e)))) else 1
    (∀ o, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) (rate o) s Cint Cgram) →
    (∀ o (l b : JetLeg × (ℤ × ℤ)),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight (rate o) s (l.2 - b.2) ≤
        Cpoint * s ^ (1 + (l.1.2.order + b.1.2.order))) →
    (∀ o, U.FiniteAt (rate o) ρ s) →
    (∀ E n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) →
    (∀ o n m (t : Fin m → CoefficientRgEdge), 2 ≤ n → 0 < m →
      let full := T.runningSourceFixedRow j (rate o) (n := n) (fun _ => True) t
      Summable full ∧ (∑' z, full z) ≤ (n.factorial : ℝ) * B o n m t) →
    let count (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin 2 // o k = i}
    ∀ labels : ∀ o i, Fin (count o i) ≃ {k : Fin 2 // o k = i},
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let D (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    let mass (S : I) (b : JetKernelOneStepColorFiber degree retained S)
        (h : JetKernelOneStepWickHistories (D S b).family.blackVertex (D S b).family.whiteVertex)
        (π : Equiv.Perm (Fin (D S b).external))
        (u : (Fin ((D S b).pairs + (D S b).pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin (D S b).external → JetLeg × (ℤ × ℤ))) :=
      let a := fun k => (u.2 k).1
      let x := fun k => (u.2 k).2
      (s ^ 2) ^ r * (s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
        ‖coefficientRgSourceTaylorReadout (fun A =>
          sourceRGOutgoingWickTerm (sourceRGPairing T.native T.shells j) (D S b)
            (fun _ => T.runningSourceInput j E A) a x (π, u.1, h)) e‖)
    let cap (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) :=
      if count o i = 0 then (U.degreeNorm (rate o) s (degree i)).toReal
      else B o (degree i + 2) (count o i) (fun k => (e (labels o i k).val).val)
    let ζ := T.prescription.normalization j
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    let marked (o : Fin 2 → Fin (r + 1)) := Finset.univ.image o
    let incoming (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) :=
      (if i ∈ marked o then s⁻¹ else (s ^ 2)⁻¹) *
        ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2) * cap o i
    let outgoing := ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 1) *
      ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ * ((s ^ 2) ^ r)⁻¹
    (∀ S b h π, Summable (mass S b h π)) ∧
      outgoing * (∑ S, ∑ b, ∑ h, (∑ π, ∑' u, mass S b h π u) / ((D S b).external.factorial : ℝ)) ≤
      (2 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i)) : ℝ) *
        (∏ i, ((degree i + 2).choose (retained i) : ℝ) * a ^ (retained i) *
          τ ^ (degree i + 2 - retained i)) *
        ∑ o, ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) * amp o *
          ((Cpoint / Cint) * s) ^ ((marked o).card - 1) * ∏ i, incoming o i := by
  classical
  intro s U split rate amp G hpoint hU hA hB count labels I D mass cap ζ a τ marked incoming outgoing
  have h := T.runningSourceWick_profile_le_of_pairMerger j σ hσ hMarked hκ hρ hCpoint
    e rootMark B degree retained G hpoint hU hA hB labels
  let o₀ : Fin 2 → Fin (r + 1) := fun _ => 0
  have hs := (G o₀).scale_pos
  have hq : ((∑ i, (degree i + 2)) - ∑ i, retained i) / 2 = q := by
    rw [hTotal, hRetained, Nat.add_sub_cancel]
    omega
  have hout : 0 ≤ outgoing := by
    have := hs
    unfold outgoing
    positivity
  refine ⟨h.1, (mul_le_mul_of_nonneg_left h.2 hout).trans_eq ?_⟩
  let nTree : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i))
  let N := ∏ i, ((degree i + 2).choose (retained i) : ℝ)
  let G₀ := (Cgram * s) ^ (q - r)
  let alloc (o : Fin 2 → Fin (r + 1)) := ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) * amp o
  let line (o : Fin 2 → Fin (r + 1)) :=
    (Cpoint * s ^ 3) ^ ((marked o).card - 1) * (Cint * s) ^ (r + 1 - (marked o).card)
  let reserve := ∏ i, a ^ (retained i) * τ ^ (degree i + 2 - retained i)
  let C := 2 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)
  simp only [hq]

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
    hρ hs (G o₀).gram_pos (G o₀).line_pos hζ
  let inUnits (i : Fin (r + 1)) := (if i ∈ marked o then s⁻¹ else (s ^ 2)⁻¹) *
    ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2)
  change outgoing * (G₀ * line o) =
    C * ((Cpoint / Cint) * s) ^ ((marked o).card - 1) * reserve * ∏ i, inUnits i at he
  have hIn : (∏ i, incoming o i) = (∏ i, inUnits i) * ∏ i, cap o i :=
    Finset.prod_mul_distrib
  rw [hIn]
  calc
    _ = (outgoing * (G₀ * line o)) * nTree * N * alloc o * ∏ i, cap o i := by unfold alloc; ring
    _ = _ := by rw [he]; unfold alloc; ring

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

