-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSelection
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningPairMerger
import Mathlib.Tactic

/-! # The retained Wick profiles of a native source pair -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- A retained profile in the actual native running field has summable
signed Taylor rows. Averaging the retained permutations leaves the same
allocation majorant. Distinct color choices carry disjoint child masses,
and the spatial gain counts pinned source children, including when
several marks coincide (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWick_profile_le_of_pairMerger
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    {r : ℕ} {E : Finset CoefficientRgEdge} (e : Fin 2 → E) (rootMark : Fin 2)
    (B : (Fin 2 → Fin (r + 1)) → (n m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (degree retained : Fin (r + 1) → ℕ) :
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
    let q := (Finset.univ.sum (fun i => degree i + 2) - Finset.univ.sum retained) / 2
    let cap (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) :=
      if count o i = 0 then (U.degreeNorm (rate o) s (degree i)).toReal
      else B o (degree i + 2) (count o i) (fun k => (e (labels o i k).val).val)
    (∀ S b h π, Summable (mass S b h π)) ∧
      (∑ S, ∑ b, ∑ h, (∑ π, ∑' u, mass S b h π u) / ((D S b).external.factorial : ℝ)) ≤
      ∑ o, ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) *
        (amp o * ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i)) : ℝ) *
        ((Cgram * s) ^ (q - r) *
          ((Cpoint * s ^ 3) ^ ((Finset.univ.image o).card - 1) *
            (Cint * s) ^ (r + 1 - (Finset.univ.image o).card))) *
        (∏ i, ((degree i + 2).choose (retained i) : ℝ)) * ∏ i, cap o i)) := by
  classical
  intro s U split rate amp G hpoint hU hA hB count labels I D mass q cap
  let A (o : Fin 2 → Fin (r + 1)) := ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) * amp o
  let row (o : Fin 2 → Fin (r + 1)) (S : I) (b : JetKernelOneStepColorFiber degree retained S)
      (h : JetKernelOneStepWickHistories (D S b).family.blackVertex (D S b).family.whiteVertex) :=
    T.runningSourceAllocationRow j (rate o) (D S b) o (Subtype.val ∘ e) (count o) (labels o) h
  have hAllocation (o : Fin 2 → Fin (r + 1)) :=
    T.runningSourceAllocation_selection_le_of_fixedRows j σ hσ hMarked hρ (G o) (hpoint o) hCpoint
      (B o) degree retained o rootMark (Subtype.val ∘ e) (count o) (labels o) (hU o) hA (hB o)
  have hWick (S : I) (b : JetKernelOneStepColorFiber degree retained S)
      (h : JetKernelOneStepWickHistories (D S b).family.blackVertex (D S b).family.whiteVertex)
      (π : Equiv.Perm (Fin (D S b).external)) :
      Summable (mass S b h π) ∧ (∑' u, mass S b h π u) ≤ ∑ o, A o * ∑' z, row o S b h z :=
    (T.runningSourceWickMass_le_of_twoSourceMerger j hκ e (D S b) π h hA labels
      (fun o => (hAllocation o).1 S b h)).imp_right (fun h => h.trans_eq (by
        apply Finset.sum_congr rfl
        intro o _
        unfold A
        ring))
  refine ⟨fun S b h π => (hWick S b h π).1, ?_⟩
  have hAvg (S : I) (b : JetKernelOneStepColorFiber degree retained S)
      (h : JetKernelOneStepWickHistories (D S b).family.blackVertex (D S b).family.whiteVertex) :
      (∑ π, ∑' u, mass S b h π u) / ((D S b).external.factorial : ℝ) ≤
        ∑ o, A o * ∑' z, row o S b h z := by
    apply (div_le_iff₀ (by positivity)).mpr
    refine (Finset.sum_le_sum fun π _ => (hWick S b h π).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  refine (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun h _ => hAvg S b h).trans ?_
  calc
    _ = ∑ o, A o * ∑ S, ∑ b, ∑ h, ∑' z, row o S b h z := by
      simp_rw [Finset.mul_sum]
      conv_lhs =>
        enter [2, S, 2, b]
        rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, S]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro o _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hAllocation o).2 (by
        unfold A amp
        split_ifs <;> positivity)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

