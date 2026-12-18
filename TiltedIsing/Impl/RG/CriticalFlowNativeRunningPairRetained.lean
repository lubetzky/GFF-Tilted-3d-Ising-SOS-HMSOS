-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningPairHalfScale
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningRetained
import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Tactic

/-! # The retained field count for a native source pair -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The normalized native Wick mass at a retained profile is bounded
by the counted tree majorant. A nonempty history identifies the Wick pair
count and the outgoing even degree. An empty fiber contributes zero
(§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWickDatumMass_retained_le_of_pairMerger
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hCpoint : 0 ≤ Cpoint) {r : ℕ} (degree : Fin (r + 1) → ℕ)
    (retained : {e // e ∈ jetKernelOneStepRetainedBox degree})
    {E : Finset CoefficientRgEdge} (rootMark : Fin 2) (e : Fin 2 → E)
    (B : (Fin 2 → Fin (r + 1)) → (n m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ) :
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
    T.prescription.normalization j ≠ 0 →
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained.val
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained.val S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained.val S b
    let ec := Subtype.val ∘ e
    let count (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin 2 // o k = i}
    ∀ (labels : ∀ (o : Fin 2 → Fin (r + 1)) i, Fin (count o i) ≃ {k : Fin 2 // o k = i}),
    let a := 1 / Real.sqrt (2 * ‖T.prescription.normalization j‖)
    let τ := Real.sqrt Cgram / ρ
    let marked (o : Fin 2 → Fin (r + 1)) := Finset.univ.image o
    let incoming (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) :=
      (if i ∈ marked o then s⁻¹ else (s ^ 2)⁻¹) *
        ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2) *
        (if count o i = 0 then (U.degreeNorm (rate o) s (degree i)).toReal
         else B o (degree i + 2) (count o i) (fun l => ec (labels o i l).val))
    (∑ S, ∑ b, T.runningSourceWickDatumMass j κ ρ (datum S b) e) ≤
      (2 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained.val i)) : ℝ) *
      (∏ i, ((degree i + 2).choose (retained.val i) : ℝ) * a ^ (retained.val i) *
        τ ^ (degree i + 2 - retained.val i)) *
      ∑ o : Fin 2 → Fin (r + 1), ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) * amp o *
        ((Cpoint / Cint) * s) ^ ((marked o).card - 1) * ∏ i, incoming o i := by
  classical
  intro s U split rate amp G hpoint hU hAnalytic hB hζ I datum ec count labels a τ marked incoming
  let o₀ : Fin 2 → Fin (r + 1) := fun _ => 0
  have hs := (G o₀).scale_pos
  have hci := (G o₀).line_pos
  have hcg := (G o₀).gram_pos
  by_cases h : ∃ (S : I) (b : JetKernelOneStepColorFiber degree retained.val S),
      Nonempty (JetKernelOneStepWickHistories (datum S b).family.blackVertex
        (datum S b).family.whiteVertex)
  · obtain ⟨S₀, b₀, ⟨t₀⟩⟩ := h
    let d₀ := datum S₀ b₀
    let q := d₀.pairs
    let k := d₀.external / 2
    have hEvenEq : 2 * k = d₀.external := by
      rcases d₀.external_even with ⟨l, hl⟩
      dsimp only [k]
      omega
    have hExternal (S b) : (datum S b).external = 2 * k := by
      rw [(datum S b).external_eq, hEvenEq, d₀.external_eq]
      rfl
    have hRetained : (∑ i, retained.val i) = 2 * k := by
      rw [hEvenEq, d₀.external_eq]
      rfl
    have hTotal : (∑ i, (degree i + 2)) = 2 * q + 2 * k := by
      have h := d₀.total_degree
      change (∑ i, (degree i + 2)) = q + q + d₀.external at h
      omega
    have hLe (i) : retained.val i ≤ degree i + 2 :=
      Nat.le_of_lt_succ (Finset.mem_range.mp ((Fintype.mem_piFinset.mp retained.property) i))
    have hstep {p l : ℕ} (hist : ContractionHistory p l) : l ≤ p := by
      induction l generalizing p with
      | zero => exact Nat.zero_le _
      | succ l ih =>
        cases p with
        | zero => exact hist.elim
        | succ p =>
          obtain ⟨_, _, htail⟩ := hist
          exact Nat.succ_le_succ (ih htail)
    have hTree : r ≤ q := by
      have hc := wickSpanningTrees_card t₀.1.property
      rw [Fintype.card_fin] at hc
      have ht := hstep t₀.2.val
      rw [Finset.length_toList] at ht
      change t₀.1.val.card ≤ q at ht
      omega
    have hb := (T.runningSourceWick_pairProfile_halfScale_le_of_fixedRows j σ hσ hMarked
      hκ hρ hCpoint e rootMark B degree retained.val hTotal hRetained hLe hTree hζ
      G hpoint hU hAnalytic hB labels).2
    dsimp only at hb
    refine (le_of_eq ?_).trans hb
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro b _
    dsimp only [runningSourceWickDatumMass]
    have hhalf : (datum S b).external / 2 = k := by rw [hExternal]; omega
    rw [hhalf, show (ρ ^ (datum S b).external : ℝ) = ρ ^ (2 * k) by rw [hExternal],
      show (s / 2) ^ (((datum S b).external : ℝ) / 2 - 1) =
        (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 1) by rw [hExternal]]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have hf (π : Equiv.Perm (Fin (datum S b).external)) :
        (∑' u : (Fin ((datum S b).pairs + (datum S b).pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin (datum S b).external → JetLeg × (ℤ × ℤ)),
          (s ^ 2) ^ r * (s ^ jetWordOrder (fun i => (u.2 i).1) *
            sourceRGFixedMarkOutgoingWeight κ s (fun i => (u.2 i).2) ec *
            ‖coefficientRgSourceTaylorReadout (fun A =>
              sourceRGOutgoingWickTerm (sourceRGPairing T.native T.shells j) (datum S b)
                (fun _ => T.runningSourceInput j E A) (fun i => (u.2 i).1) (fun i => (u.2 i).2) (π, u.1, t)) e‖)) =
          (s ^ 2) ^ r * (∑' u : (Fin ((datum S b).pairs + (datum S b).pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin (datum S b).external → JetLeg × (ℤ × ℤ)),
          s ^ jetWordOrder (fun i => (u.2 i).1) * sourceRGFixedMarkOutgoingWeight κ s (fun i => (u.2 i).2) ec *
            ‖coefficientRgSourceTaylorReadout (fun A =>
              sourceRGOutgoingWickTerm (sourceRGPairing T.native T.shells j) (datum S b)
                (fun _ => T.runningSourceInput j E A) (fun i => (u.2 i).1) (fun i => (u.2 i).2) (π, u.1, t)) e‖) := by
      rw [← tsum_mul_left]
    dsimp only [s, ec, datum] at hf
    simp_rw [hf, ← Finset.mul_sum]
    dsimp only [s, datum, ec]
    field_simp [show infraredScale T.native.shell j ≠ 0 from hs.ne']
  · have hzero (S : I) (b : JetKernelOneStepColorFiber degree retained.val S) :
        T.runningSourceWickDatumMass j κ ρ (datum S b) e = 0 := by
      have : IsEmpty (JetKernelOneStepWickHistories (datum S b).family.blackVertex
          (datum S b).family.whiteVertex) := ⟨fun t => h ⟨S, b, ⟨t⟩⟩⟩
      simp only [runningSourceWickDatumMass, Finset.sum_of_isEmpty, mul_zero]
    simp only [hzero, Finset.sum_const_zero]
    have hi (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) : 0 ≤ incoming o i := by
      unfold incoming
      apply mul_nonneg (by split_ifs <;> positivity)
      split_ifs with hcount
      · exact ENNReal.toReal_nonneg
      · have hb := (hB o (degree i + 2) (count o i) (fun l => ec (labels o i l).val)
          (by omega) (Nat.pos_of_ne_zero hcount)).2
        have hsum : 0 ≤ (∑' z, T.runningSourceFixedRow j (rate o)
            (n := degree i + 2) (fun _ => True) (fun l => ec (labels o i l).val) z) :=
          tsum_nonneg fun z => T.runningSourceFixedRow_nonneg j (rate o) _ _ z
        exact nonneg_of_mul_nonneg_right (hsum.trans hb)
          (show (0 : ℝ) < (degree i + 2).factorial by positivity)
    have ha (o : Fin 2 → Fin (r + 1)) : 0 ≤ amp o := by unfold amp; split_ifs <;> positivity
    have hp : 0 ≤ (∑ o : Fin 2 → Fin (r + 1),
        ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) * amp o *
          ((Cpoint / Cint) * s) ^ ((marked o).card - 1) * ∏ i, incoming o i) := by
      exact Finset.sum_nonneg fun o _ => mul_nonneg (by have := ha o; positivity)
        (Finset.prod_nonneg fun i _ => hi o i)
    exact mul_nonneg (by unfold a τ; positivity) hp

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
