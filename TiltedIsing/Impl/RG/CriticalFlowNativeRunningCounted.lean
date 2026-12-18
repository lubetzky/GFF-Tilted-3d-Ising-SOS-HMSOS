-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningBranching
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSelf
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSeed
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkSeriesBudget
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries
import Mathlib.Tactic

/-! # The counted native masses in scalar Taylor units -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- Summing the actual signed Wick datum masses reduces to the scalar
allocation envelope. The unmarked input uses its prepared native norm.
The marked input uses its fixed-tuple word norm in inverse-length units
(§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWickMass_le_of_wordBudget
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (b : ℕ → ℝ) {E : Finset CoefficientRgEdge} :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let ζ := T.prescription.normalization j
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    let u := (U.normAt κ ρ s).toReal
    let θ := (Cpoint / Cint) * s
    let A (r : ℕ) := ((Cint / Cgram) / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))
    U.FiniteAt κ ρ s → ζ ≠ 0 → a + τ ≤ 4 / 5 → a + 4 * τ ≤ 1 →
    (∀ E n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      let row (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight κ ρ s e z *
        ‖coefficientRgSourceTupleReadout
          (fun E A => T.runningSourceInput j E A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖
      Summable row ∧ ∑' z, row z ≤ b m) →
    ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → E,
      let mass {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :=
        T.runningSourceWickDatumMass j κ ρ d e
      (Summable fun d : JetKernelOneStepCanonicalSelfIndex => mass d.datum) ∧
      (∑' d : JetKernelOneStepCanonicalSelfIndex, mass d.datum) ≤
        (2 * jetKernelOneStepSelfConstant * τ ^ 2) * b m ∧
      ∀ r : ℕ, (Summable (fun d : JetKernelOneStepColorDatum (r + 2) => mass d)) ∧
        (∑' d : JetKernelOneStepColorDatum (r + 2), mass d) ≤
          A r * sourceRGFixedMarkAllocationRow θ u b (r + 2) m := by
  classical
  intro s U ζ a τ u θ A hU hζ hSelf hBranch hAnalytic hWord m hm e mass
  let ec : Fin m → CoefficientRgEdge := Subtype.val ∘ e
  let B (f m : ℕ) (e' : Fin m → CoefficientRgEdge) :=
    (∑' z, T.runningSourceFixedRow j κ (n := f) (fun _ => True) e' z) / (f.factorial : ℝ)
  have hBudget (n m : ℕ) (e' : Fin m → CoefficientRgEdge) (hn : 2 ≤ n) (hm : 0 < m) :
      let full := T.runningSourceFixedRow j κ (n := n) (fun _ => True) e'
      Summable full ∧ (∑' z, full z) ≤ (n.factorial : ℝ) * B n m e' := by
    intro full
    have h := T.runningSourceFixedWordMass_eq_degreeRows j κ hρ e'
    refine ⟨(h.1.mp (hWord hm.ne' e').1).1 ⟨n, hn⟩, ?_⟩
    dsimp only [B, full]
    rw [mul_div_cancel₀ _ (by positivity : (n.factorial : ℝ) ≠ 0)]
  have hMark {n : ℕ} (hn : n ≠ 0) (e' : Fin n → CoefficientRgEdge) :
      let row (d : ℕ) := s⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) * B (d + 2) n e'
      Summable row ∧ ∑' d, row d ≤ b n := by
    intro row
    let shift : ℕ ≃ {f : ℕ // 2 ≤ f} :=
      { toFun := fun d => ⟨d + 2, by omega⟩
        invFun := fun d => d.val - 2
        left_inv := fun d => Nat.add_sub_cancel d 2
        right_inv := fun d => Subtype.ext (Nat.sub_add_cancel d.property) }
    let mass (d : {f : ℕ // 2 ≤ f}) :=
      s⁻¹ * ρ ^ d.val * (Real.sqrt s) ^ d.val * B d.val n e'
    have h := T.runningSourceFixedWordMass_eq_degreeRows j κ hρ e'
    have hw := hWord hn e'
    have hSum : Summable mass := (h.1.mp hw.1).2
    exact ⟨shift.summable_iff.mpr hSum,
      (shift.tsum_eq mass).trans_le ((h.2 hw.1).symm.trans_le hw.2)⟩
  let ordinary (d : ℕ) := (s ^ 2)⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) * (U.degreeNorm κ s d).toReal
  have hs : 0 < s := G.scale_pos
  have hCi := G.line_pos
  have hCg := G.gram_pos
  have hOrd (d : ℕ) : ordinary d = U.oneStepInputDegreeMass κ ρ s (d + 2) := by
    rw [JetKernel.oneStepInputDegreeMass_add_two, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hp : s ^ (((d + 2 : ℕ) : ℝ) / 2 - 2) = (s ^ 2)⁻¹ * (Real.sqrt s) ^ (d + 2) := by
      rw [Real.rpow_sub hs, Real.rpow_two, Real.rpow_div_two_eq_sqrt _ hs.le, Real.rpow_natCast]
      ring
    push_cast at hp
    rw [hp]
    unfold ordinary
    ring
  have hOrdS : Summable ordinary :=
    ((summable_nat_add_iff 2).mpr hU.oneStepInputDegreeMass_summable).congr (fun d => (hOrd d).symm)
  have hOrdSum : (∑' d, ordinary d) ≤ u := by
    simp only [hOrd, u, ← hU.tsum_oneStepInputDegreeMass]
    exact tsum_comp_le_tsum_of_inj hU.oneStepInputDegreeMass_summable
      (U.oneStepInputDegreeMass_nonneg κ ρ s) (show Function.Injective (fun d : ℕ => d + 2) from
        fun _ _ h => Nat.add_right_cancel h)
  let root : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  let labels {r : ℕ} (o : Fin m → Fin r) (i : Fin r) :=
    (Fintype.equivFin {k : Fin m // o k = i}).symm
  have hSelfMass := T.runningSourceWickDatumMass_self_le_of_fixedRows j σ hσ hMarked
    hρ G hpoint hCpoint B root e hU hAnalytic hBudget hζ hSelf labels
  let c := Fintype.card {k : Fin m // (fun _ : Fin m => (0 : Fin 1)) k = 0}
  have hc : c = m := by simp [c]
  have hSelfDegree := hMark (hc ▸ hm : c ≠ 0) (fun k => ec (labels (fun _ => (0 : Fin 1)) 0 k).val)
  have hSelfResult := hSelfMass hSelfDegree.1
  refine ⟨hSelfResult.1, hSelfResult.2.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (hSelfDegree.2.trans_eq (congrArg b hc))
      (mul_nonneg (mul_nonneg (by norm_num) jetKernelOneStepSelfConstant_nonneg) (sq_nonneg _))
  · intro r
    let count (o : Fin m → Fin (r + 2)) (i : Fin (r + 2)) := Fintype.card {k : Fin m // o k = i}
    let mark (o : Fin m → Fin (r + 2)) := Finset.univ.image o
    have hz (o : Fin m → Fin (r + 2)) (i : Fin (r + 2)) : count o i = 0 ↔ i ∉ mark o := by
      rw [Fintype.card_eq_zero_iff]
      simp only [mark, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun h ⟨k, hk⟩ => h.false ⟨k, hk⟩, fun h => ⟨fun k => h ⟨k.val, k.property⟩⟩⟩
    let incoming (o : Fin m → Fin (r + 2)) (i : Fin (r + 2)) (d : ℕ) :=
      (if i ∈ mark o then s⁻¹ else (s ^ 2)⁻¹) * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
        (if count o i = 0 then (U.degreeNorm κ s d).toReal
         else B (d + 2) (count o i) (fun k => ec (labels o i k).val))
    have hIn (o : Fin m → Fin (r + 2)) (i : Fin (r + 2)) :
        Summable (incoming o i) ∧ (∑' d, incoming o i d) ≤
          if i ∈ mark o then b (count o i) else u := by
      by_cases hi : i ∈ mark o
      · have hi' : count o i ≠ 0 := (hz o i).not.mpr (not_not_intro hi)
        simpa only [incoming, ite_true, hi, hi', ite_false] using
          hMark hi' (fun k => ec (labels o i k).val)
      · simpa only [incoming, hi, ite_false, (hz o i).mpr hi, ite_true, ordinary] using
          And.intro hOrdS hOrdSum
    have hMass := T.runningSourceWickDatumMass_branching_le_of_fixedRows j σ hσ hMarked
      hρ G hpoint hCpoint B (r := r + 1) (by omega) root e hU
      hAnalytic hBudget hζ hBranch labels (fun o i => (hIn o i).1)
    refine ⟨hMass.1, hMass.2.trans ?_⟩
    have hFactor : (2 / ((r + 1 + 1 : ℕ) * (r + 1 : ℕ)) * (Cint / Cgram) ^ (r + 1) *
        (1 / 2 : ℝ) ^ (r + 1 + 1)) = A r := by
      have hPow : ((Cint / Cgram) / 2) ^ (r + 1) =
          (Cint / Cgram) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1) := by
        rw [show (Cint / Cgram) / 2 = (Cint / Cgram) * (1 / 2) by ring, mul_pow]
      unfold A
      rw [hPow, pow_succ (1 / 2 : ℝ) (r + 1)]
      push_cast
      ring
    rw [hFactor]
    apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity)
    unfold sourceRGFixedMarkAllocationRow
    apply Finset.sum_le_sum
    intro o _
    have hAlloc : 0 ≤ ((∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)) *
        θ ^ ((mark o).card - 1) := by unfold θ; positivity
    apply mul_le_mul_of_nonneg_left _ hAlloc
    have hn (i : Fin (r + 2)) (d : ℕ) : 0 ≤ incoming o i d := by
      have hB (n l : ℕ) (e' : Fin l → CoefficientRgEdge) : 0 ≤ B n l e' := by
        unfold B
        exact div_nonneg (tsum_nonneg fun z => T.runningSourceFixedRow_nonneg j κ _ _ z)
          (by positivity)
      unfold incoming
      apply mul_nonneg
      · have hh : 0 ≤ if i ∈ mark o then s⁻¹ else (s ^ 2)⁻¹ := by
          split_ifs <;> positivity
        exact mul_nonneg (mul_nonneg hh (pow_nonneg hρ.le _)) (pow_nonneg (Real.sqrt_nonneg _) _)
      · split_ifs
        · exact ENNReal.toReal_nonneg
        · exact hB _ _ _
    exact Finset.prod_le_prod₀ (fun i _ => tsum_nonneg (hn i)) (fun i _ => (hIn o i).2)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
