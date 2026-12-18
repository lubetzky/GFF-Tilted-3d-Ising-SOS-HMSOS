-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineBirth
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioLineBirthMass
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedHigh
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedHigh
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReadout
import all TiltedIsing.Impl.Reference.GMT17NativeChartSecondHighDegree
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import Mathlib.Tactic

/-! # Summed line births on the adjacent folded cuts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The signed difference at each fast address of the common input. The
two adjacent schedules have equal inputs by `printedFixedRatioFoldedLineCut_birth`. -/
@[expose] noncomputable def printedFixedRatioFoldedLineCut_mark
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh j : ℕ) (ν : ℂ) :
    let S := printedFixedRatioFoldedLineCut D a w z fresh (j + 1)
    let U := S.input (fun l => 1 + (z l : ℂ)) j
    PrintedFastIx U.Ix → JetKernel chartCellFermi :=
  let S := printedFixedRatioFoldedLineCut D a w z fresh (j + 1)
  let T := printedFixedRatioFoldedLineCut D a w z fresh (j + 2)
  let U := S.input (fun l => 1 + (z l : ℂ)) j
  fun i => printedFixedRatioLineRaw U (T.pair (j + 1)) ν i -
    printedFixedRatioLineRaw U (S.pair (j + 1)) ν i

/-- The whole fast line/cofactor birth, before and after receiving
preparation. The high-degree unary birth uses the high-degree incoming
mass, while branching supplies its second ordinary activity. The
normalization can be either the actual outgoing normalization or one
for observation at the birth shell. -/
theorem printedFixedRatioFoldedLineCut_birthMass (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∃ C Q ε : ℝ, 0 < C ∧ 0 < Q ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ (fresh j : ℕ) (ν : ℂ), ‖ν - 1‖ ≤ 1 / 96 →
        let l := j + 1
        let s := infraredScale D l
        let t := infraredScale D (l + 1)
        let M := printedFixedRatioFoldedLineCut_mark D a w z fresh j ν
        let R i := printedPreparedReceivingRepresentative D (l + 1) (M i)
        (∑' i, (wickJoinedReweight (M i) κ s).pretrimNorm κ b s) ≤
          ENNReal.ofReal (C * η * radius l ^ 2) ∧
        (∀ i, (R i).IsIrrelevant) ∧
        (∑' i, wickJoinedNormAt (R i) κ b t) ≤ ENNReal.ofReal (C * η * radius l ^ 2) ∧
        (∑' i, wickJoinedNormAt (chartHigherDegree (R i)) κ b t) ≤
          ENNReal.ofReal (Q * η ^ 2 * radius l ^ 2) ∧
        (∑' i, ENNReal.ofReal (((M i).localReadout t).magnitude : ℝ)) ≤
          ENNReal.ofReal (C * η * radius l ^ 2) ∧
        (∑' i, ENNReal.ofReal ‖((M i).localReadout t).quartic‖) ≤
          ENNReal.ofReal (Q * η ^ 2 * radius l ^ 2) := by
  obtain ⟨p, _, _, hp, _, _, HP⟩ := printedFixedRatioFoldedLineCut_inputMass D
  obtain ⟨q, c₁, cΓ, hq, hc₁, hcΓ, HG⟩ := printedFixedRatioFoldedLine_shellControl D
  obtain ⟨e, he, HE⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  refine ⟨min p (min q e), lt_min hp (lt_min hq he), ?_⟩
  intro κ hκ hcap
  obtain ⟨bP, hbP, HP⟩ := HP κ hκ (hcap.trans (min_le_left _ _))
  obtain ⟨B, hB, HE⟩ := HE κ hκ ((hcap.trans (min_le_right _ _)).trans (min_le_right _ _))
  obtain ⟨J, hJ, Hread⟩ := jetLocalReadout_norm_bound κ hκ
  let b₀ := max bP (16 * Real.sqrt (2 * cΓ))
  refine ⟨b₀, hbP.trans (le_max_left _ _), ?_⟩
  intro b hb
  have hb' : 1 ≤ b := hbP.trans ((le_max_left _ _).trans hb)
  have hbPos : 0 < b := zero_lt_one.trans_le hb'
  obtain ⟨A, Q, ε, hA, hQ, hε, HP⟩ := HP b ((le_max_left _ _).trans hb)
  let lam := c₁ / cΓ
  have hlam : 0 ≤ lam := div_nonneg hc₁.le hcΓ.le
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b) ^ 2
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]
    positivity
  let C := 2 * (L * A + 2 * lam * A ^ 2) + 1
  let Q' := 2 * (L * Q + 2 * lam * A ^ 2) + 1
  let E := 1 + lam * A + lam * Q
  have hE : 0 < E := by dsimp only [E]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hQ' : 0 < Q' := by dsimp only [Q']; positivity
  let F := J * b⁻¹ ^ 2
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  refine ⟨(1 + B + F) * C, (1 + F) * Q', min ε (min 1 E⁻¹), by positivity, by positivity,
    lt_min hε (lt_min zero_lt_one (inv_pos.mpr hE)), ?_⟩
  intro η hη hηε a w z ha hw hz fresh j ν hν l s t M R
  have hη₁ := (hηε.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hηE := (hηε.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hη (sub_nonneg.mpr hη₁)]
  have hA₁ : lam * (A * η) ≤ 1 := by
    calc
      _ ≤ E * η := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp only [E]; linarith [mul_nonneg hlam hQ.le]) hη
      _ ≤ 1 := by simpa only [mul_inv_cancel₀ hE.ne'] using mul_le_mul_of_nonneg_left hηE hE.le
  have hQ₁ : lam * (Q * η ^ 2) ≤ 1 := by
    calc
      _ ≤ lam * (Q * η) := by gcongr
      _ ≤ E * η := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp only [E]; linarith [mul_nonneg hlam hA.le]) hη
      _ ≤ 1 := by simpa only [mul_inv_cancel₀ hE.ne'] using mul_le_mul_of_nonneg_left hηE hE.le
  let S := printedFixedRatioFoldedLineCut D a w z fresh l
  let T := printedFixedRatioFoldedLineCut D a w z fresh (l + 1)
  let U := S.input (fun k => 1 + (z k : ℂ)) j
  let U' := U.map chartHigherDegree
  let dg := printedFoldedPairing (printedFoldedLineDefect l (z l))
  let d := radius l ^ 2
  have hd : 0 < d := pow_pos (innerDefect_radius_pos l) 2
  have hd' : d ≤ 1 / 2 := by
    have hr := innerDefect_radius_le_half (Nat.succ_pos j)
    exact (pow_le_pow_left₀ (innerDefect_radius_pos l).le hr 2).trans (by norm_num)
  obtain ⟨hOrd, hHigh, _⟩ := HP η hη (hηε.trans (min_le_left _ _)) a w z ha hw hz fresh l j
  obtain ⟨_, hS, hT⟩ := printedFixedRatioFoldedLineCut_birth D a w z fresh j
  obtain ⟨⟨H⟩, HG⟩ := HG κ hκ.le ((hcap.trans (min_le_right _ _)).trans (min_le_left _ _)) w z hz j
  obtain ⟨G⟩ := HG 0 (by norm_num)
  have hg0 : printedFixedRatioFoldedLine D w z l 0 = S.pair l := by
    rw [hS]
    apply pairing_ext
    funext α β
    simp only [printedFixedRatioFoldedLine, JetKernelOneStepPairingData.perturb, zero_mul, add_zero]
    rfl
  let G' : JetKernelTreeShellControl (S.pair l) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ := hg0 ▸ G
  have hνB : 1 / Real.sqrt (2 * ‖ν‖) + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 := by
    have hbudget : 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 / 4 := by
      have h := (le_max_right bP (16 * Real.sqrt (2 * cΓ))).trans hb
      rw [← mul_div_assoc, div_le_iff₀ hbPos]
      linarith only [h]
    have h := jetSharp_normalization_reserve ν hν
    rw [Real.rpow_neg (by positivity)] at h
    rw [one_div, Real.sqrt_eq_rpow]
    linarith only [h, hbudget]
  obtain ⟨hU, hV⟩ := printedFixedRatioLineRaw_sub_pretrim U G' H hκ.le hbPos hd hd' ν hν hνB
    (mul_nonneg hA.le hη) hA₁ hOrd
  have hW := (printedFixedRatioLineRaw_sub_pretrim U' G' H hκ.le hbPos hd hd' ν hν hνB
    (mul_nonneg hQ.le (sq_nonneg _)) hQ₁ hHigh).1
  let M' i := printedFixedRatioLineRaw U' ((S.pair l).perturb dg 1) ν (.inl i) -
    printedFixedRatioLineRaw U' (S.pair l) ν (.inl i)
  have hm (i : PrintedFastIx U.Ix) :
      M i = printedFixedRatioLineRaw U ((S.pair l).perturb dg 1) ν i -
        printedFixedRatioLineRaw U (S.pair l) ν i := by
    dsimp only [M, printedFixedRatioFoldedLineCut_mark]
    rw [hT]
  have hSelf : (∑' i : JetKernelOneStepCanonicalSelfIndex × U.Ix,
      (wickJoinedReweight (M (.inl i)) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (2 * d * (L * (A * η))) := by
    simpa only [hm] using hU
  have hBranch : (∑' i : (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix),
      (wickJoinedReweight (M (.inr i)) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (2 * d * (2 * lam * (A * η) ^ 2)) := by
    simpa only [hm] using hV
  have hP : (∑' i, (wickJoinedReweight (M i) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (C * η * d) := by
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    refine (add_le_add hSelf hBranch).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hSquare : (A * η) ^ 2 ≤ A ^ 2 * η := by rw [mul_pow]; gcongr
    have hV' := mul_le_mul_of_nonneg_left hSquare (show 0 ≤ 2 * d * (2 * lam) by positivity)
    dsimp only [C]
    nlinarith only [hV', mul_nonneg hη hd.le]
  have Hpoint (i : PrintedFastIx U.Ix) := HE b hb' l (M i)
    ((ENNReal.le_tsum i).trans_lt (hP.trans_lt ENNReal.ofReal_lt_top))
  have hR : (∑' i, wickJoinedNormAt (R i) κ b t) ≤ ENNReal.ofReal (B * (C * η * d)) := by
    rw [ENNReal.ofReal_mul hB.le]
    refine (ENNReal.tsum_le_tsum (fun i => (Hpoint i).2.1)).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hP _
  have hCηd : 0 ≤ C * η * d := mul_nonneg (mul_nonneg hC.le hη) hd.le
  have hP' : C * η * d ≤ (1 + B + F) * C * η * d := by
    nlinarith only [mul_nonneg hB.le hCηd, mul_nonneg hF hCηd]
  have hR' : B * (C * η * d) ≤ (1 + B + F) * C * η * d := by
    nlinarith only [hCηd, mul_nonneg hF hCηd]
  have hHalf : t = s / 2 := infraredScale_succ D l
  have hHighInput (n : ℕ) (hn : 4 < n) (i : U.Ix) :
      (U.term i).value n = (U'.term i).value n := by
    funext α x
    simp only [U', KernelRoots.map, Function.comp_apply, chartHigherDegree, ite_eq_left hn]
  have hUnary (i : JetKernelOneStepCanonicalSelfIndex × U.Ix) (n : ℕ) (hn : 4 ≤ n)
      (α : Fin n → JetLeg) (x : Fin n → Position) :
      (M (.inl i)).value n α x = (M' i).value n α x := by
    rw [hm]
    let gT := (S.pair l).perturb dg 1
    let gS := S.pair l
    let z := ν⁻¹ ^ (n / 2)
    change z * (JetKernel.oneStepCanonicalSelf gT i.1 (U.term i.2)).value n α x +
      (-1 : ℂ) * (z * (JetKernel.oneStepCanonicalSelf gS i.1 (U.term i.2)).value n α x) =
      z * (JetKernel.oneStepCanonicalSelf gT i.1 (U'.term i.2)).value n α x +
      (-1 : ℂ) * (z * (JetKernel.oneStepCanonicalSelf gS i.1 (U'.term i.2)).value n α x)
    rw [chartCanonicalSelf_value_eq_of_high_agree gT i.1 (U.term i.2) (U'.term i.2)
      (fun q hq => hHighInput q hq i.2) n hn α x,
      chartCanonicalSelf_value_eq_of_high_agree gS i.1 (U.term i.2) (U'.term i.2)
      (fun q hq => hHighInput q hq i.2) n hn α x]
  have hRead {I : Type} (K : I → JetKernel chartCellFermi) {f : ℝ}
      (hf : (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal f) :
      (∑' i, ENNReal.ofReal (((K i).localReadout t).magnitude : ℝ)) ≤ ENNReal.ofReal (F * f) := by
    rw [hHalf]
    exact mixedMark_fast_magnitudeSum_le K hκ.le G.scale_pos hJ.le
      (fun V => Hread chartCellFermi V b (s / 2) hb' (half_pos G.scale_pos)) hf
  have hQηd : 0 ≤ Q' * η ^ 2 * d := by positivity
  refine ⟨hP.trans (ENNReal.ofReal_le_ofReal hP'), fun i => (Hpoint i).1,
    hR.trans (ENNReal.ofReal_le_ofReal hR'), ?_, ?_, ?_⟩
  · have hHighUnary (i : JetKernelOneStepCanonicalSelfIndex × U.Ix) :
        chartHigherDegree (M (.inl i)) = chartHigherDegree (M' i) := by
      apply JetKernel.ext_value
      funext n α x
      by_cases hn : 4 < n
      · simp only [chartHigherDegree, ite_eq_left hn, hUnary i n hn.le]
      · simp only [chartHigherDegree, ite_eq_right hn]
    have hUR : (∑' i : JetKernelOneStepCanonicalSelfIndex × U.Ix,
        wickJoinedNormAt (chartHigherDegree (R (.inl i))) κ b t) ≤ ENNReal.ofReal (2 * d * (L * (Q * η ^ 2))) := by
      refine (ENNReal.tsum_le_tsum (fun i => ?_)).trans hW
      rw [printedPreparedReceivingRepresentative_high_eq, hHighUnary, hHalf]
      exact mixedMark_high_half_le (M' i) hκ.le G.scale_pos
    have hVR : (∑' i : (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix),
        wickJoinedNormAt (chartHigherDegree (R (.inr i))) κ b t) ≤
        ENNReal.ofReal (2 * d * (2 * lam * (A * η) ^ 2)) := by
      refine (ENNReal.tsum_le_tsum (fun i => ?_)).trans hBranch
      rw [printedPreparedReceivingRepresentative_high_eq, hHalf]
      exact mixedMark_high_half_le (M (.inr i)) hκ.le G.scale_pos
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    refine (add_le_add hUR hVR).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Q']
    nlinarith only [mul_nonneg (sq_nonneg η) hd.le, mul_nonneg hF hQηd]
  · refine (hRead M hP).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith only [hCηd, mul_nonneg hB.le hCηd]
  · have hEq (i : JetKernelOneStepCanonicalSelfIndex × U.Ix) :
        ((M (.inl i)).localReadout t).quartic = ((M' i).localReadout t).quartic := by
      change (M (.inl i)).symbol 3 id 0 = (M' i).symbol 3 id 0
      simp only [JetKernel.symbol_at_zero, hUnary i 4 le_rfl]
    have hReadU := hRead M' hW
    have hReadB := hRead (fun i => M (.inr i)) hBranch
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    refine (add_le_add ((ENNReal.tsum_le_tsum (fun i => ?_)).trans hReadU)
      ((ENNReal.tsum_le_tsum (fun i => mixedMark_quartic_le_magnitude (M (.inr i)) t)).trans hReadB)).trans ?_
    · rw [hEq i]
      exact mixedMark_quartic_le_magnitude _ _
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [Q']
      nlinarith only [hQηd, mul_nonneg hF (mul_nonneg (sq_nonneg η) hd.le)]

end TiltedIsing.Impl.Reference.GMT17Printed
