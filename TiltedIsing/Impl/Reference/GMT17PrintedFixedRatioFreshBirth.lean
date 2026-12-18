-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryBranchMass
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInduction
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReadout
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryUnary
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedEndpointFlow
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Separate outgoing costs of the fresh carry mark -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem freshCarry_joinedSides_le (D : InfraredShellData) (l : ℕ)
    (R : KernelRoots chartCellFermi) (w : ℂ) {κ b C η : ℝ} (hb : 0 < b)
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hw : ‖w‖ ≤ η) :
    let s := infraredScale D l
    let P := R.insert (preparedParentPrintedQuarticKernel D l w)
    let T := R.insert (jetLocalQuartic chartCellFermi (w / 2))
    (∑' i, wickJoinedNormAt (P.term i) κ b s) ≤ ENNReal.ofReal (C * η) →
    (∑' i, wickJoinedNormAt (T.term i) κ b s) +
      (∑' i, wickJoinedNormAt (P.term i) κ b s) ≤ ENNReal.ofReal ((2 * C + b ^ 4 / 2) * η) := by
  intro s P T hP
  let K := jetLocalQuartic chartCellFermi (w / 2)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hR : (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal (C * η) :=
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i => (Sum.inr i : P.Ix))
      Sum.inr_injective (fun i => wickJoinedNormAt (P.term i) κ b s)).trans hP
  have hThin : wickJoinedNormAt K κ b s ≤ K.normAt κ b s := by
    apply wickJoinedNormAt_le_normAt_of_degree_le_four _ _ _ _ hs.le
    intro n hn a x
    simp [K, jetLocalQuartic, JetKernel.onsite, show n ≠ 4 by omega]
  have hTop : wickJoinedNormAt K κ b s ≤ ENNReal.ofReal (b ^ 4 * (η / 2)) := by
    refine hThin.trans ((jetLocalQuartic_normAt_le _ _ κ b s hs).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw (by norm_num)) (by positivity)
  have hT : (∑' i, wickJoinedNormAt (T.term i) κ b s) ≤ ENNReal.ofReal ((C + b ^ 4 / 2) * η) := by
    change (∑' i : Unit ⊕ R.Ix, _) ≤ _
    rw [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype, Fintype.sum_unique]
    refine (add_le_add hTop hR).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine (add_le_add hT hP).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem freshCarry_joinedMark_le (D : InfraredShellData) (l : ℕ)
    (I : Type) (i₀ : I) (w : ℂ) (mark : I → JetKernel chartCellFermi) {κ b m : ℝ}
    (hAt : mark i₀ = preparedParentCarryKernel (chartCellSamplingRadius D l) w)
    (hAway : ∀ i, i ≠ i₀ → mark i = JetKernel.zero chartCellFermi)
    (hMass : (preparedParentCarryKernel (chartCellSamplingRadius D l) w).normAt κ b (infraredScale D l) ≤
      ENNReal.ofReal m) :
    let s := infraredScale D l
    (∑' i, wickJoinedNormAt (mark i) κ b s) ≤ ENNReal.ofReal m ∧
      (∑' i, wickJoinedNormAt (chartHigherDegree (mark i)) κ b s) ≤ ENNReal.ofReal 0 := by
  intro s
  let K := preparedParentCarryKernel (chartCellSamplingRadius D l) w
  have hHigh : chartHigherDegree K = JetKernel.zero chartCellFermi :=
    carryKernel_higherDegree_zero _ _
  have hdeg (n : ℕ) (hn : 4 < n) (a : Fin n → JetLeg) (x : Fin n → Position) : K.value n a x = 0 := by
    simpa only [chartHigherDegree, ite_eq_left hn, JetKernel.zero] using
      congrArg (fun V : JetKernel chartCellFermi => V.value n a x) hHigh
  have hZ : wickJoinedNormAt (JetKernel.zero chartCellFermi) κ b s = 0 := by
    simp [wickJoinedNormAt, JetKernel.zero]
  constructor
  · rw [tsum_eq_single i₀]
    · have hs : 0 ≤ s := (div_pos D.dStar.property (by positivity)).le
      simpa only [hAt] using
        (wickJoinedNormAt_le_normAt_of_degree_le_four K κ b s hs hdeg).trans hMass
    · intro i hi
      simp only [hAway i hi, hZ]
  · have H (i : I) : chartHigherDegree (mark i) = JetKernel.zero chartCellFermi := by
      by_cases hi : i = i₀
      · subst i
        exact (congrArg chartHigherDegree hAt).trans hHigh
      · rw [hAway i hi]
        apply JetKernel.ext_value
        funext n a x
        simp [chartHigherDegree, JetKernel.zero]
    simp only [H, hZ, tsum_zero, ENNReal.ofReal_zero, le_rfl]

private theorem freshCarry_readout_costs {C L lam X Y η r : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hlam : 0 ≤ lam) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hr : 0 ≤ r) :
    C * (L * (Y * η * r) + 2 * lam * (X * η) * (Y * η * r)) ≤
      (C * (L + 2 * lam * X) * Y) * η * r ∧
    C * (L * 0 + 2 * lam * (X * η) * (Y * η * r)) ≤
      (C * (L + 2 * lam * X) * Y) * η ^ 2 * r := by
  constructor
  · have h := mul_le_mul_of_nonneg_right hη₁ (show 0 ≤ C * 2 * lam * X * Y * η * r by positivity)
    nlinarith only [h]
  · nlinarith only [show 0 ≤ C * L * Y * η ^ 2 * r by positivity]

/-- On the actual printed receiving prefix, the fresh carry replacement
has a linear two-leg budget and a quadratic raw-quartic budget. Both
retain one power of the receiving radius. The two ordinary sides
differ only at the fresh quartic address. -/
theorem printedPreparedFreshCarry_fastReadouts (D : InfraredShellData) :
    ∃ κ b ε A : ℝ, 0 < κ ∧ 1 ≤ b ∧ 0 < ε ∧ 0 < A ∧
      ∀ (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
        0 ≤ η → η ≤ ε → |a| ≤ η → z 0 = 0 →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        let l := j + 1
        let s := infraredScale D l
        let g := (chartTwoStartUnitCandidate D).pair
          (preparedParentCellFiniteHistory (j := l) (fun i => (w i, z i)))
        let R := printedPreparedReceivingRoots D a w z j
        let P := R.insert (preparedParentPrintedQuarticKernel D l (w l))
        let T := R.insert (jetLocalQuartic chartCellFermi ((w l : ℂ) / 2))
        let mark := preparedParentSingleCarryMark D l (.inl () : P.Ix) (w l)
        let U (i : JetKernelOneStepCanonicalSelfIndex × P.Ix) :=
          (JetKernel.oneStepCanonicalSelf g i.1 (mark i.2)).normalize 1
        let V := preparedParentMixedBranchTerm g T.term P.term mark 1
        ((∑' i, ENNReal.ofReal (((U i).localReadout (s / 2)).magnitude : ℝ)) +
          (∑' i, ENNReal.ofReal (((V i).localReadout (s / 2)).magnitude : ℝ))) ≤
            ENNReal.ofReal (A * η * radius l) ∧
        ((∑' i, ENNReal.ofReal ‖((U i).localReadout (s / 2)).quartic‖) +
          (∑' i, ENNReal.ofReal ‖((V i).localReadout (s / 2)).quartic‖)) ≤
            ENNReal.ofReal (A * η ^ 2 * radius l) := by
  obtain ⟨μ, b, X₀, r, c₁, cΓ, hμ, hb, hX₀, hr, hr₁, hc₁, hcΓ, hGuard, HM⟩ :=
    printedPreparedReceivingRoots_joinedMass_withPositiveShellControl D
  obtain ⟨Cₘ, cap, hCₘ, hcap, HC⟩ := preparedParentCarryKernel_receiving_bound
  let κ := min μ cap
  have hκ : 0 < κ := lt_min hμ hcap
  have hκμ : κ ≤ μ := min_le_left _ _
  obtain ⟨C, hC, HRead⟩ := printedPreparedMixedMark_fastReadouts_le κ hκ
  let lam := c₁ / cΓ
  let X := 2 * X₀ + b ^ 4 / 2
  let Y := Cₘ * b ^ 4
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let A := (C * b⁻¹ ^ 2) * (L + 2 * lam * X) * Y
  let ε := min r (1 / (1 + lam * X))
  have hL : 0 ≤ L := by
    have J := jetKernelOneStep_le_self_constant 0
    norm_num at J
    dsimp only [L]
    positivity
  have hlam : 0 < lam := div_pos hc₁ hcΓ
  have hX : 0 < X := by dsimp only [X]; positivity
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hε : 0 < ε := lt_min hr (by positivity)
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨κ, b, ε, A, hκ, hb, hε, hA, ?_⟩
  intro a w z η j hη hηε ha hz hw hzg l s g R P T mark U V
  have hηr := hηε.trans (min_le_left _ _)
  have hη₁ : η ≤ 1 := hηr.trans (hr₁.trans (by norm_num))
  have hsmall : lam * (X * η) ≤ 1 := by
    have H := (le_div_iff₀ (show 0 < 1 + lam * X by positivity)).mp
      (hηε.trans (min_le_right _ _))
    nlinarith only [H, hη]
  obtain ⟨hP, _, ⟨S⟩, _⟩ := HM η hη hηr a w z ha hz hw hzg j
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hPκ : (∑' i, wickJoinedNormAt (P.term i) κ b s) ≤ ENNReal.ofReal (X₀ * η) :=
    (ENNReal.tsum_le_tsum (fun i => wickJoinedNormAt_mono_rate (P.term i) hκμ b s hs.le)).trans hP
  have hwη : ‖(w l : ℂ)‖ ≤ η := by simpa [Complex.norm_real, Real.norm_eq_abs] using hw l
  have hSides := freshCarry_joinedSides_le D l R (w l) (zero_lt_one.trans_le hb)
    hX₀.le hη hwη hPκ
  have hRad : 0 < radius l := by unfold radius; positivity
  have hK : (preparedParentCarryKernel (chartCellSamplingRadius D l) (w l)).normAt κ b s ≤
      ENNReal.ofReal (Y * η * radius l) := by
    have H := HC D l l (Nat.succ_pos j) le_rfl b (w l)
    rw [div_self hRad.ne', mul_one] at H
    exact (JetKernel.normAt_le_of_spatialWeight_le _ hs.le (min_le_right μ cap)).trans
      (H.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwη hY.le) hRad.le)))
  have hMarks : (∑' i, wickJoinedNormAt (mark i) κ b s) ≤ ENNReal.ofReal (Y * η * radius l) ∧
      (∑' i, wickJoinedNormAt (chartHigherDegree (mark i)) κ b s) ≤ ENNReal.ofReal 0 :=
    freshCarry_joinedMark_le D l P.Ix (.inl ()) (w l) mark
      (by simp only [mark, preparedParentSingleCarryMark, ite_true])
      (fun i hi => by
        change i ≠ (Sum.inl () : Unit ⊕ R.Ix) at hi
        dsimp only [mark, preparedParentSingleCarryMark]
        exact if_neg hi) hK
  let S' := S.lowerRate (by positivity : 0 ≤ κ * Real.sqrt (Real.sqrt 2))
    (mul_le_mul_of_nonneg_right hκμ (Real.sqrt_nonneg _))
  have h1 : ‖(1 : ℂ) - 1‖ ≤ (1 / 96 : ℝ) := by norm_num
  obtain ⟨hScalar, hQuartic⟩ := HRead S' hb 1 h1 (hGuard 1 h1)
    T.term P.term mark (mul_nonneg hX.le hη) (by positivity : 0 ≤ Y * η * radius l) le_rfl
    hsmall hSides hMarks.1 hMarks.2
  obtain ⟨hs', hq'⟩ := freshCarry_readout_costs (C := C * b⁻¹ ^ 2) (L := L) (lam := lam)
    (X := X) (Y := Y) (by positivity) hL hlam.le hX.le hY.le hη hη₁ hRad.le
  exact ⟨hScalar.trans (ENNReal.ofReal_le_ofReal hs'), hQuartic.trans (ENNReal.ofReal_le_ofReal hq')⟩

end TiltedIsing.Impl.Reference.GMT17Printed
