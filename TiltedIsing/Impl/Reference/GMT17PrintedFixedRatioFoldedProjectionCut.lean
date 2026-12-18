-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionSeed
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineBirth
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCut
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingSignedSuccessor
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed
import Mathlib.Tactic

/-! # Adjacent same-input projection cuts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The two changes at a receiving address come from the same normalized
raw kernel. The inherited carry already has the subtraction sign in the
printed preparation, so removing it uses the negative of that mark. -/
@[expose] noncomputable def foldedReceivingMark
    (D : InfraredShellData) (carry : Bool) (l : ℕ) (K : JetKernel chartCellFermi) :
    JetKernel chartCellFermi :=
  preparedParentProjectionSeed D l K +
    if carry then preparedParentInheritedQuarticMark D l K else 0

/-- Squared radius for the projection and one radius for the inherited carry. -/
@[expose] noncomputable def foldedReceivingRadius (carry : Bool) (l : ℕ) : ℝ :=
  radius l ^ 2 + if carry then radius l else 0

theorem foldedReceivingRadius_nonneg (carry : Bool) (l : ℕ) :
    0 ≤ foldedReceivingRadius carry l := by
  have hr := (innerDefect_radius_pos l).le
  cases carry <;> simp only [foldedReceivingRadius, Bool.false_eq_true, ite_false, ite_true]
  all_goals positivity

theorem foldedReceivingRadius_le (carry : Bool) {l : ℕ} (hl : 1 ≤ l) :
    foldedReceivingRadius carry l ≤ 2 * radius l := by
  have hr := (innerDefect_radius_pos l).le
  have hu := (innerDefect_radius_le_half hl).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hh : radius l ^ 2 ≤ radius l := by
    nlinarith only [mul_le_mul_of_nonneg_left hu hr]
  cases carry <;> simp only [foldedReceivingRadius, Bool.false_eq_true, ite_false, ite_true] <;> linarith only [hr, hh]

private theorem foldedReceivingMark_high_zero (D : InfraredShellData) (carry : Bool) (l : ℕ)
    (K : JetKernel chartCellFermi)
    (hP : ∀ n, n ≠ 2 → ∀ a x, (preparedParentProjectionSeed D l K).value n a x = 0) :
    ∀ n, 4 < n → ∀ a x, (foldedReceivingMark D carry l K).value n a x = 0 := by
  intro n hn a x
  cases carry
  · change (preparedParentProjectionSeed D l K).value n a x + 0 = 0
    rw [hP n (by omega) a x, add_zero]
  · change (preparedParentProjectionSeed D l K).value n a x +
        (preparedParentInheritedQuarticMark D l K).value n a x = 0
    rw [hP n (by omega) a x, inheritedQuarticMark_zero_of_four_lt D l K n hn a x, add_zero]

private theorem negativeFoldedReceivingMark_irrelevant (D : InfraredShellData) (carry : Bool)
    (l : ℕ) (K : JetKernel chartCellFermi) :
    (-(foldedReceivingMark D carry l K)).IsIrrelevant := by
  have hP : (preparedParentProjectionSeed D l K).IsIrrelevant :=
    @JetKernel.trim_isIrrelevant chartCellSampler _ _ D l
  have hC : (preparedParentInheritedQuarticMark D l K).IsIrrelevant :=
    @JetKernel.trim_isIrrelevant chartCellSampler _ _ D l
  have hM : (foldedReceivingMark D carry l K).IsIrrelevant := by
    cases carry
    · change (preparedParentProjectionSeed D l K + 0).IsIrrelevant
      simpa only [add_zero] using hP
    · exact hP.add hC
  refine ⟨?_, ?_, ?_⟩
  · intro a h x
    change (-1 : ℂ) * (foldedReceivingMark D carry l K).value 2 a x = _
    rw [hM.1 a h x, mul_zero]
  · intro a h x
    change (-1 : ℂ) * (foldedReceivingMark D carry l K).value 2 a x = _
    rw [hM.2.1 a h x, mul_zero]
  · intro a h x
    change (-1 : ℂ) * (foldedReceivingMark D carry l K).value 4 a x = _
    rw [hM.2.2 a h x, mul_zero]

/-- The ordinary pretrim norm controls both changes on the same incoming
fast address. The spatial reserve and receiver constants are fixed before
the shell or either choice of carry. -/
theorem foldedReceivingMark_joinedNormAt_le (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ B : ℝ, 0 < B ∧ ∀ (b : ℝ), 1 ≤ b → ∀ (l : ℕ), 1 ≤ l →
        ∀ (carry : Bool) (K : JetKernel chartCellFermi),
          let s := infraredScale D l
          let t := infraredScale D (l + 1)
          let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
          N < ⊤ →
          (∀ n, 4 < n → ∀ a x, (foldedReceivingMark D carry (l + 1) K).value n a x = 0) ∧
          wickJoinedNormAt (foldedReceivingMark D carry (l + 1) K) κ b t ≤
            ENNReal.ofReal (B * foldedReceivingRadius carry (l + 1)) * N := by
  obtain ⟨p, hp, HP⟩ := preparedParentProjectionSeed_joinedNormAt_le D
  obtain ⟨u, C, hu, hC, HC⟩ := inheritedQuarticMark_joinedMass_of_rawMass
  refine ⟨min p u, lt_min hp hu, ?_⟩
  intro κ hκ hk
  obtain ⟨A, hA, HP⟩ := HP κ hκ (hk.trans (min_le_left _ _))
  let B := max A C
  refine ⟨B, hA.trans_le (le_max_left _ _), ?_⟩
  intro b hb l hl carry K s t N hN
  obtain ⟨_, hdeg, hP⟩ := HP b hb l hl K
  refine ⟨foldedReceivingMark_high_zero D carry (l + 1) K hdeg, ?_⟩
  let r := radius (l + 1)
  have hr : 0 ≤ r := (innerDefect_radius_pos _).le
  cases carry
  · change wickJoinedNormAt (preparedParentProjectionSeed D (l + 1) K + 0)
        κ b t ≤ ENNReal.ofReal (B * (r ^ 2 + 0)) * N
    rw [add_zero, add_zero]
    exact hP.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left A C) (sq_nonneg r))) le_rfl)
  · have hs : 0 < s := div_pos D.dStar.property (by positivity)
    have ht : t = s / 2 := infraredScale_succ D l
    have hK : K.normAt κ b t ≤ N :=
      (wickNormAt_le_joinedNormAt K κ b t hκ.le (by rw [ht]; exact (half_pos hs).le)).trans
        (by rw [ht]; exact wickJoinedNormAt_half_le_reweight_pretrim K κ b s hκ.le hs)
    have hF : (∑' _ : Unit, K.normAt κ b t) < ⊤ := by
      rw [tsum_fintype, Fintype.sum_unique]
      exact hK.trans_lt hN
    have hC' := HC hκ.le (hk.trans (min_le_right _ _)) D (l + 1) (by omega) b hb
      (fun _ : Unit => K) hF
    simp only [tsum_fintype, Fintype.sum_unique] at hC'
    change wickJoinedNormAt ((preparedParentProjectionSeed D (l + 1) K).add
      (preparedParentInheritedQuarticMark D (l + 1) K)) κ b t ≤
      ENNReal.ofReal (B * (r ^ 2 + r)) * N
    refine (wickJoinedNormAt_add_le _ _ κ b t).trans
      ((add_le_add hP (hC'.trans (mul_le_mul' le_rfl hK))).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hA.le (sq_nonneg r)) (mul_nonneg hC.le hr)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left A C) (sq_nonneg r))
        (mul_le_mul_of_nonneg_right (le_max_right A C) hr))) le_rfl

/-- Before the receiving cut, replace the sine subtraction by the
folded Taylor subtraction. If `carry` is enabled, center the inherited
quartic subtraction at the same cut. Both changes use the same raw
kernel at each fast occurrence. -/
@[expose] noncomputable def printedFixedRatioFoldedProjectionCut
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (carry : Bool) (fresh line cut : ℕ) :
    PrintedFixedRatioSchedule :=
  { printedFixedRatioFoldedLineCut D a w z fresh line with
    prepare := fun l K => if l < cut then
      printedPreparedReceivingRepresentative D l K - foldedReceivingMark D carry l K
      else printedPreparedReceivingRepresentative D l K }

/-- The two inputs at a projection birth coincide with their original
ordered addresses. The changed projection is applied to the same raw
contraction before the next shell is formed. -/
theorem printedFixedRatioFoldedProjectionCut_birth (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (carry : Bool) (fresh line j : ℕ) :
    let S := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 2)
    let T := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 3)
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    S.inherit ζ j = T.inherit ζ j ∧ S.input ζ j = T.input ζ j ∧
      ∀ K, T.prepare (j + 2) K = S.prepare (j + 2) K - foldedReceivingMark D carry (j + 2) K := by
  intro S T ζ
  have hR : S.inherit ζ j = T.inherit ζ j :=
    S.inherit_congr T ζ j rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun k hk => by
      funext K
      simp only [S, T, printedFixedRatioFoldedProjectionCut,
        ite_eq_left (show k < j + 2 by omega), ite_eq_left (show k < j + 3 by omega)])
  refine ⟨hR, ?_, ?_⟩
  · rw [PrintedFixedRatioSchedule.input, PrintedFixedRatioSchedule.input, hR]
    rfl
  · intro K
    simp only [S, T, printedFixedRatioFoldedProjectionCut, Nat.lt_succ_self, ite_true, lt_self_iff_false, ite_false]

/-- The ordinary mass of the mixed trees stays uniform when the
projection cut changes independently of the line and fresh cuts. -/
theorem printedFixedRatioFoldedProjectionCut_joinedMass (D : InfraredShellData) :
    ∃ cap c₁ cΓ : ℝ, 0 < cap ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ (carry : Bool) (fresh line cut j : ℕ),
          let S := printedFixedRatioFoldedProjectionCut D a w z carry fresh line cut
          let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
          (∀ i, ((S.inherit ζ j).term i).IsIrrelevant) ∧
            (∑' i, wickJoinedNormAt ((S.input ζ j).term i) κ b (infraredScale D (j + 1))) ≤
              ENNReal.ofReal (C * η) ∧
            Nonempty (JetKernelTreeShellControl (S.pair (j + 1))
              (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (j + 1)) c₁ cΓ) := by
  obtain ⟨p, hp, HP⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  obtain ⟨v, hv, HV⟩ := foldedReceivingMark_joinedNormAt_le D
  obtain ⟨s, bSeed, hs, _, HS⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨Cf, f, hCf, hf, HF⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨g, c₁, cΓ, hg, hc₁, hcΓ, HG⟩ := printedFixedRatioFoldedLine_shellControl D
  let cap := min p (min v (min s (min f g)))
  refine ⟨cap, c₁, cΓ, lt_min hp (lt_min hv (lt_min hs (lt_min hf hg))), hc₁, hcΓ, ?_⟩
  intro κ hκ hk
  have hv' := hk.trans (min_le_right _ _)
  have hs' := hv'.trans (min_le_right _ _)
  have hfg := hs'.trans (min_le_right _ _)
  obtain ⟨B, hB, HP⟩ := HP κ hκ (hk.trans (min_le_left _ _))
  obtain ⟨A, hA, HV⟩ := HV κ hκ (hv'.trans (min_le_left _ _))
  obtain ⟨bOrd, hbOrd, HM⟩ :=
    PrintedFixedRatioSchedule.joinedMass_of_localBounds D hκ (show 0 < B + 2 * A by positivity) hc₁ hcΓ
  refine ⟨max bOrd bSeed, hbOrd.trans (le_max_left _ _), ?_⟩
  intro b hb
  have hbOrd' := (le_max_left bOrd bSeed).trans hb
  have hb₁ := hbOrd.trans hbOrd'
  have hb' : 0 < b := zero_lt_one.trans_le hb₁
  obtain ⟨X, r, hX, hr, HS⟩ := HS κ b hκ (hs'.trans (min_le_left _ _))
    ((le_max_right bOrd bSeed).trans hb)
  let F := (1 / 2 + Cf) * b ^ 4
  obtain ⟨C, ε, hC, hε, HM⟩ := HM b hbOrd' X F hX.le (by positivity)
  refine ⟨C, min ε (r / 2), hC, lt_min hε (half_pos hr), ?_⟩
  intro η hη hηε a w z ha hw hz carry fresh line cut j S ζ
  have ha' : |a| < r := (ha.trans (hηε.trans (min_le_right _ _))).trans_lt (half_lt_self hr)
  obtain ⟨_, hI, hSeed⟩ := HS a (z 1) ha' (hz 1)
  have hSeed' : (∑' i, wickJoinedNormAt (S.seed.term i) κ b (infraredScale D 1)) ≤ ENNReal.ofReal (X * η) :=
    hSeed.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hX.le))
  let θ (l : ℕ) : ℂ := if l < line then 1 else 0
  have hθ (l : ℕ) : ‖θ l‖ ≤ 1 := by dsimp only [θ]; split_ifs <;> simp
  have hShell (l : ℕ) := (HG κ hκ.le (hfg.trans (min_le_right _ _)) w z hz l).2 (θ (l + 1)) (hθ _)
  have hFresh (l : ℕ) :
      wickJoinedNormAt (S.fresh (l + 1)) κ b (infraredScale D (l + 1)) ≤ ENNReal.ofReal (F * η) := by
    by_cases hl : l + 1 < fresh
    · have h := centeredFresh_joinedMass D (l + 1) (κ := κ) hb' (w (l + 1)) (hw _)
      have hF : b ^ 4 / 2 ≤ F := by
        dsimp only [F]
        nlinarith only [mul_nonneg hCf.le (pow_nonneg hb'.le 4)]
      simpa only [S, printedFixedRatioFoldedProjectionCut, printedFixedRatioFoldedLineCut,
        printedFixedRatioFoldedLineSchedule, printedFixedRatioFreshCut, ite_eq_left hl] using
        h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hF hη))
    · simpa only [S, printedFixedRatioFoldedProjectionCut, printedFixedRatioFoldedLineCut,
        printedFixedRatioFoldedLineSchedule, printedFixedRatioFreshCut, ite_eq_right hl, F] using
        printedFresh_joinedMass D hCf.le hb' hη
          (fun l hl => HF D l hl κ b (hfg.trans (min_le_left _ _)) (w l)) hw (l + 1) (Nat.succ_pos l)
  have hζ (l : ℕ) : ‖ζ l - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz l
  have hPrepI (l : ℕ) (K : JetKernel chartCellFermi) : (S.prepare (l + 2) K).IsIrrelevant := by
    change (if l + 2 < cut then printedPreparedReceivingRepresentative D (l + 2) K -
      foldedReceivingMark D carry (l + 2) K else printedPreparedReceivingRepresentative D (l + 2) K).IsIrrelevant
    split
    · exact (receivingRepresentative_irrelevant D (l + 2) K).add (negativeFoldedReceivingMark_irrelevant D carry (l + 2) K)
    · exact receivingRepresentative_irrelevant D (l + 2) K
  have hPrep (l : ℕ) (K : JetKernel chartCellFermi) :
      let N := (wickJoinedReweight K κ (infraredScale D (l + 1))).pretrimNorm κ b
        (infraredScale D (l + 1))
      N < ⊤ → wickJoinedNormAt (S.prepare (l + 2) K) κ b (infraredScale D (l + 2)) ≤
        ENNReal.ofReal (B + 2 * A) * N := by
    intro N hN
    let t := infraredScale D (l + 2)
    let J := printedPreparedReceivingRepresentative D (l + 2) K
    let M := foldedReceivingMark D carry (l + 2) K
    have hJ := (HP b hb₁ (l + 1) K hN).2.1
    have hM := (HV b hb₁ (l + 1) (Nat.le_add_left 1 l) carry K hN).2
    have hRadius := foldedReceivingRadius_le carry (show 1 ≤ l + 2 by omega)
    have hr : radius (l + 2) ≤ 1 := (innerDefect_radius_le_half (by omega)).trans (by norm_num)
    have hFactor : A * foldedReceivingRadius carry (l + 2) ≤ 2 * A :=
      (mul_le_mul_of_nonneg_left hRadius hA.le).trans
        (by nlinarith only [mul_le_mul_of_nonneg_left hr hA.le])
    have hM' := hM.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hFactor) (le_refl N))
    change wickJoinedNormAt (if l + 2 < cut then J - M else J) κ b t ≤ _
    split
    · change wickJoinedNormAt (J.add (M.smul (-1))) κ b t ≤ _
      refine (wickJoinedNormAt_add_le J (M.smul (-1)) κ b t).trans ?_
      rw [wickJoinedNormAt_neg]
      exact (add_le_add hJ hM').trans_eq (by rw [← add_mul, ENNReal.ofReal_add hB.le (by positivity : 0 ≤ 2 * A)])
    · exact hJ.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * A))) _)
  obtain ⟨hInherited, hInput⟩ := HM S ζ η hη (hηε.trans (min_le_left _ _)) hζ hI hSeed'
    hFresh hShell hPrepI hPrep j
  exact ⟨hInherited, hInput, hShell j⟩

end TiltedIsing.Impl.Reference.GMT17Printed
