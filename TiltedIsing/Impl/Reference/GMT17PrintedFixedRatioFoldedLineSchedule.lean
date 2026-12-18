-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineControl
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCut
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCut
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingSignedSuccessor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSharedShell
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import Mathlib.Tactic

/-! # Joined receiving mass on the folded Taylor and sine line schedules -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- A line on the common folded occurrence carrier at a prescribed
ratio. The parameter one gives the folded Taylor multiplier. -/
@[expose] noncomputable def printedFixedRatioFoldedLine
    (D : InfraredShellData) (w z : ℕ → ℝ) (l : ℕ) (θ : ℂ) :
    JetKernelOneStepPairingData chartCellFermi :=
  (printedFixedRatioReceivingPair D w z l).perturb
    (printedFoldedPairing (printedFoldedLineDefect l (z l))) θ

/-- Both primitive controls hold at the same spatial rate and with
the same constants throughout a line cut. The defect has its additional
squared radius at the original shell. -/
theorem printedFixedRatioFoldedLine_shellControl (D : InfraredShellData) :
    ∃ cap c₁ cΓ : ℝ, 0 < cap ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap →
      ∀ (w z : ℕ → ℝ), (∀ l, |z l| ≤ 1 / 96) → ∀ j : ℕ,
        let l := j + 1
        let s := infraredScale D l
        let r := radius l
        Nonempty (JetKernelTreeShellControl
          (printedFoldedPairing (printedFoldedLineDefect l (z l)))
          (κ * Real.sqrt (Real.sqrt 2)) s (r^2 * c₁) (r^2 * cΓ)) ∧
        ∀ θ : ℂ, ‖θ‖ ≤ 1 →
          Nonempty (JetKernelTreeShellControl (printedFixedRatioFoldedLine D w z l θ)
            (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) := by
  obtain ⟨a, A, u, ha, hA, hu, HS⟩ := printedPreparedPositiveShellControl D
  obtain ⟨v, b, B, hv, hb, hB, HD⟩ := printedFoldedLineDefect_shellControl D
  let c := max a b
  let C := max A B
  let cap := min u (v / 2)
  have hc : 0 < c := ha.trans_le (le_max_left _ _)
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨cap, 2 * c, 2 * C, lt_min hu (half_pos hv), by positivity, by positivity, ?_⟩
  intro κ hκ hk w z hz j l s r
  let τ := κ * Real.sqrt (Real.sqrt 2)
  have hτ : 0 ≤ τ := mul_nonneg hκ (Real.sqrt_nonneg _)
  have hτ' : τ ≤ v := by
    have hSqrt : Real.sqrt (Real.sqrt 2) ≤ 2 :=
      (Real.sqrt_le_sqrt (show Real.sqrt 2 ≤ 2 by norm_num)).trans (by norm_num)
    have h := hk.trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left hSqrt hκ).trans (by linarith only [h])
  have hz' : ‖(z l : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hz l).trans (by norm_num)
  obtain ⟨S⟩ := HS κ hκ (hk.trans (min_le_left _ _)) w z hz j
  obtain ⟨T⟩ := HD τ hτ hτ' l (Nat.succ_pos j) (z l) hz'
  let S' := enlargePlainShellBudgets S (le_max_left a b) (le_max_left A B)
  let T' := enlargePlainShellBudgets T (mul_le_mul_of_nonneg_left (le_max_right a b) (sq_nonneg r))
    (mul_le_mul_of_nonneg_left (le_max_right A B) (sq_nonneg r))
  have hr : 0 < r := innerDefect_radius_pos l
  have hr₁ : r ≤ 1 := (innerDefect_radius_le_half (Nat.succ_pos j)).trans (by norm_num)
  refine ⟨⟨enlargePlainShellBudgets T' ?_ ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith only [hc]) (sq_nonneg r)
  · exact mul_le_mul_of_nonneg_left (by linarith only [hC]) (sq_nonneg r)
  · intro θ hθ
    have hInv : 1 ≤ (r ^ 2)⁻¹ :=
      (one_le_inv₀ (pow_pos hr 2)).mpr (pow_le_one₀ hr.le hr₁)
    exact ⟨S'.perturb T' (pow_pos hr 2) θ (hθ.trans hInv)⟩

/-- Retain the same prepared seed, quartic schedule and inherited
projection while the positive-shell line parameters vary. -/
@[expose] noncomputable def printedFixedRatioFoldedLineSchedule
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (cut : ℕ) (θ : ℕ → ℂ) :
    PrintedFixedRatioSchedule :=
  { printedFixedRatioFreshCut D a w z cut with pair := fun l => printedFixedRatioFoldedLine D w z l (θ l) }

/-- The actual mixed prefixes with folded line replacements keep a
single depth-independent ordinary mass. The constants precede both
the fresh cut and the line interpolation schedule. -/
theorem printedFixedRatioFoldedLineSchedule_joinedMass (D : InfraredShellData) :
    ∃ cap c₁ cΓ : ℝ, 0 < cap ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ (θ : ℕ → ℂ), (∀ l, ‖θ l‖ ≤ 1) → ∀ cut j : ℕ,
        let S := printedFixedRatioFoldedLineSchedule D a w z cut θ
        let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
        (∀ i, ((S.inherit ζ j).term i).IsIrrelevant) ∧
          (∑' i, wickJoinedNormAt ((S.input ζ j).term i) κ b (infraredScale D (j + 1))) ≤
            ENNReal.ofReal (C * η) ∧
          Nonempty (JetKernelTreeShellControl (S.pair (j + 1))
            (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (j + 1)) c₁ cΓ) := by
  obtain ⟨p, hp, HP⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  obtain ⟨s, bSeed, hs, _, HS⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨Cf, f, hCf, hf, HF⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨g, c₁, cΓ, hg, hc₁, hcΓ, HG⟩ := printedFixedRatioFoldedLine_shellControl D
  let cap := min p (min s (min f g))
  refine ⟨cap, c₁, cΓ, lt_min hp (lt_min hs (lt_min hf hg)), hc₁, hcΓ, ?_⟩
  intro κ hκ hcap
  have htail : κ ≤ min s (min f g) := hcap.trans (min_le_right _ _)
  have hfg : κ ≤ min f g := htail.trans (min_le_right _ _)
  obtain ⟨B, hB, HB⟩ := HP κ hκ (hcap.trans (min_le_left _ _))
  obtain ⟨bOrd, hbOrd, HM⟩ := PrintedFixedRatioSchedule.joinedMass_of_localBounds D hκ hB hc₁ hcΓ
  let b₀ := max bOrd bSeed
  refine ⟨b₀, hbOrd.trans (le_max_left _ _), ?_⟩
  intro b hb
  have hbOrd' := (le_max_left bOrd bSeed).trans hb
  have hb₁ := hbOrd.trans hbOrd'
  have hb' : 0 < b := zero_lt_one.trans_le hb₁
  obtain ⟨A, r, hA, hr, HS⟩ := HS κ b hκ (htail.trans (min_le_left _ _))
    ((le_max_right bOrd bSeed).trans hb)
  let F := (1 / 2 + Cf) * b ^ 4
  obtain ⟨C, ε, hC, hε, HM⟩ := HM b hbOrd' A F hA.le (by positivity)
  refine ⟨C, min ε (r / 2), hC, lt_min hε (half_pos hr), ?_⟩
  intro η hη hηε a w z ha hw hz θ hθ cut j S ζ
  have ha' : |a| < r := (ha.trans (hηε.trans (min_le_right _ _))).trans_lt (half_lt_self hr)
  obtain ⟨_, hI, hSeed⟩ := HS a (z 1) ha' (hz 1)
  have hSeed' : (∑' i, wickJoinedNormAt (S.seed.term i) κ b (infraredScale D 1)) ≤ ENNReal.ofReal (A * η) :=
    hSeed.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hA.le))
  have hShell (l : ℕ) := (HG κ hκ.le (hfg.trans (min_le_right _ _)) w z hz l).2 (θ (l + 1)) (hθ _)
  have hFresh (l : ℕ) :
      wickJoinedNormAt (S.fresh (l + 1)) κ b (infraredScale D (l + 1)) ≤ ENNReal.ofReal (F * η) := by
    by_cases hl : l + 1 < cut
    · have h := centeredFresh_joinedMass D (l + 1) (κ := κ) hb' (w (l + 1)) (hw _)
      have hF : b ^ 4 / 2 ≤ F := by
        dsimp only [F]
        nlinarith only [mul_nonneg hCf.le (pow_nonneg hb'.le 4)]
      simpa only [S, printedFixedRatioFoldedLineSchedule, printedFixedRatioFreshCut, ite_eq_left hl] using
        h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hF hη))
    · simpa only [S, printedFixedRatioFoldedLineSchedule, printedFixedRatioFreshCut, ite_eq_right hl, F] using
        printedFresh_joinedMass D hCf.le hb' hη
          (fun l hl => HF D l hl κ b (hfg.trans (min_le_left _ _)) (w l)) hw (l + 1) (Nat.succ_pos l)
  have hζ (l : ℕ) : ‖ζ l - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz l
  obtain ⟨hInherited, hInput⟩ := HM S ζ η hη (hηε.trans (min_le_left _ _)) hζ hI hSeed'
    hFresh hShell (fun l K => receivingRepresentative_irrelevant D (l + 2) K)
    (fun l K hN => (HB b hb₁ (l + 1) K hN).2.1) j
  exact ⟨hInherited, hInput, hShell j⟩

end TiltedIsing.Impl.Reference.GMT17Printed
