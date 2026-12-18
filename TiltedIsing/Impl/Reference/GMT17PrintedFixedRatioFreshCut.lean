-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioScheduleMass
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshBirth
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingSignedSuccessor
import Mathlib.Tactic

/-! # Mixed fresh-carry schedules on the printed occurrence family -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- Center the fresh quartic strictly before the cut. The printed seed,
lines and inherited preparation are shared by the two sides. -/
@[expose] noncomputable def printedFixedRatioFreshCut
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (cut : ℕ) : PrintedFixedRatioSchedule :=
  { printedFixedRatioSchedule D a w z with
    fresh := fun l =>
      if l < cut then jetLocalQuartic chartCellFermi ((w l : ℂ) / 2)
      else preparedParentPrintedQuarticKernel D l (w l) }

/-- Adjacent cuts agree through the input to the birth shell. At that
shell the difference between their fresh terms is the signed carry. -/
theorem printedFixedRatioFreshCut_birth (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    let C := printedFixedRatioFreshCut D a w z (j + 2)
    let P := printedFixedRatioFreshCut D a w z (j + 1)
    let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
    C.inherit ζ j = P.inherit ζ j ∧
      P.fresh (j + 1) = (C.fresh (j + 1)).add
        (preparedParentCarryKernel (chartCellSamplingRadius D (j + 1)) (w (j + 1))) := by
  intro C P ζ
  refine ⟨C.inherit_congr P ζ j rfl ?_ (fun _ _ => rfl) (fun _ _ => rfl), ?_⟩
  · intro l hl
    simp only [C, P, printedFixedRatioFreshCut, ite_eq_left (show l < j + 2 by omega),
      ite_eq_left (show l < j + 1 by omega)]
  · simp only [C, P, printedFixedRatioFreshCut, Nat.lt_irrefl, ite_false,
      ite_eq_left (Nat.lt_succ_self (j + 1)), preparedParentPrintedQuarticKernel]

private theorem centeredFresh_joinedMass (D : InfraredShellData) (l : ℕ)
    {κ b η : ℝ} (hb : 0 < b) (w : ℝ) (hw : |w| ≤ η) :
    wickJoinedNormAt (jetLocalQuartic chartCellFermi ((w : ℂ) / 2)) κ b (infraredScale D l) ≤
      ENNReal.ofReal (b ^ 4 / 2 * η) := by
  have hs : 0 < infraredScale D l := div_pos D.dStar.property (by positivity)
  refine (wickJoinedNormAt_le_normAt_of_degree_le_four _ _ _ _ hs.le ?_).trans
    ((jetLocalQuartic_normAt_le _ _ κ b _ hs).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro n hn α x
    simp [jetLocalQuartic, JetKernel.onsite, show n ≠ 4 by omega]
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ b ^ 4 * (η / 2) := by gcongr
      _ = _ := by ring

/-- Both sides of every fresh-carry cut satisfy the same ordinary
receiving estimate. The constants and degree thresholds precede the cut
and the observation shell. -/
theorem printedFixedRatioFreshCut_joinedMass (D : InfraredShellData) :
    ∃ cap c₁ cΓ : ℝ, 0 < cap ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ cut j : ℕ,
        let S := printedFixedRatioFreshCut D a w z cut
        let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
        (∀ i, ((S.inherit ζ j).term i).IsIrrelevant) ∧
          (∑' i, wickJoinedNormAt ((S.input ζ j).term i) κ b (infraredScale D (j + 1))) ≤
            ENNReal.ofReal (C * η) ∧
          Nonempty (JetKernelTreeShellControl (S.pair (j + 1))
            (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (j + 1)) c₁ cΓ) := by
  obtain ⟨p, hp, HP⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  obtain ⟨s, bSeed, hs, _, HS⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨Cf, f, hCf, hf, HF⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨c₁, cΓ, g, hc₁, hcΓ, hg, HG⟩ := printedPreparedPositiveShellControl D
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
  intro η hη hηε a w z ha hw hz cut j S ζ
  have ha' : |a| < r := (ha.trans (hηε.trans (min_le_right _ _))).trans_lt (half_lt_self hr)
  obtain ⟨_, hI, hSeed⟩ := HS a (z 1) ha' (hz 1)
  have hSeed' : (∑' i, wickJoinedNormAt (S.seed.term i) κ b (infraredScale D 1)) ≤
      ENNReal.ofReal (A * η) :=
    hSeed.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hA.le))
  have hShell := HG κ hκ.le (hfg.trans (min_le_right _ _)) w z hz
  have hFresh (l : ℕ) :
      wickJoinedNormAt (S.fresh (l + 1)) κ b (infraredScale D (l + 1)) ≤ ENNReal.ofReal (F * η) := by
    by_cases hl : l + 1 < cut
    · have h := centeredFresh_joinedMass D (l + 1) (κ := κ) hb' (w (l + 1)) (hw _)
      have hF : b ^ 4 / 2 ≤ F := by
        dsimp only [F]
        nlinarith only [mul_nonneg hCf.le (pow_nonneg hb'.le 4)]
      simpa only [S, printedFixedRatioFreshCut, ite_eq_left hl] using
        h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hF hη))
    · simpa only [S, printedFixedRatioFreshCut, ite_eq_right hl, F] using
        printedFresh_joinedMass D hCf.le hb' hη
          (fun l hl => HF D l hl κ b (hfg.trans (min_le_left _ _)) (w l)) hw (l + 1) (Nat.succ_pos l)
  have hζ (l : ℕ) : ‖ζ l - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz l
  obtain ⟨hInherited, hInput⟩ := HM S ζ η hη (hηε.trans (min_le_left _ _)) hζ hI hSeed'
    hFresh hShell (fun l K => receivingRepresentative_irrelevant D (l + 2) K)
    (fun l K hN => (HB b hb₁ (l + 1) K hN).2.1) j
  exact ⟨hInherited, hInput, hShell j⟩

end TiltedIsing.Impl.Reference.GMT17Printed
