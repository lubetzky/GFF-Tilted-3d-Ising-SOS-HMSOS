-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInduction
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Printed receiving mass at a shared spatial rate and degree reserve -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The receiving induction is available at every degree reserve above the threshold. -/
private theorem preparedReceivingMass_at_reserve
    (D : InfraredShellData) {κ T Cf c₁ cΓ : ℝ}
    (hκ : 0 < κ) (hT : 0 < T) (hCf : 0 ≤ Cf) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ bMin : ℝ, 1 ≤ bMin ∧ ∀ b : ℝ, bMin ≤ b →
    ∀ A : ℝ, 0 ≤ A →
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 96 ∧
    ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
    ∀ (w z : ℕ → ℝ), (∀ l, |z l| ≤ 1 / 96) →
    ∀ (seed : KernelRoots chartCellFermi)
      (Q : ℕ → JetKernel chartCellFermi → JetKernel chartCellFermi),
      (∑' i, wickJoinedNormAt (seed.term i) κ b (infraredScale D 1)) ≤
        ENNReal.ofReal (A * η) →
      (∀ i, (seed.term i).IsIrrelevant) →
      (∀ l K, (Q l K).IsIrrelevant) →
      (∀ (j : ℕ) (K : JetKernel chartCellFermi),
        let s := infraredScale D j
        let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
        N < ⊤ →
          wickJoinedNormAt ((((chartTwoStartUnitCandidate D).rem (j + 1) K).add
            (preparedParentInheritedQuarticMark D (j + 1) K)).add (Q (j + 1) K))
            κ b (infraredScale D (j + 1)) ≤ ENNReal.ofReal T * N) →
      (∀ l : ℕ, 1 ≤ l →
        wickJoinedNormAt (preparedParentPrintedQuarticKernel D l (w l)) κ b (infraredScale D l)
          ≤ ENNReal.ofReal ((1 / 2 + Cf) * b ^ 4 * η)) →
      (∀ j : ℕ,
        let s : ShellHistory (j + 1) := fun i => (w i, z i)
        Nonempty (JetKernelTreeShellControl
          ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
          (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (j + 1)) c₁ cΓ)) →
      let R := printedPreparedInheritedRoots D w z seed (fun l K =>
        (((chartTwoStartUnitCandidate D).rem l K).add
          (preparedParentInheritedQuarticMark D l K)).add (Q l K))
      ∀ j : ℕ,
        let l := j + 1
        let P := (R j).insert (preparedParentPrintedQuarticKernel D l (w l))
        (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) ∧
        (∑' i, (P.term i).normAt κ b (infraredScale D l)) ≤ ENNReal.ofReal (C * η) := by
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hc_lt : c < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hS₀ : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let v := 1 / Real.sqrt (2 * (1 - (1 / 96 : ℝ)))
  have hv : v < 1 := by
    dsimp only [v]
    rw [div_lt_one (by positivity)]
    exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num)
  let bMin := max 1 (max (4 * Real.sqrt cΓ / (1 - v))
    (Real.sqrt (8 * T * jetKernelOneStepSelfConstant * cΓ / (1 - c))))
  refine ⟨bMin, le_max_left _ _, fun b hbMin => ?_⟩
  have hb : 1 ≤ b := (le_max_left _ _).trans hbMin
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let L := T * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hL_half : L ≤ (1 - c) / 2 := by
    have hg : 0 < 1 - c := sub_pos.mpr hc_lt
    have hb' : Real.sqrt (8 * T * jetKernelOneStepSelfConstant * cΓ / (1 - c)) ≤ b :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hbMin)
    have hnum : 0 ≤ 8 * T * jetKernelOneStepSelfConstant * cΓ / (1 - c) := by positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb' 2
    rw [Real.sq_sqrt hnum, div_le_iff₀ hg] at hsq
    have he : L = (4 * T * jetKernelOneStepSelfConstant * cΓ) / b ^ 2 := by
      dsimp only [L]
      rw [div_pow, Real.sq_sqrt hcΓ.le]
      ring
    rw [he, div_le_iff₀ (sq_pos_of_pos hb₀)]
    linarith only [hsq]
  let θ := c + L
  have hθ : θ < 1 := by dsimp only [θ]; linarith
  have hθ₀ : 0 ≤ θ := add_nonneg hc hL
  intro A hA
  let F := (1 / 2 + Cf) * b ^ 4
  let M := A + (L * F + 1) / (1 - θ)
  let C := M + F
  let lam := c₁ / cΓ
  let E := T * (2 * lam)
  let J := 1 + lam * C + E * C ^ 2
  let ε := min (1 / 96) J⁻¹
  have hF : 0 < F := by dsimp only [F]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hC : 0 < C := add_pos_of_nonneg_of_pos hM hF
  have hlam : 0 < lam := div_pos hc₁ hcΓ
  have hE : 0 < E := by dsimp only [E]; positivity
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hε : 0 < ε := lt_min (by norm_num) (inv_pos.mpr hJ)
  have hε₉₆ : ε ≤ 1 / 96 := min_le_left _ _
  refine ⟨C, ε, hC, hε, hε₉₆, ?_⟩
  intro η hη hsη w z hz seed Q hseed hseedI hQI hprep hFresh hline R
  have hηJ : η * J ≤ 1 := by
    apply (le_div_iff₀ hJ).mp
    rw [one_div]
    exact hsη.trans (min_le_right _ _)
  have hsmall : lam * (C * η) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show lam * C ≤ J by dsimp only [J]; linarith only [hE.le, sq_nonneg C, mul_nonneg hE.le (sq_nonneg C)]) hη
    nlinarith only [h, hηJ]
  have hquad : (E * C ^ 2) * η ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show E * C ^ 2 ≤ J by dsimp only [J]; linarith only [mul_nonneg hlam.le hC.le]) hη
    nlinarith only [h, hηJ]
  have hclose : c * (M * η) + T * ((L / T) * (C * η) + 2 * lam * (C * η) ^ 2) ≤ M * η := by
    have hMform : (1 - θ) * M = (1 - θ) * A + (L * F + 1) := by
      dsimp only [M]
      field_simp [ne_of_gt (sub_pos.mpr hθ)]
    have hMle : θ * M + L * F + 1 ≤ M := by
      linarith only [hMform, mul_nonneg (sub_nonneg.mpr hθ.le) hA]
    have hquad' := mul_le_mul_of_nonneg_right hquad hη
    have hlinear := mul_le_mul_of_nonneg_right hMle hη
    calc
      _ = (θ * M + L * F) * η + ((E * C ^ 2) * η) * η := by
        dsimp only [θ, E, C]
        field_simp [hT.ne']
        ring
      _ ≤ _ := by linarith only [hquad', hlinear]
  have hreserve (l : ℕ) :
      1 / Real.sqrt (2 * ‖(1 : ℂ) + (z l : ℂ)‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hh' : ‖(z l : ℂ)‖ ≤ 1 / 96 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hz l
    have hn : 1 - (1 / 96 : ℝ) ≤ ‖(1 : ℂ) + (z l : ℂ)‖ := by
      have he := norm_add_le ((1 : ℂ) + (z l : ℂ)) (-(z l : ℂ))
      rw [add_neg_cancel_right, norm_one, norm_neg] at he
      linarith
    have hroot : 1 / Real.sqrt (2 * ‖(1 : ℂ) + (z l : ℂ)‖) ≤ v :=
      one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))
    have hb' : 4 * Real.sqrt cΓ / (1 - v) ≤ b :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hbMin)
    have hp := (div_le_iff₀ (sub_pos.mpr hv)).mp hb'
    have hlast : 4 * (Real.sqrt cΓ / b) ≤ 1 - v := by
      rw [← mul_div_assoc, div_le_iff₀ hb₀, mul_comm (1 - v)]
      exact hp
    linarith only [hroot, hlast]
  exact preparedReceiving_induction D hκ.le hb₀ hc₁ hcΓ hT hM hF.le hL hη
    (le_add_of_nonneg_right (by positivity) : A ≤ M) (c := c) rfl rfl hsmall hclose hreserve
    hz hline hseed hseedI hQI hprep hFresh

/-- The actual printed receiving roots admit any sufficiently small common
spatial rate and any sufficiently large common degree reserve. The bounds
are depth uniform and the reserve can also be used for marked suffixes. -/
theorem printedPreparedReceivingRoots_joinedMass_at_reserve (D : InfraredShellData) :
    ∃ cap c₁ cΓ : ℝ, 0 < cap ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ bMin : ℝ, 1 ≤ bMin ∧ ∀ b : ℝ, bMin ≤ b →
      ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 96 ∧
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1) ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η → z 0 = 0 →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ j : ℕ,
        let l := j + 1
        let R := printedPreparedReceivingRoots D a w z j
        let P := R.insert (preparedParentPrintedQuarticKernel D l (w l))
        (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) ∧
        (∑' i, (P.term i).normAt κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) ∧
        Nonempty (JetKernelTreeShellControl
          ((chartTwoStartUnitCandidate D).pair
            (preparedParentCellFiniteHistory (fun i : Fin (j + 1 + 1) => (w i, z i))))
          (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D l) c₁ cΓ) := by
  obtain ⟨cap₁, hcap₁, hreceiving⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  obtain ⟨cap₂, bMin, hcap₂, _, hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨Cf, cap₃, hCf, hcap₃, hfresh⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨c₁, cΓ, cap₄, hc₁, hcΓ, hcap₄, hShell⟩ := printedPreparedPositiveShellControl D
  let cap := min cap₁ (min cap₂ (min cap₃ cap₄))
  refine ⟨cap, c₁, cΓ, lt_min hcap₁ (lt_min hcap₂ (lt_min hcap₃ hcap₄)), hc₁, hcΓ, ?_⟩
  intro κ hκ hcap
  have hκ₁ : κ ≤ cap₁ := hcap.trans (min_le_left _ _)
  have hκ₂ : κ ≤ cap₂ := hcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ₃₄ : κ ≤ min cap₃ cap₄ := hcap.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨T, hT, hreceive⟩ := hreceiving κ hκ hκ₁
  obtain ⟨b₀, hb₀, hmass⟩ := preparedReceivingMass_at_reserve D hκ hT hCf.le hc₁ hcΓ
  let bReq := max b₀ (max bMin (16 * Real.sqrt cΓ))
  refine ⟨bReq, hb₀.trans (le_max_left _ _), ?_⟩
  intro b hbReq
  have hb : 1 ≤ b := (hb₀.trans (le_max_left _ _)).trans hbReq
  have hbMin' : max bMin (16 * Real.sqrt cΓ) ≤ b := (le_max_right _ _).trans hbReq
  have hmass := hmass b ((le_max_left _ _).trans hbReq)
  have hbudget : 4 * (Real.sqrt cΓ / b) ≤ 1 / 4 := by
    have h := (le_max_right bMin (16 * Real.sqrt cΓ)).trans hbMin'
    rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hb)]
    linarith only [h]
  have hreserve (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96) :
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := jetSharp_normalization_reserve ζ hz
    rw [Real.rpow_neg (by positivity)] at h
    rw [one_div, Real.sqrt_eq_rpow]
    linarith only [h, hbudget]
  obtain ⟨A, r, hA, hr, hseed⟩ := hseed κ b hκ hκ₂ ((le_max_left _ _).trans hbMin')
  obtain ⟨C, ε, hC, hε, hε₉₆, hmass⟩ := hmass A hA.le
  refine ⟨C, min ε (r / 2), hC, lt_min hε (half_pos hr),
    (min_le_left _ _).trans hε₉₆, hreserve, ?_⟩
  intro η hη hηε a w z ha _ hw hz j
  have hηε' : η ≤ ε := hηε.trans (min_le_left _ _)
  have ha' : |a| < r := (ha.trans (hηε.trans (min_le_right _ _))).trans_lt (half_lt_self hr)
  obtain ⟨_, hseedI, hseedMass⟩ := hseed a (z 1) ha' (hz 1)
  have hseedMass' := hseedMass.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hA.le))
  have hFresh := printedFresh_joinedMass D hCf.le (zero_lt_one.trans_le hb) hη
    (fun l hl => hfresh D l hl κ b (hκ₃₄.trans (min_le_left _ _)) (w l)) hw
  have H := hmass η hη hηε' w z hz (printedPreparedShellOneSeed D a (z 1))
    (printedPreparedQuadraticCorrection D) hseedMass' hseedI
    (printedPreparedQuadraticCorrection_irrelevant D)
    (fun j K hN => (hreceive b hb j K hN).2.1) hFresh
    (hShell κ hκ.le (hκ₃₄.trans (min_le_right _ _)) w z hz) j
  exact ⟨H.1, H.2, hShell κ hκ.le (hκ₃₄.trans (min_le_right _ _)) w z hz j⟩

end TiltedIsing.Impl.Reference.GMT17Printed
