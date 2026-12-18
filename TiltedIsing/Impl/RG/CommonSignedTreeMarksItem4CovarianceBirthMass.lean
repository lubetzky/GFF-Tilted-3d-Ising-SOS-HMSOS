-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveUnaryMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveBranchMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RestrictedInputs

import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCovarianceSeed
import Mathlib.Tactic

/-! # The positive-shell covariance birth bounds from the ordinary trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Pointwise positive birth bounds on both charts at fixed numerical
reserves. The ordinary trim and the tagged trim are the two input masses. -/
@[expose] def KernelChart.CovarianceBirthEstimate (D : KernelChart)
    (κ b c₁ cΓ M A C e₀ : ℝ) : Prop :=
      ∀ {j : ℕ} (V dV : JetKernel D.p) (u du : ℕ → JetFlowLocalVector × ℂ)
        (g dg : ℕ → JetKernelOneStepPairingData D.p) (z : ℂ) (η ε m : ℝ),
        0 < η → 0 ≤ ε → ε ≤ e₀ → 0 ≤ m →
        let k := j + 1
        let H : Hist k := fun i => u i.val
        let s := infraredScale D.shell k
        let ζ := 1 + KernelChart.z H
        let G := rescalePairing (g k) ζ⁻¹
        let T := dg k
        let R := (D.item4AddressedOut V u g j).map (D.rem k)
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ‖(H (Fin.last k)).1‖ ≤ ε → ‖KernelChart.z H‖ ≤ ε →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
        (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal (A * ε) →
        (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s) ≤
          ENNReal.ofReal m →
        JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
        JetKernelTreeShellControl T (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ) →
        (D.loc = .sine →
          ∃ (S : SineBranchShellControl G κ s c₁ cΓ M)
            (T' : SineBranchShellControl T κ s (η * c₁) (η * cΓ) M),
            S.radius = T'.radius ∧ 0 < S.radius) →
        let d (i : ℕ) := rescalePairing (dg i) z
        let U := D.item4Seed V dV u du g d k .unary
        let B := D.item4Seed V dV u du g d k .branch
        let a := ‖z‖ * η
        (∑' i, D.item4OutputActivity k κ b (U.term i)) ≤ ENNReal.ofReal (C * a * ε) ∧
        (∑' i : {i // U.initialR i = true}, D.item4OutputActivity k κ b (U.term i.val)) ≤
          ENNReal.ofReal (C * a * m) ∧
        (∑' i, D.item4OutputActivity k κ b (B.term i)) ≤ ENNReal.ofReal (C * a * ε ^ 2) ∧
        (∑' i : {i // B.initialR i = true}, D.item4OutputActivity k κ b (B.term i.val)) ≤
          ENNReal.ofReal (C * a * ε * m)

/-- The actual unary and branching births share the moved ordinary
remainder budget. At the branching birth the selected ordinary initial
tag replaces one of the two surviving activities. The same coefficient
bounds both kinds of marked covariance occurrence through positive
restriction of the sum. -/
theorem KernelChart.item4_covarianceBirthMass_of_trim (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b c₁ cΓ M A : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A →
      ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧
        D.CovarianceBirthEstimate κ b c₁ cΓ M A C e₀ := by
  obtain ⟨uCap, huCap, hU⟩ := D.item4_positiveUnaryBirth_activity_of_joined
  obtain ⟨bCap, hbCap, hB⟩ := D.item4_positiveBranchBirth_activity_of_split
  refine ⟨min uCap bCap, lt_min huCap hbCap, fun κ hκ hk => ?_⟩
  obtain ⟨C₁, hC₁, hU⟩ := hU κ hκ (hk.trans (min_le_left _ _))
  obtain ⟨L, hL, hB⟩ := hB κ hκ (hk.trans (min_le_right _ _))
  intro b c₁ cΓ M A hb hc₁ hcΓ hM hA
  obtain ⟨N, hN, hPrep⟩ := D.item4_preparedMass_of_trim κ b M hb hM
  let X := A + N
  let C₂ := L * (500 * (2 * (c₁ / cΓ)))
  let C := C₁ * X + C₁ + C₂ * X ^ 2 + C₂ * X
  have hX : 0 < X := add_pos_of_nonneg_of_pos hA hN
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  let e₀ := min (1 / 96 : ℝ) (1 / (2 * (c₁ / cΓ) * X))
  have he₀ : 0 < e₀ := lt_min (by norm_num) (by positivity)
  refine ⟨C, e₀, hC, he₀, ?_⟩
  intro j V dV u du g dg z η ε m hη hε he hm k H s ζ G T R hv hLoc hz hGram hR hTag S T₀ hSine d U B a
  let x := X * ε
  have hx : 0 ≤ x := mul_nonneg hX.le hε
  have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz.trans (he.trans (min_le_left _ _))
  have hζ : ζ ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hz'
    norm_num at hz'
  have hsmall : 2 * (c₁ / cΓ) * x ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (c₁ / cΓ) * X)).mp (he.trans (min_le_right _ _))
    simpa only [x, mul_assoc, mul_left_comm, mul_comm] using hh
  have hfinite (i : R.Ix) : wickJoinedNormAt (R.term i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hR.trans_lt ENNReal.ofReal_lt_top)
  have hxx : A * ε + N * ε = x := by dsimp only [x, X]; ring
  obtain ⟨hUnary, hTaylor, hSineMass⟩ := hPrep H R ε (A * ε) hε
    ((he.trans (min_le_left _ _)).trans (by norm_num)) (mul_nonneg hA hε) hLoc hz hR
  rw [hxx] at hUnary
  simp only [hxx] at hTaylor hSineMass
  obtain ⟨hU, hUTag⟩ := hU H R hv hb hη S T₀ hz' hGram z x m hx hm hUnary hTag
  have hBranch := hB V dV u du g dg hv z b c₁ cΓ η x m hb hc₁ hcΓ hη hx hm hζ hGram hsmall
  have hData := by
    refine hBranch ?_
    cases hD : D.loc
    · exact ⟨⟨S⟩, ⟨T₀⟩, hTaylor hD, (D.taylorMarkInput_taggedJoinedMass_eq H R κ b s).le.trans hTag⟩
    · obtain ⟨S', T', hEq, hr⟩ := hSine hD
      exact ⟨M, S', T', hEq, hr, hfinite,
        hSineMass S'.radius S'.radius_nonneg S'.radius_le, hTag⟩
  obtain ⟨hB, hBTag⟩ := hData
  have ha : 0 ≤ a := mul_nonneg (norm_nonneg _) hη.le
  have hUX : 0 ≤ C₁ * X := mul_nonneg hC₁.le hX.le
  have hBX : 0 ≤ C₂ * X := mul_nonneg hC₂.le hX.le
  have hBXX : 0 ≤ C₂ * X ^ 2 := mul_nonneg hC₂.le (sq_nonneg X)
  have h1 : C₁ * X ≤ C := by dsimp only [C]; linarith only [hC₁, hBX, hBXX]
  have h2 : C₁ ≤ C := by dsimp only [C]; linarith only [hUX, hBX, hBXX]
  have h3 : C₂ * X ^ 2 ≤ C := by dsimp only [C]; linarith only [hC₁, hUX, hBX]
  have h4 : C₂ * X ≤ C := by dsimp only [C]; linarith only [hC₁, hUX, hBXX]
  refine ⟨hU.trans (ENNReal.ofReal_le_ofReal ?_), hUTag.trans (ENNReal.ofReal_le_ofReal ?_),
    hB.trans (ENNReal.ofReal_le_ofReal ?_), hBTag.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · change C₁ * a * x ≤ _
    dsimp only [x]
    calc
      _ = (C₁ * X) * a * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ha) hε
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ha) hm
  · change C₂ * a * x ^ 2 ≤ _
    dsimp only [x]
    calc
      _ = (C₂ * X ^ 2) * a * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 ha) (sq_nonneg _)
  · change C₂ * a * x * m ≤ _
    dsimp only [x]
    calc
      _ = (C₂ * X) * a * ε * m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 ha) hε) hm

end TiltedIsing.Impl.RG.Packet3
