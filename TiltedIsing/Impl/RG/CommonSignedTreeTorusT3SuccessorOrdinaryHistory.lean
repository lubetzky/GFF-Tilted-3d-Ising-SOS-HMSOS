-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdinaryRemainder
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # Uniform ordinary preparation bounds under the local history bounds -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open scoped ENNReal

/-- On any interval of positive depths, small prescribed local jets and
small initial irrelevant remainders leave a common ordinary smallness
margin for both physical preparations. The margin is independent of the
length of the interval. The divisor and shell bounds are read from
the same history throughout. -/
theorem physicalT3_ordinaryInputs_through_of_smallPrescribedLocals :
    ∃ κCap > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κCap →
    ∃ cR > (0 : ℝ), ∀ {ρ c₁ cΓ : ℝ}, 0 < ρ → 0 ≤ c₁ → 0 < cΓ →
      4*(Real.sqrt cΓ/ρ) ≤ 1/4 →
      (2 : ℝ)^(-(15/16 : ℝ)) + 4*cR*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2 ≤ 7/8 →
      ∃ δ > (0 : ℝ), ∀ x : ℝ, 0 < x → x ≤ δ →
      2*(c₁/cΓ)*(3*x) < 1 ∧
      ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k J : ℕ), 0 < k → k ≤ J →
        let D := physicalNativeShellChart A
        let g := PhysicalT2BulkHistory.shells A V
        let H := PhysicalT2BulkHistory.prescription A V
        let s := infraredScale D.shell
        let N := PhysicalT2BulkHistory.normalized A V
        let S := coefficientRgSampledIntegratedKernel D g H V
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        (∀ j, k ≤ j → j < J → SourceRGShellBounds D j κ c₁ cΓ (g j)) →
        (∀ j, k ≤ j → j < J → ‖H.normalization j-1‖ ≤ 1/96) →
        (∀ j, k ≤ j → j ≤ J → (6*ρ^2+ρ^4) * ((H.localCoefficients j).magnitude : ℝ) ≤ x) →
        ((N k).trim D.shell k).normAt κ ρ (s k) ≤ ENNReal.ofReal x →
        ((S k).trim D.shell k).normAt κ ρ (s k) ≤ ENNReal.ofReal x →
        ∀ j, k ≤ j → j ≤ J →
          ((N j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x ∧
          ((S j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x ∧
          (PhysicalT2BulkHistory.input A V j).normAt κ ρ (s j) ≤ ENNReal.ofReal (2*x) ∧
          (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ (s j) ≤ ENNReal.ofReal (2*x) := by
  obtain ⟨κCap, hκCap, hStep⟩ := physicalT3_ordinaryRemainders_succ_of_shellBounds
  refine ⟨κCap, hκCap, ?_⟩
  intro κ hκ hκCap
  obtain ⟨cR, hcR, hStep⟩ := hStep κ hκ hκCap
  refine ⟨cR, hcR, ?_⟩
  intro ρ c₁ cΓ hρ hc₁ hcΓ hGram hGap
  let lam := c₁/cΓ
  have hlam : 0 ≤ lam := div_nonneg hc₁ hcΓ.le
  let δ := min (1/(8*(1+lam))) (1/(64*(1+cR*lam)))
  have hd1 : 0 < 8*(1+lam) := by positivity
  have hd2 : 0 < 64*(1+cR*lam) := by positivity
  have hδ : 0 < δ := lt_min (one_div_pos.mpr hd1) (one_div_pos.mpr hd2)
  refine ⟨δ, hδ, ?_⟩
  intro x hx hxδ
  have h1 := (le_div_iff₀ hd1).mp (hxδ.trans (min_le_left _ _))
  have h2 := (le_div_iff₀ hd2).mp (hxδ.trans (min_le_right _ _))
  have hSmall : 2*lam*(3*x) < 1 := by nlinarith only [h1, hx]
  have hSmall' : lam*(2*x) ≤ 1 := by
    nlinarith only [hSmall, mul_nonneg hlam hx.le]
  have hQ : 2*cR*lam*(2*x)^2 ≤ x/8 := by
    have h : 64*(cR*lam)*x ≤ 1 := by nlinarith only [h2, hx]
    nlinarith only [mul_le_mul_of_nonneg_right h hx.le]
  have hNext :
      ((2 : ℝ)^(-(15/16 : ℝ)) + 4*cR*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2)*x +
        2*cR*lam*(2*x)^2 ≤ x := by
    have hLin := mul_le_mul_of_nonneg_right hGap hx.le
    linarith only [hLin, hQ]
  refine ⟨hSmall, ?_⟩
  intro A V k J hk _hkJ D g H s N S sampler
  let _ : JetSamplingKernel := sampler
  intro hShell hζ hLocal hN hS
  have assemble (j : ℕ) (hkj : k ≤ j) (hjJ : j ≤ J)
      (hN : ((N j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x)
      (hS : ((S j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x) :
      (PhysicalT2BulkHistory.input A V j).normAt κ ρ (s j) ≤ ENNReal.ofReal (2*x) ∧
      (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ (s j) ≤ ENNReal.ofReal (2*x) := by
    let L := JetKernel.localize D.shell.p (s j) (H.localCoefficients j)
    have hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    have hLoc : L.normAt κ ρ (s j) ≤ ENNReal.ofReal x :=
      (JetKernel.localize_normAt_le D.shell.p κ ρ (s j) hs _).trans
        (ENNReal.ofReal_le_ofReal (hLocal j hkj hjJ))
    have hAdd (K : JetKernel D.shell.p) (hK : K.normAt κ ρ (s j) ≤ ENNReal.ofReal x) :
        (L.add K).normAt κ ρ (s j) ≤ ENNReal.ofReal (2*x) := by
      rw [two_mul, ENNReal.ofReal_add hx.le hx.le]
      exact (L.add_normAt_le K κ ρ (s j) hs.le).trans (add_le_add hLoc hK)
    have hNative : PhysicalT2BulkHistory.input A V j = L.add ((N j).trim D.shell j) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hk.trans_le hkj).ne'
      exact PhysicalT2BulkHistory.input_succ A V n
    rw [hNative, sourceRGSampledSourceFreeInput_eq_add_trim D g H V j]
    exact ⟨hAdd _ hN, hAdd _ hS⟩
  have bounds (j : ℕ) (hkj : k ≤ j) (hjJ : j ≤ J) :
      ((N j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x ∧
      ((S j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x := by
    induction j, hkj using Nat.le_induction with
    | base => exact ⟨hN, hS⟩
    | succ j hkj ih =>
        obtain ⟨hNj, hSj⟩ := ih (Nat.le_of_succ_le hjJ)
        obtain ⟨hNative, hSampled⟩ := assemble j hkj (Nat.le_of_succ_le hjJ) hNj hSj
        obtain ⟨hNextN, hNextS⟩ :=
          hStep A V j (hk.trans_le hkj) hρ hx.le (by positivity : 0 ≤ 2*x) hGram hSmall'
            (hShell j hkj hjJ) (hζ j hkj hjJ) hNj hSj hNative hSampled
        have hBound := ENNReal.ofReal_le_ofReal hNext
        exact ⟨hNextN.trans hBound, hNextS.trans hBound⟩
  intro j hkj hjJ
  obtain ⟨hNj, hSj⟩ := bounds j hkj hjJ
  exact ⟨hNj, hSj, assemble j hkj hjJ hNj hSj⟩

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
