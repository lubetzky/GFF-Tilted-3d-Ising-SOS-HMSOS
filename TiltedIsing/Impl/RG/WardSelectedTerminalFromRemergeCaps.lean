-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StoppedRemergeScaleCap
public import TiltedIsing.Impl.RG.WardPointShellFromFixedPlane
public import TiltedIsing.Impl.RG.WardTerminalSupportedProfiles
public import TiltedIsing.Impl.Reference.SelectedReceivingVacua
import TiltedIsing.Impl.RG.WardTerminalProfilePoisson
import TiltedIsing.Impl.Reference.W4UniformChartBounds

public section

open Filter Set Metric
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.Reference.Packet7R1
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open WardMerger

/-- The remerge and receiving caps give the quartic increment and ratio bounds
on the selected run used in the tested Ward terminal estimate. -/
theorem packet8Ward_selectedTerminalBound_of_remergeAndReceivingCaps
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input)
    (hRemerge : P.hRun.selection.s.val ≤
      (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val)
    (hReceiving : P.hRun.selection.s.val ≤
      (selectedNativeReceivingVacua_of_proposition10
        P.hRun.support.val P.hRun.support.property hPrinted).choose) :
    let A := P.hRun
    ∃ R cap : ℝ, 0 < R ∧ 0 < cap ∧
      ∀ i, let D := packet7C3SelectedChart A.selection.P i
        ∀ (g r : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R → 0 < r → r ≤ cap →
          (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
          (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
          ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
              Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
              let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
              let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
              let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
                (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
              ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
                ∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop, ‖T L.val H‖ ≤ C * q ^ H := by
  intro A
  let S := A.selection
  let hR0 := (packet7C3SelectedR0WithIncrementRate_of_proposition10
    A.support.val A.support.property hPrinted).choose_spec.2
  have hs : S.s.val ≤ hR0.choose :=
    hRemerge.trans (packet10StoppedP188RemergeScaleCap_le_innerR0 A.support hPrinted)
  obtain ⟨r₀, hr₀, hInc, _, _⟩ := hR0.choose_spec.2.2 P.weights S.s S.b S.P hs
  have hRate := packet7R0QuarticIncrementRate_of_ball hr₀ hInc
  obtain ⟨r, hr, hVac⟩ := (selectedNativeReceivingVacua_of_proposition10
    A.support.val A.support.property hPrinted).choose_spec.2 S.P hReceiving
  obtain ⟨κ₀, ε, hκ₀, hε, hεsmall, Hpoint⟩ :=
    selectedWardPointShell_of_fixedPlane_and_quarticRate S.P hRate r hr
      (fun i g hg => (hVac i).1 g (mem_ball_zero_iff.mpr hg))
  have hlo : 0 < S.s.val / (4 * (1 + S.b * S.s.val)) :=
    div_pos S.s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg S.P.hb.le S.s.property.le)))
  obtain ⟨d, κ₁, hd, hκ₁, hTerminal⟩ :=
    packet8Ward_terminal_supportedProfiles_of_pointShell_and_profileMass (hi := 1/2)
      hlo (pow_pos S.s.property 2) ε hε hεsmall
  let κ := min κ₀ κ₁
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  obtain ⟨δ, hδ, hPoint⟩ := Hpoint κ hκ (min_le_left ..)
  refine ⟨min d δ, 1, lt_min hd hδ, one_pos, ?_⟩
  intro i D g r hg _ _ _ _ a b ψ J₁ J₂ hTest f₁ f₂ T
  have hgd : ‖(g : ℂ)‖ < d := mem_ball_zero_iff.mp
    (Metric.ball_subset_ball (min_le_left ..) hg)
  have hPoint' := hPoint i g (Metric.ball_subset_ball (min_le_right ..) hg)
  obtain ⟨B, C, hB, hC, hProfile⟩ := wardTerminal_supportedProfileMass D g r a b ψ J₁ J₂ hTest
  have h := hTerminal D (packet7C3SelectedChart_gaussianWidth_mem_compact S.P i).2
    (packet7W4_selectedChart_discriminant_ge S.P i) κ g r (min_le_right ..) hgd
    a b ψ J₁ J₂ hTest hPoint' B C hB hC hProfile
  simpa only [T, f₁, f₂, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    ite_true, one_ne_zero, ite_false] using h

end TiltedIsing.Impl.RG.Weak51
