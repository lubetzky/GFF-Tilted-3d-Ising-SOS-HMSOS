-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
public import TiltedIsing.Impl.Reference.W4DepthZeroComposed
import TiltedIsing.Impl.Reference.SelectedSignedRows
import TiltedIsing.Impl.Reference.SelectedVolumeLagPath
import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # The R1 state at depth one from the GMT17 input

`packet7W4_depthOneR1State_of_proposition10` proves the clause `Packet7W4DepthOneR1State` under
the printed trajectory input for every chart of a member with `s.val ≤ S` and every
radius below a threshold independent of the chart, from the signed receiving recurrence, the
one-source lag bound and the UV restart bound on the selected disc
(`packet7R1DepthR1State_of_signedRows` at depth one). `…_v4` of the composed depth-zero theorem
has this clause discharged. -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- **R1 state at depth one from the GMT17 input.** Under the printed trajectory input, there is `S > 0`
such that for every member with `s.val ≤ S` there is a radius `R₀ > 0` below which
`Packet7W4DepthOneR1State` holds for every chart `i` and every `ε`. -/
theorem packet7W4_depthOneR1State_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (R ε : ℝ), R ≤ R₀ →
        Packet7W4DepthOneR1State P i R ε := by
  obtain ⟨S₁, hS₁, hSigned⟩ := selectedNativeSignedRows_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hLag⟩ := selectedNativeLagPath_le_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, fun W s b P hs => ?_⟩
  obtain ⟨d₁, A₁, hd₁, hA₁, hCar, k, u, hk, hu, hRec⟩ := hSigned P (hs.trans (min_le_left ..))
  obtain ⟨d₂, A₂, hd₂, hA₂, hL⟩ := hLag P (hs.trans (min_le_right ..))
  obtain ⟨d₃, A₃, hd₃, hA₃, hOut⟩ := selectedNativeUVRestart_close P
  set A : ℝ := max A₁ (max A₂ A₃) with hAdef
  have hA : 0 < A := lt_max_of_lt_left hA₁
  have hA₁A : A₁ ≤ A := le_max_left _ _
  have hA₂A : A₂ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA₃A : A₃ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  set d : ℝ := min d₁ (min d₂ d₃) with hddef
  have hd : 0 < d := lt_min hd₁ (lt_min hd₂ hd₃)
  have hd₁' : d ≤ d₁ := min_le_left _ _
  have hd₂' : d ≤ d₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃' : d ≤ d₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min d (1 / (200 * A)), lt_min hd (by positivity), fun i R ε hR g hpre => ?_⟩
  have hg : ‖g‖ < R := mem_ball_zero_iff.mp hpre.1
  have hgd : ‖g‖ < d := hg.trans_le (hR.trans (min_le_left _ _))
  have hg1 : g ∈ ball (0 : ℂ) d₁ := mem_ball_zero_iff.mpr (hgd.trans_le hd₁')
  have hg2 : g ∈ ball (0 : ℂ) d₂ := mem_ball_zero_iff.mpr (hgd.trans_le hd₂')
  have hg3 : g ∈ ball (0 : ℂ) d₃ := mem_ball_zero_iff.mpr (hgd.trans_le hd₃')
  have hsmall : A * ‖g‖ ≤ 1 / 200 := by
    have h1 : ‖g‖ ≤ 1 / (200 * A) := hg.le.trans (hR.trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hε0 : 0 ≤ A * ‖g‖ := by positivity
  refine packet7R1DepthR1State_of_signedRows (packet7C3SelectedChart P i) g 1
    (fun j l => k i 1 j (j - l) g + if l = j then u i 1 j g else 0) hε0 hsmall 1 ?_ ?_ ?_ ?_
  · calc _ ≤ A₃ * ‖g‖ := hOut i 1 g hg3
      _ ≤ A * ‖g‖ := mul_le_mul_of_nonneg_right hA₃A (norm_nonneg _)
      _ < 1 := by linarith
  · intro j hj
    exact ((hCar i).2.2 j g hg1).1.trans (mul_le_mul_of_nonneg_right hA₁A (norm_nonneg _))
  · intro j hj l hl
    have hLim : Tendsto (fun L : ℝ => nativeBirthColumn (packet7C3SelectedChart P i) g 1 L j (j - l) +
        if l = j then nativeInitialColumn (packet7C3SelectedChart P i) g 1 L j else 0) atTop
        (𝓝 (k i 1 j (j - l) g + if l = j then u i 1 j g else 0)) := by
      apply (hk i 1 g hg1 j (j - l) (Nat.sub_le ..)).add
      split_ifs
      · exact hu i 1 g hg1 j
      · exact tendsto_const_nhds
    have h := hL i 1 j l hl g hg2
    rw [hLim.limUnder_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA₂A (norm_nonneg _)) (pow_nonneg (decay_pos _).le _))
  · intro j hj
    exact hRec i 1 g hg1 j

/-- **W4: the depth-zero instance, with the R1 state at depth one also discharged.** Under the GMT17 input
(`hPrinted`), the hypotheses of `packet7W4_selectedPhysicalAtDepthZero_of_remaining_v3` other than
`Packet7W4DepthOneR1State` suffice: the radius threshold `r₀` is lowered to the radius of
`packet7W4_depthOneR1State_of_proposition10`. Remaining hypotheses: the ordinary seed data of the
chosen torus seed, `Packet7W4DepthZeroWords`, `Packet7W4SectorOneRows`,
`Packet7W4CenteredPairMassLimit` and `Packet7W4FullTransferRead`. -/
theorem packet7W4_selectedPhysicalAtDepthZero_of_remaining_v4
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S → ∀ ρ : ℝ, 1 ≤ ρ →
      ∃ ε₀ r₀ Q₀ κ₀ B₀ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧ 0 ≤ Q₀ ∧ 0 < κ₀ ∧ 0 ≤ B₀ ∧
      ∀ (R ε κ e Q B C : ℝ) (hκ : 0 < κ), 0 ≤ C → 0 < R → 0 < ε →
        R ≤ r₀ → ε ≤ ε₀ → κ ≤ κ₀ → Q₀ ≤ Q → B₀ ≤ B →
        R ≤ (packet7R1NativeFirstInput_coefficientLiftAt P).choose → C * R ≤ e →
      ∀ (i : W.weights × DressedSourceParameter s.val b)
        (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
          NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ),
        (∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R},
          Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
          Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 (seedT g)
            (packet7W4OrdinaryZeroWords P i g.1)) →
        Packet7W4DepthZeroWords P i R ε κ ρ seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4SectorOneRows P i R ε κ ρ hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4CenteredPairMassLimit P i R ε κ ρ hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4FullTransferRead P i R ε seedT →
        Packet7W4SelectedDepthZeroInstance P i R ε κ ρ e Q B C hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V := by
  obtain ⟨S₁, hS₁, H₁⟩ := packet7W4_selectedPhysicalAtDepthZero_of_remaining_v3 support hsupport hPrinted
  obtain ⟨S₂, hS₂, H₂⟩ := packet7W4_depthOneR1State_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, fun W s b P hs ρ hρ => ?_⟩
  obtain ⟨ε₀, r₀, Q₀, κ₀, B₀, h1, h2, h3, h4, h5, H⟩ := H₁ W s b P (hs.trans (min_le_left _ _)) ρ hρ
  obtain ⟨R₀, hR₀, hR1⟩ := H₂ W s b P (hs.trans (min_le_right _ _))
  refine ⟨ε₀, min r₀ R₀, Q₀, κ₀, B₀, h1, lt_min h2 hR₀, h3, h4, h5, ?_⟩
  intro R ε κ e Q B C hκ hC hR hε hRr hεε hκκ hQQ hBB hRlift hCe i seedT U V hSeed hWords hOne
    hPair hRead
  exact H R ε κ e Q B C hκ hC hR hε (hRr.trans (min_le_left _ _)) hεε hκκ hQQ hBB hRlift hCe i
    seedT U V hSeed (hR1 i R ε (hRr.trans (min_le_right _ _))) hWords hOne hPair hRead

end TiltedIsing.Impl.Reference.Packet7R1
