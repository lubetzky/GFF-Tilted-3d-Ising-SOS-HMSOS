-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryMatchedContacts
public import TiltedIsing.Impl.Reference.PositionOrdinaryReceivingStep
import TiltedIsing.Impl.Reference.PositionOrdinaryVacuumStep
import TiltedIsing.Impl.Reference.PositionOrdinaryRatioRun
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # One guarded successor on the ordinary receiving track -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The incoming mass fixes the outgoing ratio, signed local values
and comparison. The outgoing masked rows use only a finite plane mass
at the newly identified local values. -/
theorem selectedPositionOrdinaryTrack_succ_of_neutralComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2) (κ ρ η : ℝ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
      let labels (k : ℕ) := (nativePositionTrackLabels base k).2
      let U := nativePositionTorusTrack base D g 0 u
      let Y := nativePositionPlaneTrack base D g 1 0 v
      let mass k := nativeJetPlaneFamilyMass ((labels k).degree 0) κ ρ (R k) (R k)
        ((labels k).directions 0) (Y k 0)
      let vac k := ∀ᶠ L : ℝ in atTop, ∀ t < k, nativeReceivingVacuum D g L t ≠ 0
      let comp k := Tendsto (fun L => nativeJetFamilyMassAt ((labels k).degree 0) (T L) κ ρ
        (R k) (R k) ((labels k).directions 0) (U k L 0 - Y k 0)) atTop (𝓝 0)
      let rows k := ∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L k
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D k L hT 0 (U k L) l))
          (read (mask (nativePositionTorusTrackTarget D g 1 0 k L 0)))
      let locals := LocalValuesConverge c (gmt20NativePotential (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g (j+1))
      let contacts := ∀ lab : NativePositionLocalLabel 0,
        nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j) 0 lab -
          nativePositionKineticContacts D g (j+1) 0 lab =
          nativePositionPrescribedContacts D g 1 (j+1) 0 lab
      ‖g‖ < δ → 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ → 0 < η → η ≤ 1/201 →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ l, PlaneFlavourNeutral D ((labels j).colors 0 l) ∨ Y j 0 l = 0) →
      ‖nativeStepRatio D g j‖ ≤ 1/201 → rows j → vac j → comp j →
      mass j ≤ ENNReal.ofReal (min (1/(8*θ))
        (min 1 ((ρ * Real.sqrt (1/2))^2 * η / (72 * (N + 8 * θ + 1))))) →
      ‖nativeStepRatio D g (j+1)‖ ≤ η ∧
        nativeStepRatio D g (j+1) = -(Complex.I * nativePositionKineticContactSeriesP (labels j) D g j (Y j)) ∧
        locals ∧ contacts ∧ vac (j+1) ∧ comp (j+1) ∧
        (mass (j+1) < ⊤ → rows (j+1)) := by
  obtain ⟨θk, Γk, N, κk, δk, hθk, hΓk, hN, hκk, hδk, hRatio⟩ :=
    selectedPositionTorusRun_kinetic_of_ordinaryComparison P
  obtain ⟨θc, Γc, κc, δc, hθc, hΓc, hκc, hδc, hContact⟩ :=
    selectedPositionOrdinaryTrack_contacts_of_neutralComparison P
  obtain ⟨θs, Γs, κs, hθs, hΓs, hκs, hComp⟩ :=
    selectedPositionOrdinaryTrack_contacts_and_comparison_succ_of_ordinaryComparison P
  obtain ⟨θv, Γv, δv, hθv, hΓv, hδv, hVac⟩ :=
    selectedPositionOrdinaryVacuum_succ_of_receivingComparison P
  obtain ⟨θm, Γm, κm, δm, hθm, hΓm, hκm, hδm, hRows⟩ :=
    selectedPositionOrdinaryTrack_receivingRows_succ_of_mass P
  let θ := θk + θc + θs + θv + θm
  let Γ := Γk + Γc + Γs + Γv + Γm
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hΓ : 1 ≤ Γ := by dsimp [Γ]; linarith
  refine ⟨θ, Γ, N, min κk (min κc (min κs κm)), min δk (min δc (min δv δm)), hθ, hΓ,
    hN, lt_min hκk (lt_min hκc (lt_min hκs hκm)), lt_min hδk (lt_min hδc (lt_min hδv hδm)), ?_⟩
  intro i g j base u v κ ρ η D c T R labels U Y mass vac comp rows locals contacts
    hg hκ hCap hρ hη hη' hDirs hNeutral hz hRowsj hVacj hCmpj hMass
  have hρpos : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρ
  have reserve {G : ℝ} (hle : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num)).trans hρ
  have hBudget {t : ℝ} (ht : 0 < t) (hle : t ≤ θ) : mass j ≤ ENNReal.ofReal (1/(8*t)) :=
    hMass.trans (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr))))
  have hHalf : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hDirsj := nativePositionTrackLabels_directions_length_le_two base hDirs j
  have hKin := hRatio i g j (hg.trans_le (by simp)) hHalf κ ρ hκ (hCap.trans (by simp))
    (reserve (by dsimp [Γ]; linarith)) (labels j) (U j) (Y j) hDirsj
    (by simpa only [rows, nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, Nat.zero_add,
      nativePositionTorusTrackRow] using hRowsj) hVacj hCmpj
    (hBudget hθk (by dsimp [θ]; linarith))
  have hz' := hKin.2.2 η hη
    (hMass.trans (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_min le_rfl
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by dsimp [θ]; linarith))))))
  have hzSmall : ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 := hz'.trans hη'
  have hLC := hContact i g j base u v (hg.trans_le (by simp)) hz hzSmall κ ρ hκ
    (hCap.trans (by simp)) (reserve (by dsimp [Γ]; linarith)) hDirs hNeutral hRowsj hVacj hCmpj
    (hBudget hθc (by dsimp [θ]; linarith))
  have hLog := hVac i g j (hg.trans_le (by simp)) hHalf κ ρ hκ.le
    (by have hh := reserve (by dsimp [Γ]; linarith : Γv ≤ Γ); linarith [Real.sqrt_nonneg Γv])
    (labels j) (U j) (Y j) (hDirsj 0)
    (by simpa only [rows, nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, Nat.zero_add,
      nativePositionTorusTrackRow] using hRowsj) hVacj hCmpj
    (hBudget hθv (by dsimp [θ]; linarith))
  have hζ : nativeDivisor D g (j+1) ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    rw [nativeDivisor_eq_one_add_stepRatio, add_sub_cancel_left]
    exact hzSmall.trans_lt (by norm_num)
  have hB := hBudget hθs (by dsimp [θ]; linarith : θs ≤ θ)
  have hSmall : (mass j).toReal < 1/(4*θs) :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hB).trans_lt
      (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hCmp' := (hComp i g 1 j base u v hDirs hHalf hζ
    ((nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz).trans (by norm_num))
    ((nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) hzSmall).trans (by norm_num))
    κ ρ hκ (hCap.trans (by simp)) (reserve (by dsimp [Γ]; linarith))
    (hB.trans_lt ENNReal.ofReal_lt_top) hSmall hCmpj).2 hLC.2
  refine ⟨hz', hKin.2.1, hLC.1, hLC.2, hLog.mono (fun _ h => h.2.2), hCmp', ?_⟩
  intro hMass'
  have price (k : ℕ) (hCmpk : comp k) (ε : ℝ≥0∞) (hε : 0 < ε) :=
    nativeJetFamilyMassAt_price_eventually_le_of_comparison ((labels k).degree 0) ((labels k).even 0)
      (fun l => ⟨.inl ⟨0, (labels k).positive 0 l⟩⟩) ((labels k).directions 0) T κ ρ ρ (R k)
      hκ.le hρpos.le le_rfl (fun L => U k L 0) (Y k 0) hCmpk ε hε
  let ε := ENNReal.ofReal (1/(8*θm))
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
  have hMassT : ∀ᶠ L : ℝ in atTop,
      nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ ρ (R j) (R j)
        ((labels j).directions 0) (U j L 0) ≤ ENNReal.ofReal (1/(2*θm)) ∧
      nativeJetFamilyMassAt ((labels (j+1)).degree 0) (T L) κ ρ (R (j+1)) (R (j+1))
        ((labels (j+1)).directions 0) (U (j+1) L 0) < ⊤ := by
    filter_upwards [price j hCmpj ε hε, price (j+1) hCmp' 1 (by simp)] with L hL hL'
    refine ⟨hL.trans ?_, hL'.trans_lt (ENNReal.add_lt_top.2 ⟨hMass', ENNReal.one_lt_top⟩)⟩
    refine (add_le_add (hBudget hθm (by dsimp [θ]; linarith)) le_rfl).trans ?_
    dsimp [ε]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show 1/(8*θm) + 1/(8*θm) = 1/(4*θm) by field_simp; ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hStep := hRows i g j base u (hg.trans_le (by simp)) hHalf hDirs κ ρ hκ
    (hCap.trans (by simp)) (reserve (by dsimp [Γ]; linarith)) hMassT hLog
    (by simpa only [rows, nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, Nat.zero_add,
      nativePositionTorusTrackRow] using hRowsj)
  simpa only [rows, nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, Nat.zero_add,
    nativePositionTorusTrackRow] using hStep

end TiltedIsing.Impl.Reference.Packet7R1
