-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackSectorComparison
public import TiltedIsing.Impl.Reference.PositionOrdinaryReceivingStep
import TiltedIsing.Impl.Reference.PositionOrdinaryVacuumStep
import TiltedIsing.Impl.Reference.PositionOrdinaryRatioRun
import TiltedIsing.Impl.Reference.PositionKineticPriceUniform
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # The ordinary receiving induction with the contact identification exposed -/

public section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
  GMT20Parameters TwoBlock

/-- In the ordinary receiving induction the kinetic test fixes the new
ratio before the contact identification is used. Plane budgets are needed
only through the prefix whose ratios have already been established. -/
theorem selectedPositionOrdinaryTrack_prefix_of_seed_mass_and_contacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2) (κ ρ : ℝ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let U := nativePositionTorusTrack base D g 0 u
      let Y := nativePositionPlaneTrack base D g w 0 v
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      let mass j := nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
        ((labels j).directions 0) (Y j 0)
      let guard j := ∀ k ≤ j, ‖nativeStepRatio D g k‖ ≤ 1/201
      let vac j := ∀ᶠ L : ℝ in atTop, ∀ k < j, nativeReceivingVacuum D g L k ≠ 0
      let comp j := Tendsto (fun L => nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ ρ
        (R j) (R j) ((labels j).directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0)
      let rows j := ∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L j
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 (U j L) l))
          (read (mask (nativePositionTorusTrackTarget D g w 0 j L 0)))
      ‖g‖ < δ → 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      rows 0 → comp 0 →
      (∀ j, guard j → mass j ≤ ENNReal.ofReal (min (1/(8*θ))
        (min 1 ((ρ * Real.sqrt (1/2))^2 * (1/201) / (72 * (N + 8 * θ + 1)))))) →
      (∀ j, guard (j+1) → rows j → comp j → vac (j+1) →
        ∀ lab : NativePositionLocalLabel 0,
          nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
            nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1))
            (Y j) 0 lab - nativePositionKineticContacts D g (j+1) 0 lab =
            nativePositionPrescribedContacts D g w (j+1) 0 lab) →
      ∀ j, guard j ∧ rows j ∧ comp j ∧ vac j := by
  obtain ⟨θr, Γr, N, κr, dr, hθr, hΓr, hN, hκr, hdr, hRatio⟩ :=
    selectedPositionTorusRun_kinetic_of_ordinaryComparison P
  obtain ⟨θv, Γv, dv, hθv, hΓv, hdv, hVac⟩ :=
    selectedPositionOrdinaryVacuum_succ_of_receivingComparison P
  obtain ⟨θc, Γc, κc, hθc, hΓc, hκc, hComp⟩ :=
    selectedPositionOrdinaryTrack_contacts_and_comparison_succ_of_ordinaryComparison P
  obtain ⟨θm, Γm, κm, dm, hθm, hΓm, hκm, hdm, hRows⟩ :=
    selectedPositionOrdinaryTrack_receivingRows_succ_of_mass P
  obtain ⟨du, C, hdu, hC, hUV⟩ := selectedNativeUV_kinetic_le P
  let θ := max θr (max θv (max θc θm))
  let Γ := max Γr (max Γv (max Γc Γm))
  let cap := min κr (min κc κm)
  let d := min dr (min dv (min dm (min du ((1/201)/C))))
  have hθ : 0 < θ := lt_max_of_lt_left hθr
  have hΓ : 1 ≤ Γ := hΓr.trans (le_max_left _ _)
  have hcap : 0 < cap := lt_min hκr (lt_min hκc hκm)
  have hd : 0 < d := lt_min hdr (lt_min hdv (lt_min hdm (lt_min hdu (by positivity))))
  refine ⟨θ, Γ, N, cap, d, hθ, hΓ, hN, hcap, hd, ?_⟩
  intro i g w base u v κ ρ D c T U Y labels R mass guard vac comp rows hg hκ hk hρ hDirs hSeed hSeedCmp
    hMass hContact j
  have hρG (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hρpos : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hActivity {j : ℕ} (hj : guard j) :
      mass j ≤ ENNReal.ofReal (1/(8*θ)) := (hMass j hj).trans
    (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hSub (t : ℝ) (ht : 0 < t) (htθ : t ≤ θ) :
      1/(8*θ) ≤ 1/(8*t) := one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hz₀ : ‖nativeStepRatio D g 0‖ ≤ 1/201 := by
    have hdu' : d ≤ du :=
      min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
    have hdSmall : d ≤ (1/201)/C :=
      min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
    have hgUV := hg.trans_le hdu'
    have hgSmall := hg.trans_le hdSmall
    exact (hUV i g hgUV).1.trans (by
      rw [mul_comm]
      exact ((lt_div_iff₀ hC).mp hgSmall).le)
  induction j with
  | zero =>
    exact ⟨fun k hk => by simpa only [Nat.eq_zero_of_le_zero hk] using hz₀, hSeed, hSeedCmp,
      Eventually.of_forall fun _ _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ j ih =>
    obtain ⟨hj, hRowsj, hCmpj, hVacj⟩ := ih
    have hz : ‖nativeStepRatio D g j‖ ≤ 1/2 := (hj j le_rfl).trans (by norm_num)
    have hDirsj := nativePositionTrackLabels_directions_length_le_two base hDirs j
    have hθr' : θr ≤ θ := le_max_left _ _
    have hθv' : θv ≤ θ := (le_max_left _ _).trans (le_max_right _ _)
    have hθc' : θc ≤ θ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hθm' : θm ≤ θ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hVr := hRatio i g j (hg.trans_le (min_le_left _ _)) hz κ ρ hκ (hk.trans (min_le_left _ _))
      (hρG Γr (le_max_left _ _)) (labels j) (U j) (Y j) hDirsj
      (by simpa only [rows, nativePositionTorusTrackTarget, if_pos rfl, if_true, Nat.zero_add,
        nativePositionTorusTrackRow] using hRowsj) hVacj hCmpj
      ((hActivity hj).trans (ENNReal.ofReal_le_ofReal (hSub θr hθr hθr')))
    have hη := hVr.2.2 (1/201) (by norm_num) ((hMass j hj).trans (ENNReal.ofReal_le_ofReal
      ((min_le_right _ _).trans (min_le_min le_rfl (div_le_div_of_nonneg_left
        (by positivity) (by positivity) (by gcongr))))))
    have hj' : guard (j+1) := fun k hk => (Nat.lt_or_eq_of_le hk).elim (fun h => hj k (by omega))
      (fun h => h ▸ hη)
    have hLog := hVac i g j (hg.trans_le (min_le_of_right_le (min_le_left _ _))) hz κ ρ hκ.le
      (by have hh := hρG Γv ((le_max_left _ _).trans (le_max_right _ _)); linarith [Real.sqrt_nonneg Γv])
      (labels j) (U j) (Y j) (hDirsj 0)
      (by simpa only [rows, nativePositionTorusTrackTarget, if_pos rfl, if_true, Nat.zero_add,
        nativePositionTorusTrackRow] using hRowsj) hVacj hCmpj
      ((hActivity hj).trans (ENNReal.ofReal_le_ofReal (hSub θv hθv hθv')))
    have hVac' : vac (j+1) := hLog.mono fun _ h => h.2.2
    have hDiv (k : ℕ) (hk : k ≤ j+1) : ‖(nativeDivisor D g k)⁻¹‖ ≤ 17/16 := by
      rw [nativeDivisor_eq_one_add_stepRatio]
      exact norm_inv_one_add_le_of_small ((hj' k hk).trans (by norm_num))
    have hDiv' : nativeDivisor D g (j+1) ≠ 0 := by
      rw [nativeDivisor_eq_one_add_stepRatio]
      apply ne_zero_of_norm_sub_one_lt_one
      rw [add_sub_cancel_left]
      exact hη.trans_lt (by norm_num)
    have hM (k : ℕ) (hk : guard k) : mass k < ⊤ :=
      (hActivity hk).trans_lt ENNReal.ofReal_lt_top
    have hActivity' : (mass j).toReal < 1/(4*θc) :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) ((hActivity hj).trans
        (ENNReal.ofReal_le_ofReal (hSub θc hθc hθc')))).trans_lt
        (one_div_lt_one_div_of_lt (by positivity) (by linarith))
    have hCmp' := (hComp i g w j base u v hDirs hz hDiv' (hDiv j (by omega)) (hDiv (j+1) le_rfl)
      κ ρ hκ (hk.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hρG Γc ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      (hM j hj) hActivity' hCmpj).2 (hContact j hj' hRowsj hCmpj hVac')
    have hPrices (k : ℕ) (hCompk : comp k) (ε : ℝ≥0∞) (hε : 0 < ε) :=
      nativeJetFamilyMassAt_price_eventually_le_of_comparison ((labels k).degree 0) ((labels k).even 0)
        (fun l => ⟨.inl ⟨0, (labels k).positive 0 l⟩⟩) ((labels k).directions 0) T κ ρ ρ (R k)
        hκ.le hρpos.le le_rfl (fun L => U k L 0) (Y k 0) hCompk ε hε
    let e := ENNReal.ofReal (1/(8*θm))
    have he : 0 < e := ENNReal.ofReal_pos.mpr (by positivity)
    have hBudget : ∀ᶠ L : ℝ in atTop,
        nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ ρ (R j) (R j)
          ((labels j).directions 0) (U j L 0) ≤ ENNReal.ofReal (1/(2*θm)) ∧
        nativeJetFamilyMassAt ((labels (j+1)).degree 0) (T L) κ ρ (R (j+1)) (R (j+1))
          ((labels (j+1)).directions 0) (U (j+1) L 0) < ⊤ := by
      filter_upwards [hPrices j hCmpj e he, hPrices (j+1) hCmp' 1 (by simp)] with L hL hL'
      refine ⟨hL.trans ?_, hL'.trans_lt (ENNReal.add_lt_top.2 ⟨hM (j+1) hj', ENNReal.one_lt_top⟩)⟩
      refine (add_le_add ((hActivity hj).trans (ENNReal.ofReal_le_ofReal (hSub θm hθm hθm'))) (le_refl e)).trans ?_
      dsimp [e]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        have hh : 1/(8*θm) + 1/(8*θm) = 1/(4*θm) := by field_simp; ring
        rw [hh]
        exact one_div_le_one_div_of_le (by positivity) (by linarith))
    have hdRows : d ≤ dm := min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
    have hStep := hRows i g j base u (hg.trans_le hdRows) hz hDirs κ ρ hκ
      (hk.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hρG Γm ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      hBudget hLog (by simpa only [rows, nativePositionTorusTrackTarget, if_pos rfl, if_true, Nat.zero_add] using hRowsj)
    refine ⟨hj', ?_, hCmp', hVac'⟩
    simpa only [rows, nativePositionTorusTrackTarget, if_pos rfl, if_true, Nat.zero_add] using hStep

end TiltedIsing.Impl.Reference.Packet7R1
