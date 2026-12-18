-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardRestoredSharedTrack
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingMask
import all TiltedIsing.Impl.RG.DensityTransferNativeMovingStep
import all TiltedIsing.Impl.RG.DensityWardSampledSingletonMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import Mathlib.Tactic

/-! # The actual singleton read on the shared restored rows -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open Filter MeasureTheory Metric TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open TiltedIsing.Impl.Grassmann TwoBlock FiniteWindow FiniteWindow.TwoRun
open scoped ENNReal Topology

/-- On the shared restored track, the seed singleton read propagates on
every receiving mask under the ordinary activity and finite-mass bounds.
All transfers use the same occurrence labels and coefficient measures. -/
theorem selectedWardRestoredSharedTrack_read_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (κ ρ : ℝ) (ordinary marked : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (u : ℝ → NativePositionWords ordinary.2) (x : ℝ → NativePositionWords marked.2),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      let labels j := (wardRestoredSharedLabels ordinary marked j).2
      let U := wardRestoredSharedTorusTrack ordinary marked D g u x
      let Q L := nativeReceivingLowModeProjection c L
      let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
      let A L n := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n))
      let X j L := nativePositionTorusTrackTarget D g 1 0 j L 0
      let mass j L m := nativeJetFamilyMassAt ((labels j).degree m) (T L) κ ρ (R j) (R j)
        ((labels j).directions m) (U j L m)
      let read j := ∀ᶠ L in atTop, ∀ (hL : 0 < L) (n : ℤ × ℤ) v,
        HasSum (fun l => (basis _).coord v (Q L j (finiteWindowTransferWord ⟨D,L,hL,0⟩
          ((labels j).colors 1 l) ((labels j).directions 1 l) (fun _ => n) (U j L 1 l))))
          ((basis _).coord v (Q L j (A L n j).1))
      ‖g‖ < d → 0 < κ → κ ≤ κ₀ → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      (∀ j m l k, ((labels j).directions m l k).length ≤ 2) →
      (∀ j, ∀ᶠ L in atTop, mass j L 0 ≤ ENNReal.ofReal (1/(2*θ)) ∧ mass j L 1 < ⊤) →
      (∀ j, ∀ᶠ L in atTop, ∀ hL : 0 < L, ∀ v,
        HasSum (fun l => (basis _).coord v (Q L j (finiteWindowTransferWord ⟨D,L,hL,0⟩
          ((labels j).colors 0 l) ((labels j).directions 0 l) Fin.elim0 (U j L 0 l))))
          ((basis _).coord v (Q L j (X j L)))) →
      (∀ j, ∀ᶠ L in atTop,
        (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
        (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
          (substitute (X j L)) n)‖)) →
      read 0 → ∀ j, read j := by
  obtain ⟨θ, Γ, κ₀, d₀, hθ, hΓ, hκ₀, hd₀, hRead⟩ :=
    selectedNativeTransferShell_maskedHasSum_of_activity P
  obtain ⟨d₁, hd₁, hSym⟩ := selectedWardSampledSingletons_even_and_translate P
  refine ⟨θ, Γ, κ₀, min d₀ d₁, hθ, hΓ, hκ₀, lt_min hd₀ hd₁, ?_⟩
  intro i g w κ ρ ordinary marked u x D c T R labels U Q a A X mass read
    hg hκ hκcap hρ hρΓ hz hDirs hMass hOrd hLog hSeed j
  induction j with
  | zero => exact hSeed
  | succ j ih =>
    have hSide : ∀ᶠ L in atTop, 1 ≤ T L :=
      ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr tendsto_id).eventually_ge_atTop 1
    filter_upwards [ih, hMass j, hMass (j+1), hOrd j, hLog j, hSide,
      hSym i g (mem_ball_zero_iff.mpr (hg.trans_le (min_le_right ..))) w] with L hPrev hM hM' hO hV hSideL hSymL
    intro hL n v
    have hT : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) hL
    have hR : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two _)
    have hR' : R (j+1) = R j/2 := by
      dsimp only [R]
      rw [pow_succ, mul_inv_rev]
      ring
    let : Fact (0 < T L) := ⟨hT⟩
    let : Fact (0 < R j*T L) := ⟨mul_pos hR hT⟩
    let : Fact (0 < R j/2*T L) := ⟨mul_pos (half_pos hR) hT⟩
    let window : Window := ⟨D,L,hL,0⟩
    let out := nativePositionShellWordLabels (labels j) nativePositionLocalWordLabels
    let raw := nativePositionShellRowsT_withContacts (labels j) D g j L (U j L)
    let next : ∀ l, VectorMeasure ((Fin (out.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ := U (j+1) L 1
    have hNext : next = raw 1 := by
      dsimp only [next, U, wardRestoredSharedTorusTrack]
      rw [dite_eq_left hT]
      rfl
    have hOut : nativeJetFamilyMass (out.degree 1) (T L) κ ρ (R j/2) (R j/2)
        (out.directions 1) (raw 1) < ⊤ := by
      have hCmp := hM'.2
      change nativeJetFamilyMassAt (out.degree 1) (T L) κ ρ (R (j+1)) (R (j+1))
        (out.directions 1) next < ⊤ at hCmp
      rwa [hR', hNext, nativeJetFamilyMassAt, dite_eq_left (mul_pos (half_pos hR) hT)] at hCmp
    have hFin (m : Fin 2) : nativeJetFamilyMass ((labels j).degree m) (T L) κ ρ
        (R j) (R j) ((labels j).directions m) (U j L m) < ⊤ := by
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · simpa only [mass, nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)] using
          hM.1.trans_lt ENNReal.ofReal_lt_top
      · simpa only [mass, nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)] using hM.2
    have hSpatial m l := lintegral_torusSteinerWeight_lt_top_of_familyMass ((labels j).degree m)
      (T L) κ ρ (R j) hρ hR ((labels j).directions m) (U j L m) (hFin m) l
    let A₀ := (24/25 : ℝ)*ρ
    let a₀ := ρ/2
    let div (m : Fin 2) : ℂ := if m = 0 then 1 else (nativeDivisor D g j)⁻¹
    have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
    have hInput m := nativePosition_scaledInputFamilyMass_le_of_degreeReserve ((labels j).degree m)
      ((labels j).even m) ((labels j).directions m) (T L) κ (R j) A₀ ρ hA₀.le (div m)
      (movingStep_inputReserve D g j (hz j) ρ hρ m) (U j L m)
    have hAct : ENNReal.ofReal θ * mass j L 0 ≤ 1/2 := by
      refine (mul_le_mul' le_rfl hM.1).trans ?_
      rw [← ENNReal.ofReal_mul hθ.le]
      have hθ' : θ*(1/(2*θ)) = 1/2 := by field_simp
      rw [hθ', ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp
    have hE : nativeJetFamilyMass ((labels j).degree 0) (T L) κ ρ (R j) (R j)
        ((labels j).directions 0) (U j L 0) = mass j L 0 := by
      simp only [mass, nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)]
    have hReserve : a₀ + A₀/4 ≤ A₀ := by dsimp [a₀, A₀]; linarith
    have hGram : Γ ≤ (A₀/4)^2 := by
      rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [A₀]; linarith) 2
    have hDegree : a₀ + 4*Real.sqrt Γ ≤ A₀ := by dsimp [a₀,A₀]; linarith
    let Y m l := finiteWindowTransferWord window ((labels j).colors m l)
      ((labels j).directions m l) (fun _ => n) (U j L m l)
    let X' := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j)
      (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g j L)
    have hX : X j L = X' := by simp only [X, X', c, nativePositionTorusTrackTarget, ite_true, Nat.zero_add]
    have hCore (m : Fin 2) z : HasSum (fun l => (basis _).coord z (Q L j (Y m l)))
        ((basis _).coord z (Q L j (if m = 0 then X' else (A L n j).1))) := by
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · rw [if_pos rfl, ← hX]
        refine (hO hL z).congr_fun fun l => ?_
        change (basis _).coord z (Q L j (finiteWindowTransferWord window ((labels j).colors 0 l)
          ((labels j).directions 0 l) (fun _ => n) (U j L 0 l))) = _
        exact congrArg (fun q : Fin 0 → ℤ × ℤ => (basis _).coord z
          (Q L j (finiteWindowTransferWord window ((labels j).colors 0 l)
            ((labels j).directions 0 l) q (U j L 0 l)))) (Subsingleton.elim _ _)
      · exact hPrev hL n z
    have hVLog : Summable (fun t => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance
        D g L j) (substitute X') t)‖) := by
      rw [← hX]
      exact hV.2.2
    have hSymAt := hSymL j n
    have hResult := hRead i g j (hg.trans_le (min_le_left ..)) ((hz j).trans (by norm_num))
      L hL κ ρ a₀ A₀ hκ hκcap hρ (half_pos hρ) hA₀ hReserve hGram hDegree
      (labels j) (U j L) (hDirs j) n (A L n j).1 hSymAt.2.1 hSideL hSymAt.2.2
      (fun l z h => finiteWindowTransferWord_coord_eq_zero_of_not_all_phi window _ _ _ _ z h)
      hCore hV.1 hV.2.1 hVLog hOut hSpatial (fun m => (hInput m).trans_lt (hFin m))
      ((mul_le_mul' le_rfl ((hInput 0).trans_eq hE)).trans hAct) v
    have hStep : nativeReceivingTransfer D g L j (A L n j).1 = (A L n (j+1)).1 := by
      rw [wardAbsorbedMarks_left_eq_nativeReceivingEvolution D g L w w (a n) (a (-n)) (j+1)]
      rw [sourceRemainderEvolution, ite_eq_left (Nat.zero_le j), LinearMap.comp_apply,
        ← wardAbsorbedMarks_left_eq_nativeReceivingEvolution D g L w w (a n) (a (-n)) j]
    rw [hStep] at hResult
    change HasSum (fun l => (basis _).coord v (Q L (j+1) (finiteWindowTransferWord window
      (out.colors 1 l) (out.directions 1 l) (fun _ => n) (next l))))
      ((basis _).coord v (Q L (j+1) (A L n (j+1)).1))
    rw [hNext]
    exact hResult

end TiltedIsing.Impl.RG.Weak51.WardMerger
