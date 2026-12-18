-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryTrackReadout
public import TiltedIsing.Impl.RG.WardVacuumLogFromRows
public import TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.PositionOrdinaryFiniteRowsStep
import TiltedIsing.Impl.Reference.PositionTorusRunGuards
import TiltedIsing.Impl.Reference.ReceivingScalar
import Mathlib.Tactic

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The ordinary reconstruction and the nonzero vacua propagate
together at a single period through every active depth with small
ordinary activity. This allows the depth to grow with that period. -/
theorem selectedWardOrdinaryTrack_reconstruct_of_prefixMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (L κ ρ : ℝ) (N : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (u : ℝ → NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T := c/2*L
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      let Q := packet7C3Parameters D
      let X (j : ℕ) := nativePositionTorusTrackTarget D g 1 0 j L 0
      let U := nativePositionTorusTrack base D g 0 u
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let masked (j : ℕ) := ∀ (hT : 0 < T) (read : Field D L →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L j
        (∀ Z, read (mask Z) = read Z) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 (U j L) l))
          (read (mask (X j)))
      ‖g‖ < d → 0 < L → 1 ≤ T → 0 < κ → κ ≤ κ₀ → 20*Real.sqrt Γ ≤ ρ →
      (∀ j < N, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ j ≤ N, ENNReal.ofReal θ * nativeJetFamilyMassAt ((labels j).degree 0)
        T κ ρ (R j) (R j) ((labels j).directions 0) (U j L 0) ≤ (2 : ℝ≥0∞)⁻¹) →
      (∀ᶠ K : ℤ in atTop,
        scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L K) ≠ 0) →
      masked 0 →
      ∀ j ≤ N, masked j ∧ (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
        scalarPart (substitute (X j)) = 0 := by
  obtain ⟨θr, Γr, κ₀, d, hθr, hΓr, hκ₀, hd, hRows⟩ :=
    selectedPositionOrdinaryRows_succ_of_finiteMass P
  obtain ⟨Γv, θv, hΓv, hθv, hLog⟩ := selectedWardVacuumLog_of_maskedOrdinaryRows P
  let θ := max θr θv
  let Γ := max Γr Γv
  have hθ : 0 < θ := hθr.trans_le (le_max_left _ _)
  have hΓ : 1 ≤ Γ := hΓr.trans (le_max_left _ _)
  refine ⟨θ, Γ, κ₀, d, hθ, hΓ, hκ₀, hd, ?_⟩
  intro i g L κ ρ N base u D c T R Q X U labels masked hg hL hSide hκ hcap
    hρΓ hRatio hBase hMass hUV hSeed
  have hρr : 20*Real.sqrt Γr ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) (by norm_num)).trans hρΓ
  have hρv : 16*Real.sqrt Γv ≤ ρ := calc
    _ ≤ 20*Real.sqrt Γv := by gcongr <;> norm_num
    _ ≤ 20*Real.sqrt Γ :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) (by norm_num)
    _ ≤ _ := hρΓ
  have hρ : 0 < ρ := (by positivity [Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ)] :
    0 < 20*Real.sqrt Γ).trans_le hρΓ
  have hT : 0 < T := zero_lt_one.trans_le hSide
  have hR (j : ℕ) : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two _)
  have hRT (j : ℕ) : 0 < R j*T := mul_pos (hR j) hT
  letI : Fact (0 < T) := ⟨hT⟩
  letI (j : ℕ) : Fact (0 < R j*T) := ⟨hRT j⟩
  let mass (j : ℕ) := nativeJetFamilyMass ((labels j).degree 0) T κ ρ (R j) (R j)
    ((labels j).directions 0) (U j L 0)
  have hSmall (j : ℕ) (hj : j ≤ N) : ENNReal.ofReal θ * mass j ≤ (2 : ℝ≥0∞)⁻¹ := by
    simpa only [nativeJetFamilyMassAt, dite_eq_left (hRT j)] using hMass j hj
  have hFin (j : ℕ) (hj : j ≤ N) : mass j < ⊤ := by
    by_contra! h
    have hh := hSmall j hj
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at hh
    exact (not_le_of_gt (ENNReal.inv_lt_top.mpr (by norm_num))) hh
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase
  have hScalar (j : ℕ) (hV : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
      scalarPart (substitute (X j)) = 0 := by
    simpa only [X, nativePositionTorusTrackTarget, ite_true, Nat.zero_add] using
      scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hV
  intro j hj
  induction j with
  | zero =>
    have hV (k : ℕ) (hk : k < 0) : nativeReceivingVacuum D g L k ≠ 0 :=
      (Nat.not_lt_zero _ hk).elim
    exact ⟨hSeed, hV, hScalar 0 hV⟩
  | succ j ih =>
    have hjN : j < N := Nat.lt_of_succ_le hj
    obtain ⟨hOld, hVac, _⟩ := ih hjN.le
    have hRead : ∀ read : Field D L →ₗ[ℂ] ℂ,
        (∀ Z, read (nativeReceivingLowModeProjection c L j Z) = read Z) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 (U j L) l))
          (read (nativeReceivingLowModeProjection c L j (X j))) := hOld hT
    obtain ⟨hVari, hSum, hCoords⟩ := wardOrdinaryRows_rootedReadout_of_mass (labels j)
      D L (R j) κ ρ j (hR j) hκ.le hρ (U j L) (X j) (hDirs j 0) (hFin j hjN.le) hRead
    letI (l : (nativePositionTrackLabels base j).1 0) :
        IsFiniteMeasure (U j L 0 l).variation := hVari l
    have hSmallV : ENNReal.ofReal θv *
        (∑' l, ordinaryJetMass T κ ρ (R j) (R j) ((labels j).directions 0 l) (U j L 0 l)) ≤
        (2 : ℝ≥0∞)⁻¹ := by
      simpa only [mass, nativeJetFamilyMass, nativeJetMass_zeroSources] using
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right θr θv)) le_rfl).trans
          (hSmall j hjN.le)
    have hLogAt := hLog i g j (L := L) hL (hRatio j hjN) κ ρ hκ.le hρv
      (I := (nativePositionTrackLabels base j).1 0)
      ((labels j).degree 0) ((labels j).positive 0) ((labels j).even 0) ((labels j).colors 0)
      ((labels j).directions 0) (hDirs j 0) (U j L 0) hSmallV hSum
    have hLogJ := (hLogAt (by
      simpa only [X, nativePositionTorusTrackTarget, ite_true, Nat.zero_add] using hCoords)).1
    have hNewVac := nativeReceivingVacuum_ne_zero_succ_of_vacuumLog D g L j hUV hVac hLogJ
    have hNextR : R (j+1) = R j/2 := by dsimp [R]; rw [pow_succ, mul_inv_rev]; ring
    letI : Fact (0 < (R j/2)*T) := ⟨mul_pos (half_pos (hR j)) hT⟩
    have hStep : U (j+1) L = nativePositionShellRowsT_withContacts (labels j) D g j L (U j L) := by
      let shell (k : ℕ) :=
        haveI : Fact (0 < ((2 : ℝ)^k)⁻¹*T) := ⟨hRT k⟩
        nativePositionShellRowsT_withContacts (labels j) D g k L (U j L)
      have h0 : U (j+1) L = shell (0+j) := by
        change nativePositionTorusTrackShell base D g 0 j L (U j L) = _
        unfold nativePositionTorusTrackShell
        exact dite_eq_left hT
      simpa only [Nat.zero_add] using h0
    have hOutgoing := hFin (j+1) hj
    simp only [mass, hNextR, hStep] at hOutgoing
    refine ⟨?_, hNewVac, hScalar (j+1) hNewVac⟩
    intro hT' read mask hInvariant
    have hSmallR := (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θr θv)) le_rfl).trans
      (hSmall j hjN.le)
    have hRowsJ := hRows i g j L hg (hRatio j hjN) hL hSide κ ρ hκ hcap hρr
      (I := (nativePositionTrackLabels base j).1) (labels j) (U j L) (hDirs j)
      hSmallR hOutgoing hUV hNewVac hLogJ
    have H := hRowsJ (by
      simpa only [nativePositionTorusTrackRow, X, nativePositionTorusTrackTarget, ite_true,
        Nat.zero_add] using hRead) read hInvariant
    simp only [nativePositionTorusTrackRow, hStep, mask, X, nativePositionTorusTrackTarget,
      ite_true, Nat.zero_add, nativePositionTrackLabels]
    exact H

end TiltedIsing.Impl.RG.Weak51.WardMerger
