-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedEnvelopeCaps
public import TiltedIsing.Impl.RG.AtomicCovarianceOn
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

/-! # Packed running-source discs on the stopped native trace -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open scoped ENNReal NNReal

/-- Shrinking the radius of a positive-source series reduces its allowance
to any prescribed positive value. Pack the analytic radii at this reduced
radius. The ordinary Wick budget uses the zeroth coefficient. -/
theorem packet8RouteB_packedRunningDisc_at_allowance
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    {T : Packet8NativeTrajectoryAt hb hx w d} {C : JetFlowConstants}
    (h : Packet8SelectedRunningDisc T C) {B₀ : ℝ} (hB₀ : 0 < B₀) :
    ∃ (R : ℝ) (r : Finset CoefficientRgEdge → ℝ≥0),
      P8RunningDisc T C.κ C.ρ R B₀ r ∧ (∀ E, (E.card : ℝ) * (r E : ℝ) ≤ R / 2) ∧
      ∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
        (T.runningSourceInput j E) C.ρ (infraredScale T.native.shell j)
        (T.prescription.normalization j) (r E) := by
  obtain ⟨R, B, r, ⟨hR, hB, hMarked, hr, hRows⟩, hWick⟩ := h
  let θ := min 1 (B₀ / B)
  have hθ : 0 < θ := lt_min zero_lt_one (div_pos hB₀ hB)
  have hθ₁ : θ ≤ 1 := min_le_left _ _
  have hθB : θ * B ≤ B₀ := (le_div_iff₀ hB).mp (min_le_right _ _)
  let R' := θ * R
  have hR' : 0 < R' := mul_pos hθ hR
  let s (E : Finset CoefficientRgEdge) : ℝ≥0 :=
    ⟨R' / (2 * ((E.card : ℝ) + 1)), by positivity⟩
  let r' (E : Finset CoefficientRgEdge) := min (r E) (s E)
  have hs (E : Finset CoefficientRgEdge) : 0 < s E := div_pos hR' (by positivity)
  have hr' (E : Finset CoefficientRgEdge) : 0 < r' E := lt_min (hr E) (hs E)
  refine ⟨R', r', ⟨hR', hB₀, hMarked, hr', ?_⟩, ?_, ?_⟩
  · intro j
    constructor
    · intro E n α x
      obtain ⟨p, hp⟩ := (hRows j).1 E n α x
      exact ⟨p, hp.mono (by exact_mod_cast hr' E) (by
        exact_mod_cast (min_le_left (r E) (s E)))⟩
    · intro m hm e
      obtain ⟨hSum, hBound⟩ := (hRows j).2 hm e
      refine ⟨hSum, ?_⟩
      calc
        _ = θ ^ m * ((∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * R ^ m) := by
          dsimp only [R']
          rw [mul_pow]
          ring
        _ ≤ θ ^ m * ((7 / 6 : ℝ)^j * B) :=
          mul_le_mul_of_nonneg_left hBound (pow_nonneg hθ.le _)
        _ ≤ θ * ((7 / 6 : ℝ)^j * B) :=
          mul_le_mul_of_nonneg_right
            (by simpa only [pow_one] using pow_le_pow_of_le_one hθ.le hθ₁ (Nat.pos_of_ne_zero hm))
            (by positivity)
        _ = (7 / 6 : ℝ)^j * (θ * B) := by ring
        _ ≤ (7 / 6 : ℝ)^j * B₀ := mul_le_mul_of_nonneg_left hθB (by positivity)
  · intro E
    have hrs : (r' E : ℝ) ≤ (s E : ℝ) := by
      exact_mod_cast (min_le_right (r E) (s E))
    refine (mul_le_mul_of_nonneg_left hrs (by positivity)).trans ?_
    change (E.card : ℝ) * (R' / (2 * ((E.card : ℝ) + 1))) ≤ R' / 2
    have hCard : (E.card : ℝ) / ((E.card : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
    calc
      _ = R' / 2 * ((E.card : ℝ) / ((E.card : ℝ) + 1)) := by rw [div_mul_eq_div_div]; ring
      _ ≤ R' / 2 * 1 := mul_le_mul_of_nonneg_left hCard (by positivity)
      _ = R' / 2 := mul_one _
  · intro j E
    simpa only [SourceRGOrdinaryWickWordBudget, sourceRGOutgoingWickBasisMass,
      pow_zero] using hWick j E

/-- The selected disc admits a packed incarnation at the same causal prices. -/
theorem packet8RouteB_packedRunningDisc_of_selected
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    {T : Packet8NativeTrajectoryAt hb hx w d} {C : JetFlowConstants}
    (h : Packet8SelectedRunningDisc T C) :
    ∃ (R B : ℝ) (r : Finset CoefficientRgEdge → ℝ≥0),
      P8RunningDisc T C.κ C.ρ R B r ∧ (∀ E, (E.card : ℝ) * (r E : ℝ) ≤ R / 2) ∧
      ∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
        (T.runningSourceInput j E) C.ρ (infraredScale T.native.shell j)
        (T.prescription.normalization j) (r E) := by
  obtain ⟨R, r, hRun, hPack, hWick⟩ := packet8RouteB_packedRunningDisc_at_allowance h zero_lt_one
  exact ⟨R, 1, r, hRun, hPack, hWick⟩

/-- Retain the corrected endpoint and the packed disc at the causal prices
on the literal stopped trace. -/
theorem packet8RouteB_packedRunningDiscOn_of_selected
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hCorrected : Packet8AtomicCorrectedOn P)
    (h : Packet8SelectedCausalFlowCapsAlongWithRunningDisc P.hRun.selection) :
    ∃ (a c K₀ : P188.Pos) (σ : ℝ≥0) (C : JetFlowConstants) (B M K cPlanar Cp : ℝ),
      0 < σ ∧ 0 < B ∧ 0 < M ∧ 0 < K ∧ 0 < cPlanar ∧ 0 < Cp ∧
      50 * Real.sqrt cPlanar ≤ C.ρ ∧ Packet8AtomicEventuallyOn P (fun A _ =>
        let T := A.trajectory
        T.IsMatched ∧ P188.Corrected T a c K₀ σ ∧
        Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp ∧
        ∃ (R Bdisc : ℝ) (r : Finset CoefficientRgEdge → ℝ≥0),
          P8RunningDisc T C.κ C.ρ R Bdisc r ∧
          (∀ E, (E.card : ℝ) * (r E : ℝ) ≤ R / 2) ∧
          ∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
            (T.runningSourceInput j E) C.ρ (infraredScale T.native.shell j)
            (T.prescription.normalization j) (r E)) := by
  obtain ⟨a, c, K₀, σ, hσ, hCorrect⟩ := hCorrected
  obtain ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hρ, hFlow, hDisc⟩ := h
  obtain ⟨βc, hc⟩ := along_stopped P.hRun hCorrect
  obtain ⟨βg, hg⟩ := along_stopped P.hRun hFlow
  obtain ⟨βd, hd⟩ := along_stopped P.hRun hDisc
  let β₀' := max βc (max βg βd)
  refine ⟨a, c, K₀, σ, C, B, M, K, cPlanar, Cp, hσ, hB, hM, hK, hPlanar, hCp, hρ, ?_⟩
  filter_upwards [eventually_ge_atTop β₀'] with β₀ hβ₀
  intro _ β hβ hb x y hx
  obtain ⟨hm, hCaps⟩ := hg β₀ ((le_max_left ..).trans ((le_max_right ..).trans hβ₀)) β hβ hb x y hx
  exact ⟨hm, hc β₀ ((le_max_left ..).trans hβ₀) β hβ hb x y hx, hCaps,
    packet8RouteB_packedRunningDisc_of_selected
      (hd β₀ ((le_max_right ..).trans ((le_max_right ..).trans hβ₀)) β hβ hb x y hx)⟩

end TiltedIsing.Impl.RG.Weak51
