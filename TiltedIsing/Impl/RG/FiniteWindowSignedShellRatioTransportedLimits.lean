-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioAllPrefixViaUV
public import TiltedIsing.Impl.RG.FiniteWindowStagedReferenceTelescope
public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedGuards
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceChecklist
import TiltedIsing.Impl.RG.FiniteWindowStagedVacuaOnSelected
import TiltedIsing.Impl.RG.FiniteWindowStagedInitialOnSelected
import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDF
import Mathlib.Tactic

/-! # The transported finite-window shell limits at the selected charts

`packet9StagedTransportedShellLimits_of_cutoffSeed_allPrefixes` produces
`Packet9StagedTransportedShellLimits` (the clause `hShell` of the reference telescope,
`FiniteWindowStagedReferenceTelescope.lean`) at every selected chart and every coupling
of one small disc, from the named inputs below.  For the profiles
`J = packet9TransportedSourceR c (a i) k` the constant `k₁` is that of the plane-limit input (the
only input depending on the transported profile through `k`); every other input holds for all `J`
and all `k`.  Nothing here unfolds a `Packet9…` definition in a goal. -/

public section

open Filter Metric TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Height
open GMT20Parameters TwoBlock Packet7R1
open scoped Topology SchwartzMap ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun.PlaneContract

/-- On the selected member, one common coupling disc supplies the uniform ratio ball and
the cutoff and period passages at the same cutoff-free ratios. The UV-first limit at every shell uses
these data and the plane-shell limit on the same list of profiles. -/
theorem packet9SelectedRatioPassagesShellBallAndUV_of_allPrefixes
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) {σ : ℝ≥0} (hσ : 0 < σ)
    (hStrict : ∃ d > (0 : ℝ), ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ),
      |g| < d → ∀ j : ℕ, ∀ l : Fin (j + 1),
        ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) l‖ < 1 / 201)
    (hBall : ∀ i : Ws.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L → ∀ {n : ℕ}
        (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ)
    (hRatio : ∃ d > (0 : ℝ),
      ∃ Z : (Ws.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ,
        P267RatioCutoffPassage P d Z ∧ P267RatioPeriodPassage P d Z)
    (hGuards : ∃ d > (0 : ℝ), Packet9StagedSelectedGuards P d)
    (hCap : ∀ H : ℝ, 0 ≤ H → ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧
      ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ), |u| < d →
        ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
          Packet9StagedOrdinaryCap (packet7C3SelectedChart P i) u J H 0 (C * |u|)) :
    ∃ d > (0 : ℝ),
      ∃ Z : (Ws.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ,
        P267RatioCutoffPassage P d Z ∧ P267RatioPeriodPassage P d Z ∧
        (∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ), |u| < d →
          ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (u : ℂ) j‖ ≤ 1 / 201) ∧
        ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ), |u| < d →
          ∀ {m : ℕ} (hm : 0 < m) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : ℝ),
            Packet9FourierSupportedIn r J →
            let D := packet7C3SelectedChart P i
            (∀ j, ∃ δ C : ℝ, Packet9SignedShellUniformRatioBall D u J j δ C) ∧
              (Packet9PlaneShellLimits D u J → ∀ j : ℕ, ViaUVEventually
                (fun L h M => gmt20MixedDerivative
                  (shell ⟨D, L, h, M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
                (packet9PlaneShell D u J j)) := by
  classical
  obtain ⟨tUV, HUV, κUV, htUV, hκUV, hMain⟩ :=
    packet9SignedShell_viaUVEventually_of_cutoffSeed_allPrefixes P
  obtain ⟨tBall, HBall, κBall, htBall, hκBall, hMainBall⟩ :=
    packet9SignedShellUniformRatioBall_of_cutoffSeed_allPrefixes P
  let t := min tUV tBall
  have ht : 0 < t := lt_min htUV htBall
  let H₀ := max HUV HBall
  obtain ⟨d₁, hd₁, hStr⟩ := hStrict
  obtain ⟨d₂, hd₂, Z, hCut, hPer⟩ := hRatio
  obtain ⟨d₃, hd₃, hGrd⟩ := hGuards
  have hBall0 : ∀ i : Ws.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
        Packet9UVPhysicalRescaledBallAt D L (Fin.elim0 : Fin 0 → ℤˣ)
          (Fin.elim0 : Fin 0 → ℤ × ℤ) σ := by
    intro i D L hL hS
    exact hBall i hL hS Fin.elim0 Fin.elim0
  obtain ⟨t₀v, ht₀v, dv, hdv, hVacS⟩ :=
    packet9JointStopVacua_on_selected_of_physicalBall_and_ordinaryCap P hσ hBall0
  let H : ℝ := max (max H₀ (20 * Real.sqrt stagedWordConst)) 1
  have hH₀ : H₀ ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hH20 : 20 * Real.sqrt stagedWordConst ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hH1 : 1 ≤ H := le_max_right _ _
  obtain ⟨dA, CA, hdA, hCA, hCapA⟩ := hCap H (by linarith)
  obtain ⟨dB, CB, hdB, hCB, hCapB⟩ := hCap (2 * H) (by linarith)
  obtain ⟨δI, hδI, hInitS⟩ :=
    packet9StagedInitialJetEstimates_on_selected_of_physicalBall P (2 * H) (by linarith) hσ hBall0
  let t' : ℝ := min (t / 2) t₀v
  have ht' : 0 < t' := lt_min (by linarith) ht₀v
  have ht't : t' ≤ t / 2 := min_le_left _ _
  have ht'v : t' ≤ t₀v := min_le_right _ _
  let d : ℝ := min (min (min d₁ d₂) (min d₃ dv)) (min (min (min dA dB) (min δI σ))
    (min (t' / (CA + 1)) (t' / (CB + 1))))
  have hd : 0 < d := lt_min (lt_min (lt_min hd₁ hd₂) (lt_min hd₃ hdv))
    (lt_min (lt_min (lt_min hdA hdB) (lt_min hδI (NNReal.coe_pos.mpr hσ)))
      (lt_min (div_pos ht' (by linarith)) (div_pos ht' (by linarith))))
  have hmul : ∀ (C u : ℝ), 0 ≤ C → |u| < t' / (C + 1) → C * |u| ≤ t' := by
    intro C u hC hu
    have h := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hu
    nlinarith [abs_nonneg u]
  have hd₂ : d ≤ d₂ :=
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hd₁' : d ≤ d₁ :=
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  refine ⟨d, hd, Z, fun i u hu => hCut i u (hu.trans_le hd₂),
    fun i u hu => hPer i u (hu.trans_le hd₂), ?_, ?_⟩
  · intro i u hu j
    exact (hStr i u (hu.trans_le hd₁') j ⟨j, Nat.lt_succ_self j⟩).le
  intro i u hu m hm J r hSupport
  have hu1 : |u| < d₁ := hu.trans_le hd₁'
  have hu2 : |u| < d₂ := hu.trans_le
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hu3 : |u| < d₃ := hu.trans_le
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have huv : |u| < dv := hu.trans_le
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have huA : |u| < dA := hu.trans_le
    ((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _))
  have huB : |u| < dB := hu.trans_le
    ((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _))
  have huI : |u| < δI := hu.trans_le
    ((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have huσ : |u| < (σ : ℝ) := hu.trans_le
    ((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
  have huCA : |u| < t' / (CA + 1) := hu.trans_le
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have huCB : |u| < t' / (CB + 1) := hu.trans_le
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hg : ‖(u : ℂ)‖₊ < σ := by
    have h : ‖(u : ℂ)‖ < σ := by rwa [Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast h
  have hGuardU := hGrd i u hu3
  have hCapH : Packet9StagedOrdinaryCap (packet7C3SelectedChart P i) u J H 0 (t / 2) :=
    packet9StagedOrdinaryCap_mono ((hmul CA u hCA huCA).trans ht't) (hCapA i u huA J)
  have hCap2H : Packet9StagedOrdinaryCap (packet7C3SelectedChart P i) u J (2 * H) 0 (t / 2) :=
    packet9StagedOrdinaryCap_mono ((hmul CB u hCB huCB).trans ht't) (hCapB i u huB J)
  have hCapV : Packet9StagedOrdinaryCap (packet7C3SelectedChart P i) u J H 0 t' :=
    packet9StagedOrdinaryCap_mono (hmul CA u hCA huCA) (hCapA i u huA J)
  have hVac := hVacS i u J H 0 t' huv hH20 le_rfl ht'v hGuardU hCapV
  obtain ⟨B, hInit⟩ := hInitS i u huI J
  have hCutoffZ : ∀ j : ℕ, ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ k < j + 1,
      Tendsto (fun M : ℕ => zAt ⟨packet7C3SelectedChart P i, L, h, M⟩ u k) atTop
        (𝓝 (Z i u k L)) := by
    intro j
    have hAll := (Filter.eventually_all_finset (Finset.range (j + 1))).2
      (fun k _ => hCut i u hu2 k)
    filter_upwards [hAll] with L hL h k hk
    exact hL k (Finset.mem_range.mpr hk) h
  have hHUV : HUV ≤ H := (le_max_left _ _).trans hH₀
  have hHBall : HBall ≤ H := (le_max_right _ _).trans hH₀
  have htUV' : t / 2 ≤ tUV / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have htBall' : t / 2 ≤ tBall / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨fun j => ?_, fun hPlane j => ?_⟩
  · exact hMainBall i u hm J j H 0 (r := r) (σ := σ) B (Z i u)
      hHBall le_rfl hκBall.le (fun l => hStr i u hu1 j l) (hBall i) hg hSupport
      (fun l => hPer i u hu2 l) hGuardU
      (packet9StagedOrdinaryCap_mono htBall' hCapH)
      (packet9StagedOrdinaryCap_mono htBall' hCap2H) hVac hInit (hCutoffZ j)
  · exact hMain i u hm J j H 0 (r := r) (σ := σ) B (Z i u)
      hHUV le_rfl hκUV.le (fun l => hStr i u hu1 j l) (hBall i) hg hSupport
      (fun l => hPer i u hu2 l) hGuardU
      (packet9StagedOrdinaryCap_mono htUV' hCapH)
      (packet9StagedOrdinaryCap_mono htUV' hCap2H) hVac hInit (hCutoffZ j) hPlane

/-- The signed ball and UV-first readout with the period passage exposed. -/
theorem packet9SelectedShellBallAndUV_of_cutoffSeed_allPrefixes
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) {σ : ℝ≥0} (hσ : 0 < σ)
    (hStrict : ∃ d > (0 : ℝ), ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ),
      |g| < d → ∀ j : ℕ, ∀ l : Fin (j + 1),
        ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) l‖ < 1 / 201)
    (hBall : ∀ i : Ws.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L → ∀ {n : ℕ}
        (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ)
    (hRatio : ∃ d > (0 : ℝ),
      ∃ Z : (Ws.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ,
        P267RatioCutoffPassage P d Z ∧ P267RatioPeriodPassage P d Z)
    (hGuards : ∃ d > (0 : ℝ), Packet9StagedSelectedGuards P d)
    (hCap : ∀ H : ℝ, 0 ≤ H → ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧
      ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ), |u| < d →
        ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
          Packet9StagedOrdinaryCap (packet7C3SelectedChart P i) u J H 0 (C * |u|)) :
    ∃ d > (0 : ℝ),
      ∃ Z : (Ws.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ,
        P267RatioPeriodPassage P d Z ∧
        ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ), |u| < d →
          ∀ {m : ℕ} (hm : 0 < m) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : ℝ),
            Packet9FourierSupportedIn r J →
            let D := packet7C3SelectedChart P i
            (∀ j, ∃ δ C : ℝ, Packet9SignedShellUniformRatioBall D u J j δ C) ∧
              (Packet9PlaneShellLimits D u J → ∀ j : ℕ, ViaUVEventually
                (fun L h M => gmt20MixedDerivative
                  (shell ⟨D, L, h, M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
                (packet9PlaneShell D u J j)) := by
  obtain ⟨d, hd, Z, _, hPeriod, _, hRead⟩ :=
    packet9SelectedRatioPassagesShellBallAndUV_of_allPrefixes P hσ hStrict hBall hRatio hGuards hCap
  exact ⟨d, hd, Z, hPeriod, hRead⟩

/-- The transported finite-window shell limits.  Inputs: the strict native margin `hStrict`
(`selectedNativeRatio_strict_prefix_of_comparisonCap`), the physical UV ball `hBall`, both ratio
passages `hRatio` (`packet8_selectedShortLagFamily_ratioPassages`), the staged step guards
`hGuards` (`packet9StagedSelectedGuards_of_p267SharedRecurrence`), the ordinary cap `hCap`
(`packet9StagedOrdinaryCap_on_shortLag`) and, inside the conclusion, the transported plane limits. -/
theorem packet9StagedTransportedShellLimits_of_cutoffSeed_allPrefixes
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) {σ : ℝ≥0} (hσ : 0 < σ)
    (hStrict : ∃ d > (0 : ℝ), ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ),
      |g| < d → ∀ j : ℕ, ∀ l : Fin (j + 1),
        ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) l‖ < 1 / 201)
    (hBall : ∀ i : Ws.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L → ∀ {n : ℕ}
        (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ)
    (hRatio : ∃ d > (0 : ℝ),
      ∃ Z : (Ws.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ,
        P267RatioCutoffPassage P d Z ∧ P267RatioPeriodPassage P d Z)
    (hGuards : ∃ d > (0 : ℝ), Packet9StagedSelectedGuards P d)
    (hCap : ∀ H : ℝ, 0 ≤ H → ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧
      ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ), |u| < d →
        ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
          Packet9StagedOrdinaryCap (packet7C3SelectedChart P i) u J H 0 (C * |u|)) :
    ∃ d > (0 : ℝ), ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ), |u| < d →
      ∀ c : Fin 3 → Bool → ℂ,
        (∀ m : ℕ, 3 ≤ m → ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ), ∃ k₁ : ℕ+,
          ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
            ∀ k : ℕ+, k₁ ≤ k →
              Packet9PlaneShellLimits (packet7C3SelectedChart P i) u
                (fun i ω => packet9TransportedSourceR c (a i) k ω)) →
        Packet9StagedTransportedShellLimits (packet7C3SelectedChart P i) u c := by
  obtain ⟨d, hd, Z, _, hLimits⟩ :=
    packet9SelectedShellBallAndUV_of_cutoffSeed_allPrefixes P hσ hStrict hBall hRatio hGuards hCap
  refine ⟨d, hd, fun i u hu c hPlane m hm ε R S => ?_⟩
  obtain ⟨k₁, hk₁⟩ := hPlane m hm ε R S
  refine ⟨k₁, fun a ha k hk => ?_⟩
  intro J
  have hkpos : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  let r := R / ((k : ℕ) : ℝ) + 1
  have hSupport : Packet9FourierSupportedIn r J := by
    apply packet9TransportedSourceR_supported_of_lt ha
    dsimp only [r]
    rw [mul_add, mul_div_cancel₀ _ hkpos.ne', mul_one]
    exact lt_add_of_pos_right _ hkpos
  exact ⟨hk₁ a ha k hk, (hLimits i u hu (by omega) J r hSupport).2 (hk₁ a ha k hk)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
