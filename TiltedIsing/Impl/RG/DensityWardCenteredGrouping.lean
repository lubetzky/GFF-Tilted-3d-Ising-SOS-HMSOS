-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardOrdinarySelectedPlaneLimit
public import TiltedIsing.Impl.RG.DensityWardGroupedHistoryInput
public import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12
import TiltedIsing.Impl.Reference.PlanePureScalarReadout
import TiltedIsing.Impl.Reference.SelectedOrdinaryInputBound

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock
open Weak51.WardMerger

/-- The centered ordinary track gives signed masked grouped rows with a
summable word bound. Their setwise fibre reads identify the same rows whose
raw torus track converges to the signed plane track. -/
theorem selectedWardCenteredGrouping_of_retainedCaps
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hR0 : s.val ≤
      (packet7C3SelectedR0WithIncrementRate_of_proposition10 support hsupport hPrinted).choose_spec.2.choose)
    (hVacCap : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (θ ε κCap ρMin : ℝ) (hθ : 0 < θ) (hε : 0 < ε) (hκCap : 0 < κCap) :
    let a (ρ : ℝ) := (2 * (Fintype.card SelectedPlaneLeg : ℝ)) * ρ
    let base := nativePositionOrdinaryTrackSeedLabels
    ∃ d κ ρ η B : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ κCap ∧ 0 < ρ ∧ ρMin ≤ ρ ∧ 0 < η ∧ 0 < B ∧
      ∀ i, let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T (L : ℝ) := c/2*L
        let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
        let labels j := (nativePositionTrackLabels base j).2
        ∃ (u : ℂ → ℝ → NativePositionWords base.2) (v : ℂ → NativePositionWords base.2)
          (E : SelectedScalarInputWord → ℝ≥0∞),
          (∑' q, E q) < ⊤ ∧ ENNReal.ofReal θ * (∑' q, E q) ≤ ENNReal.ofReal ε ∧
          (∀ g ∈ ball (0 : ℂ) d, ∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) ∧
          (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, nativeReceivingVacuum D g L j ≠ 0) ∧
          (∀ g ∈ ball (0 : ℂ) d, ∀ j,
            let U L := nativePositionTorusTrack base D g 0 (u g) j L
            let V := wardOrdinarySignedPlaneTrack base D g (v g) j
            nativeJetPlaneFamilyMass ((labels j).degree 0) (κ+η) (a ρ) (R j) (R j)
              ((labels j).directions 0) (V 0) ≤ ENNReal.ofReal (B*‖g‖) ∧
            Tendsto (fun L => nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ (a ρ) (R j) (R j)
              ((labels j).directions 0) (U L 0 - V 0)) atTop (𝓝 0)) ∧
          ∀ j, ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (g : ℂ), g ∈ ball (0 : ℂ) d →
            let w : Window := ⟨D,L,hL,0⟩
            let hDirs := nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0
            let label (l : (nativePositionTrackLabels base j).1 0) : SectorWord 0 :=
              let p := nativePositionGroupedWordIndex (labels j) hDirs l
              ⟨p.1.val,p.2,Fin.elim0⟩
            let U := nativePositionTorusTrack base D g 0 (u g) j L
            let Q := nativeReceivingLowModeProjection c L j
            let X := nativePositionTorusTrackTarget D g 1 0 j L 0
            letI : Fact (0 < R j*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
              (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
            ∃ m : ∀ q : SectorWord 0, VM q.1 0,
              let row := wardGroupedOrdinaryHistoryWord m
              (∀ q A, MeasurableSet A → HasSum (fun l : label ⁻¹' {q} =>
                (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) l.property) (U 0 l.val)) A) (m q A)) ∧
              (∀ k, HasSum (fun q => (basis _).coord k (Q (earlierJoinEval w Fin.elim0 (row q))))
                ((basis _).coord k (Q X))) ∧
              ∀ q, nativeJetMass (T L) κ ρ (R j) (R j) (row q).dirs (row q).measure ≤ E q := by
  intro a base
  let N : ℝ := 2 * (Fintype.card SelectedPlaneLeg : ℝ)
  let : Nonempty SelectedPlaneLeg := ⟨((false, false), JetMultiIndex.zero)⟩
  have hCard : 0 < (Fintype.card SelectedPlaneLeg : ℝ) := by exact_mod_cast Fintype.card_pos
  have hN : 0 < N := mul_pos (by norm_num) hCard
  let e := ε/(2*θ)
  have he : 0 < e := div_pos hε (by positivity)
  let r0 := (packet7C3SelectedR0WithIncrementRate_of_proposition10 support hsupport hPrinted).choose_spec.2
  obtain ⟨r, hr, hInc, _, _⟩ := r0.choose_spec.2.2 W s b P hR0
  have hRate := packet7R0QuarticIncrementRate_of_ball hr hInc
  obtain ⟨dRatio, hdRatio, hVac⟩ := (selectedNativeReceivingVacua_of_proposition10
    support hsupport hPrinted).choose_spec.2 P hVacCap
  obtain ⟨κ₀, hκ₀, hCentered⟩ := selectedWardOrdinaryTrack_volumeLimit_from_centeredSeed P
    hRate dRatio hdRatio (fun i g hg => (hVac i).1 g (mem_ball_zero_iff.mpr hg)) (N*ρMin) e he
  let κ := min κ₀ κCap
  have hκ : 0 < κ := lt_min hκ₀ hκCap
  obtain ⟨d, A, η, B, hd, hA, hFloor, hη, hB, hTracks⟩ := hCentered κ hκ (min_le_left ..)
  let ρ := A/N
  have hρ : 0 < ρ := div_pos hA hN
  have hρMin' : ρMin ≤ ρ := (le_div_iff₀ hN).mpr (by simpa only [mul_comm ρMin] using hFloor)
  have hWeight : a ρ = A := by change N*(A/N) = A; field_simp
  refine ⟨min d dRatio, κ, ρ, η, B, lt_min hd hdRatio, hκ, min_le_right .., hρ, hρMin', hη, hB, ?_⟩
  intro i D c T R labels
  obtain ⟨u, v, hReceive, hCompare⟩ := hTracks i
  have hRows : SelectedOrdinaryUniformReceivingRows D d κ (a ρ) e u := by
    rw [hWeight]
    exact hReceive
  obtain ⟨E, hE, hGrouped⟩ := wardOrdinaryGroupedRows_with_commonMajorant D d κ ρ e hκ.le hρ u hRows
  have hSmall : ENNReal.ofReal θ * (2 * ENNReal.ofReal e) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hθ.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [e]
    field_simp
    norm_num
  refine ⟨u, v, E, hE.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top),
    (mul_le_mul' le_rfl hE).trans hSmall, ?_, ?_, ?_, ?_⟩
  · exact fun g hg => (hVac i).1 g (ball_subset_ball (min_le_right ..) hg)
  · exact fun j => ((hVac i).2 j).mono fun _ h g hg => h g (ball_subset_ball (min_le_right ..) hg)
  · intro g hg j
    rw [hWeight]
    exact hCompare g ((mem_ball_zero_iff.mp hg).trans_le (min_le_left ..)) j
  · intro j
    filter_upwards [hGrouped j] with L hRows
    intro hL g hg w hDirs label U Q X
    obtain ⟨m, hFibre, hRead, hMass⟩ := hRows hL g (ball_subset_ball (min_le_left ..) hg) 0
    exact ⟨m, hFibre, hRead, hMass⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
