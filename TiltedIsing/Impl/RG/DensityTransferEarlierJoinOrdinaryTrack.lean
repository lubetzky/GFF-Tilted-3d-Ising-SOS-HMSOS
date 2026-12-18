-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthTrack
public import TiltedIsing.Impl.Reference.SelectedColumnVacuumLog
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthUniform
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthTrack
import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import all TiltedIsing.Impl.RG.DensityTransferHistoryRouting
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.RG.WardRootedDecomposition

public section

open Filter MeasureTheory Metric
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock PlaneContract
open TiltedIsing.Impl.RG.Weak51.WardMerger
open TiltedIsing.Impl.Grassmann

/-- The selected ordinary receiving rows supply the geometric terminal
price for a neutral charged-pair seed starting at any guarded depth. -/
theorem selectedJointTrackPrice_of_ordinaryTrack
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ Θ ρ₀ κ₀ : ℝ, 0 < δ ∧ 0 < Θ ∧ 0 < ρ₀ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T (L : ℝ) := c/2*L
    ∀ (r κo κ ρo ρ e : ℝ), g ∈ ball (0 : ℂ) r →
    0 ≤ κ → κ ≤ κo → ρ ≤ ρo → κ ≤ κ₀ → ρ₀ ≤ ρ →
    ENNReal.ofReal Θ * ENNReal.ofReal e ≤ ENNReal.ofReal (1/4096 : ℝ) →
    ∀ u, SelectedOrdinaryUniformReceivingRows D r κo ρo e u →
    (∀ t, ‖nativeStepRatio D g t‖ ≤ 1/201) →
    (∀ t, ∀ᶠ L in atTop, nativeReceivingVacuum D g L t ≠ 0) →
    (∀ t, ∀ᶠ L in atTop,
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
      (∀ k < t, nativeReceivingVacuum D g L k ≠ 0) ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L t)
        (substitute (nativePositionTorusTrackTarget D g 1 0 t L 0)) n)‖)) →
    ∀ start lag, ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n : ℤ × ℤ)
      {H : Type} (seed : H → NativeEarlierJoinWord 2) (J Y : Alg (irDim c L))
      (M : ℝ≥0∞), M < ⊤ →
    nativeEarlierJoinFamilyMass seed (T L) κ ρ (((2 : ℝ)^start)⁻¹) ≤ M →
    parityMap _ J = J → (∀ z, nativeOrdinaryTranslate c L (T L) z J = J) →
    (∀ v, HasSum (fun a => (basis _).coord v (nativeReceivingLowModeProjection c L start
      (earlierJoinEval ⟨D, L, hL, 0⟩ (fun l => if l = 0 then -n else n) (seed a))))
      ((basis _).coord v (nativeReceivingLowModeProjection c L start J))) →
    ‖earlierJoinTerminalRead D g L (start+lag) Y
      (sourceRemainderEvolution (nativeReceivingTransfer D g L) start (start+lag) J)‖ ≤
      (M.toReal / 2) * (9/16 : ℝ)^lag := by
  obtain ⟨δ, Θ, ρ₀, κ₀, hδ, hΘ, hρ₀, hκ₀, hPrice⟩ := selectedEarlierJoinTrack_terminal_enorm_le_of_receivingRows P
  refine ⟨δ, Θ, ρ₀, κ₀, hδ, hΘ, hρ₀, hκ₀, ?_⟩
  intro i g hg D c T r κo κ ρo ρ e hgDisc hκ hκo hρo hCap hDegree hSmall u hOrd hZ hV hLog start lag
  let stop := start+lag
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ T L :=
    ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr tendsto_id).eventually_ge_atTop 1
  have hPrefix := (eventually_all_finset (Finset.range (stop+1))).mpr (fun t _ =>
    (hV t).and ((hLog t).and ((hOrd t).and
      (((tendsto_const_mul_atTop_of_pos (show 0 < ((2 : ℝ)^t)⁻¹ by positivity)).mpr
        tendsto_id).eventually_ge_atTop 1))))
  filter_upwards [hSide, hPrefix] with L hTL hAll
  intro hL n H seed J Y M hM hBorn hEven hNeutral hRead
  let window : Window := ⟨D, L, hL, 0⟩
  let ordinary (t : ℕ) := ordinaryBirthWord t
    (nativePositionTorusTrack nativePositionOrdinaryTrackSeedLabels D g 0 (u g) t L)
  have hAt t (ht : t ≤ stop) := hAll t (Finset.mem_range_succ_iff.mpr ht)
  have hRows t (ht : t ≤ stop) := by
    let labels := (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels t).2
    let R := ((2 : ℝ)^t)⁻¹
    let U := nativePositionTorusTrack nativePositionOrdinaryTrackSeedLabels D g 0 (u g) t L
    have hMass := (nativeJetFamilyMassAt_mono_degreeWeight (labels.degree 0) (T L) κo ρ ρo R R
      (hρ₀.le.trans hDegree) hρo (by positivity) (labels.directions 0) (U 0)).trans
      ((hAt t ht).2.2.1 g hgDisc).1
    exact ordinaryBirthRows_of_torusTrack window g t κ κo ρ hκo (ENNReal.ofReal e)
      U hMass ((hAt t ht).2.2.1 g hgDisc).2
  have hLast := (hAt stop le_rfl).2.1
  have hLastZero := scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L stop hLast.1 hLast.2.1
  have hLastLog : Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick (nativeReceivingCovariance D g L stop))
        (substitute (p8Exponent D g L stop))) t‖) := by
    simpa only [p8Exponent, nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, zero_add,
      vacuumLogCoefficient_eq_cumulant, stepLogCoefficient_eq_cumulant,
      scalarPart_phiEmbed, map_smul, smul_eq_mul] using hLast.2.2
  refine hPrice i g hg L hL hTL hLast.1 seed start lag ordinary n J Y κ ρ (ENNReal.ofReal e) M
    hκ hCap hDegree (fun z => oppositeBirthCharacters_prod_eq_one (T L) z n) hEven hNeutral
    (fun t ht => (hAt t ht).1) hM hBorn hSmall ?_ ?_ hRead hLastZero hLastLog
  · intro t ht
    have h := Nat.add_le_add_left ht start
    exact ⟨hZ _, (hAt _ h).2.2.2, (hRows _ h).1, (hRows _ h).2⟩
  · intro t ht
    have h := Nat.add_le_add_left ht.le start
    simpa only [p8Exponent, nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, zero_add]
      using (hAt _ h).2.1.2.2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
