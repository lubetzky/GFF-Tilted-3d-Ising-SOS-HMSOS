-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthMoving
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingUniform
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthTrack
import all TiltedIsing.Impl.RG.DensityTransferSelectedTerminalRate
import all TiltedIsing.Impl.Reference.NativeCenteredReflection
import all TiltedIsing.Impl.RG.DensityTransferHistoryRouting
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWordConservation
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import TiltedIsing.Impl.Reference.SelectedColumnVacuumLog
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly

public section

open Filter MeasureTheory Metric
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock PlaneContract
open TiltedIsing.Impl.RG.Weak51.WardMerger
open TiltedIsing.Impl.Grassmann

private theorem NativeEarlierJoinBirthOnVolume.mono_spatial
    {window : Window} {j : ℕ} {κ κ' ρ : ℝ} {q : Fin 2 → ℤ × ℤ}
    {J : Alg (irDim (packet7InitialRadius window.D) window.L)} {B : ℝ≥0∞}
    (h : NativeEarlierJoinBirthOnVolume window j κ ρ q J B) (hκ : κ' ≤ κ) :
    NativeEarlierJoinBirthOnVolume window j κ' ρ q J B := by
  obtain ⟨H, words, hMass, hEven, hNeutral, hRead⟩ := h
  refine ⟨H, words, ?_, hEven, hNeutral, hRead⟩
  exact (nativeJetFamilyMassAt_mono_spatial (fun l => (words l).degree)
    (fun _ => ⟨.inr 0⟩) _ hκ ρ _ _ (fun l => (words l).dirs) (fun l => (words l).measure)).trans hMass

private noncomputable def ordinaryBirthWord (j : ℕ)
    (U : NativePositionWords (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2)
    (l : (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).1 0) :
    NativeEarlierJoinWord 0 :=
  let labels := (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2
  ⟨labels.degree 0 l, labels.colors 0 l, labels.directions 0 l, labels.even 0 l,
    labels.positive 0 l, nativePositionTrackLabels_directions_length_le_two
      nativePositionOrdinaryTrackSeedLabels (fun _ _ _ => Nat.zero_le _) j 0 l, U 0 l⟩

private theorem ordinaryBirthRows_of_torusTrack
    (window : Window) (g : ℂ) (j : ℕ) (κ κo ρ : ℝ) (hκ : κ ≤ κo) (B : ℝ≥0∞) :
    let D := window.D
    let L := window.L
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let base := nativePositionOrdinaryTrackSeedLabels
    let labels := (nativePositionTrackLabels base j).2
    ∀ U : NativePositionWords labels,
    nativeJetFamilyMassAt (labels.degree 0) T κo ρ R R (labels.directions 0) (U 0) ≤ B →
    (∀ (hT : 0 < T) (read : Alg (irDim c L) →ₗ[ℂ] ℂ), (∀ Z, read (Q Z) = read Z) →
      HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 U l))
        (read (Q (nativePositionTorusTrackTarget D g 1 0 j L 0)))) →
    let row := ordinaryBirthWord j U
    nativeEarlierJoinFamilyMass row T κ ρ R ≤ B ∧
      ∀ u, HasSum (fun l => (basis _).coord u (Q (earlierJoinEval window Fin.elim0 (row l))))
        ((basis _).coord u (Q (p8Exponent D g L j))) := by
  intro D L c T R Q base labels U hMass hRead row
  refine ⟨(nativeJetFamilyMassAt_mono_spatial _
    (fun l => ⟨.inl ⟨0, labels.positive 0 l⟩⟩) T hκ ρ R R _ _).trans hMass, ?_⟩
  intro u
  let read := ((basis (irDim c L)).coord u).comp Q.toLinearMap
  have hReadQ Z : read (Q Z) = read Z :=
    congrArg ((basis _).coord u) (receivingMask_idempotent c L j Z)
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) window.pos
  have hRow l : earlierJoinEval window Fin.elim0 (row l) =
      nativePositionTorusTrackRow base D j L hT 0 U l := by
    change finiteWindowTransferWord window (labels.colors 0 l) (labels.directions 0 l)
      Fin.elim0 (U 0 l) = _
    rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = (fun _ => 0) from funext fun k => k.elim0]
    exact finiteWindowTransferWord_zeroTransfer_eq_paired window _ _ _
  have h := hRead hT read hReadQ
  rw [hReadQ] at h
  simpa only [hRow, read, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, zero_add, p8Exponent] using h

private def BirthSourceSymmetry (D : AdaptedInfraredCutoffData) (L : ℝ)
    (Z : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) : Prop :=
  let c := packet7InitialRadius D
  let T := c/2*L
  (∀ n, parityMap _ (Z n) = Z n) ∧
  ∀ n z, nativeOrdinaryTranslate c L T z (Z n) = finiteWindowTransferCharacter T z n • Z n

private theorem birthSourceSymmetry_of_centeredSeed
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (seed : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let period := c/2*L
    let T := nativeReceivingTransferByTransfer D g L
    let R := nativeReceivingRemainderByTransfer D g w L
    let unit := nativeSourceUnitAtTransfer D g w L
    let centered := seed - nativeFiniteDensity D g w L 0 • unit 0
    BirthSourceSymmetry D L centered →
    (∀ k z Z, nativeOrdinaryTranslate c L period z (nativeReceivingTransfer D g L k Z) =
      nativeReceivingTransfer D g L k (nativeOrdinaryTranslate c L period z Z)) →
    (∀ k Z, BirthSourceSymmetry D L Z → BirthSourceSymmetry D L (R k Z)) →
    BirthSourceSymmetry D L (sourceRemainderEvolution T 0 j seed) ∧
    ∀ birth : Option ℕ, BirthSourceSymmetry D L (match birth with
      | none => sourceRemainderEvolution R 0 j centered
      | some k => sourceRemainderEvolution R k j (unit k)) := by
  intro c period T R unit centered hCentered hTransfer hR
  have hSeed : BirthSourceSymmetry D L seed := by
    constructor
    · intro m
      have hE := hCentered.1 m
      change parityMap _ (seed m - nativeFiniteDensity D g w L 0 • unit 0 m) =
        seed m - nativeFiniteDensity D g w L 0 • unit 0 m at hE
      rw [map_sub, map_smul, parityMap_nativeSourceUnitAtTransfer] at hE
      exact sub_left_inj.mp hE
    · intro m z
      have hC := hCentered.2 m z
      change nativeOrdinaryTranslate c L period z (seed m - nativeFiniteDensity D g w L 0 • unit 0 m) =
        finiteWindowTransferCharacter period z m •
          (seed m - nativeFiniteDensity D g w L 0 • unit 0 m) at hC
      rw [map_sub, map_smul, nativeOrdinaryTranslate_nativeSourceUnitAtTransfer,
        smul_sub, smul_comm (finiteWindowTransferCharacter period z m)] at hC
      exact sub_left_inj.mp hC
  have hT k Z (hZ : BirthSourceSymmetry D L Z) : BirthSourceSymmetry D L (T k Z) := by
    refine ⟨fun m => parityMap_nativeReceivingTransfer D g L k (hZ.1 m), fun m z => ?_⟩
    change nativeOrdinaryTranslate c L period z (nativeReceivingTransfer D g L k (Z m)) =
      finiteWindowTransferCharacter period z m • nativeReceivingTransfer D g L k (Z m)
    rw [hTransfer, hZ.2 m z, map_smul]
  refine ⟨sourceRemainderEvolution_preserves T _ hT 0 j hSeed, fun birth => ?_⟩
  cases birth with
  | none => exact sourceRemainderEvolution_preserves R _ hR 0 j hCentered
  | some k =>
    exact sourceRemainderEvolution_preserves R _ hR k j
      ⟨parityMap_nativeSourceUnitAtTransfer D g w L k,
        fun m z => nativeOrdinaryTranslate_nativeSourceUnitAtTransfer D g w L k m period z⟩

set_option backward.isDefEq.respectTransparency false in
private theorem selectedEarlierJoinPrice_of_ordinaryTrack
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
    ∀ j lag, ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n : ℤ × ℤ)
      (J Y : Alg (irDim c L)) (M : ℝ≥0∞), M < ⊤ →
    NativeEarlierJoinBirthOnVolume ⟨D, L, hL, 0⟩ j κ ρ (fun l => if l = 0 then n else -n) J M →
    ‖earlierJoinTerminalRead D g L (j+1+lag) Y
      (sourceRemainderEvolution (nativeReceivingTransfer D g L) (j+1) (j+1+lag) J)‖ ≤
      (M.toReal / 2) * (9/16 : ℝ)^lag := by
  obtain ⟨δ, Θ, ρ₀, κ₀, hδ, hΘ, hρ₀, hκ₀, hPrice⟩ := selectedEarlierJoinBirth_trackTerminal_le P
  refine ⟨δ, Θ, ρ₀, κ₀, hδ, hΘ, hρ₀, hκ₀, ?_⟩
  intro i g hg D c T r κo κ ρo ρ e hgDisc hκ hκo hρo hCap hDegree hSmall u hOrd hZ hV hLog j lag
  let stop := j+1+lag
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ T L :=
    ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr tendsto_id).eventually_ge_atTop 1
  have hPrefix := (eventually_all_finset (Finset.range (stop+1))).mpr (fun t _ =>
    (hV t).and ((hLog t).and ((hOrd t).and
      (((tendsto_const_mul_atTop_of_pos (show 0 < ((2 : ℝ)^t)⁻¹ by positivity)).mpr
        tendsto_id).eventually_ge_atTop 1))))
  filter_upwards [hSide, hPrefix] with L hTL hAll
  intro hL n J Y M hM hBorn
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
  refine hPrice i g hg L hL hTL hLast.1 j lag ordinary n J Y κ ρ (ENNReal.ofReal e) M
    hκ hCap hDegree (fun t ht => (hAt t ht).1) hM hBorn hSmall ?_ ?_ hLastZero hLastLog
  · intro t ht
    have h := Nat.add_le_add_left ht (j+1)
    exact ⟨hZ _, (hAt _ h).2.2.2, (hRows _ h).1, (hRows _ h).2⟩
  · intro t ht
    have h := Nat.add_le_add_left ht.le (j+1)
    simpa only [p8Exponent, nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, zero_add]
      using (hAt _ h).2.1.2.2

/-- The moving initial and local-birth paths produce the signed positive
joint family at every creation shell. Its quarter-rate budget is uniform
before the chart, coupling, period and birth depth are chosen. -/
theorem selectedNativeEarlierJoinBirth_quarterRate_withDegreeFloor
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b),
        s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val →
    ∀ degreeFloor : ℝ, 0 ≤ degreeFloor →
    let D := packet7C3SelectedChart P
    ∀ {r : ℝ} {multiplier : _ → ℤˣ → ℂ → ℂ},
    Packet7C3NativeOneSourceComplexDisc D r multiplier →
    ∃ d κ ρ : ℝ, ∃ K : ℝ≥0∞, 0 < d ∧ 0 < κ ∧ 0 < ρ ∧ degreeFloor ≤ ρ ∧ K < ⊤ ∧
    ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖multiplier i w g‖ ≤ 1 →
    let c := packet7InitialRadius (D i)
    ∃ X₀ : ∀ L : ℝ, (ℤ × ℤ) → Alg (irDim c L),
      (∀ᶠ L : ℝ in atTop, X₀ L 0 = nativeCalibratedInsertion (D i) g w L 0 ∧
        ∀ n u, Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion (D i) g w L N n))
          atTop (𝓝 ((basis _).coord u (X₀ L n)))) ∧
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        let T := nativeReceivingTransferByTransfer (D i) g L
        let R := nativeReceivingRemainderByTransfer (D i) g w L
        let unit := nativeSourceUnitAtTransfer (D i) g w L
        let Y := sourceRemainderEvolution T 0 j (X₀ L)
        ∀ birth : Option ℕ, birth.getD 0 ≤ j →
          let X := match birth with
            | none => sourceRemainderEvolution R 0 j (X₀ L - nativeFiniteDensity (D i) g w L 0 • unit 0)
            | some k => sourceRemainderEvolution R k j (unit k)
          ∀ n : ℤ × ℤ,
            let q (k : Fin 2) := if k = 0 then n else -n
            let window : Window := ⟨D i, L, hL, 0⟩
            let J := (nativeReceivingPairStep (D i) g L j (Y (-n)) (X n, 0)).2
            NativeEarlierJoinBirthOnVolume window j κ ρ q J
              (K * ENNReal.ofReal (decay (1/4))^(j-birth.getD 0)) := by
  intro W b s P hs degreeFloor hFloor D r multiplier hDisc
  obtain ⟨θb, Γb, κb, δb, hθb, hΓb, hκb, hδb, hBirth⟩ := selectedEarlierJoinBirth_of_movingRows P
  obtain ⟨θv, Γv, rv, hθv, hΓv, hrv, hVacLog⟩ := selectedNativeColumnVacuumLog_of_uniformReceivingRows P
  obtain ⟨δt, hδt, hTransfer⟩ := selectedReceivingTransfer_translate P
  obtain ⟨δm, hδm, hRemainder⟩ := selectedNativeMovingRemainder_even_and_translate P
  let θ := max (2*θb) θv
  let Γ := max (25*Γb) (max Γv ((degreeFloor / 20)^2))
  let ordinary := selectedNativeSharpReceivingRows_of_proposition10 support hsupport hPrinted
  obtain ⟨ro, κo, ρ, e, _, hro, hκo, hκCap, hρ, hρΓ, he, heSmall, _, _, _, hRows⟩ :=
    ordinary.choose_spec.2 P (hs.trans (min_le_left ..)) θ Γ κb
      (hθv.trans_le (le_max_right ..)) (hΓv.trans ((le_max_left ..).trans (le_max_right ..))) hκb
  have hSmall (t : ℝ) (ht : t ≤ θ) : t * e ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right ht he.le).trans heSmall
  have hWeight (g₀ : ℝ) (hg₀ : g₀ ≤ Γ) : 20 * Real.sqrt g₀ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg₀) (by norm_num)).trans hρΓ
  have hFloor' : degreeFloor ≤ ρ := by
    have ht := hWeight ((degreeFloor / 20)^2) ((le_max_right ..).trans (le_max_right ..))
    rw [Real.sqrt_sq (by positivity : 0 ≤ degreeFloor / 20)] at ht
    linarith only [ht]
  have hDegree : 100 * Real.sqrt Γb ≤ ρ := by
    have hh := hWeight (25*Γb) (le_max_left ..)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 25), show Real.sqrt 25 = 5 by norm_num] at hh
    linarith
  obtain ⟨rm, κ, A, hrm, hκ, hκo', hA, hρA, BX, BY, hBX, hBY, hMass⟩ :=
    selectedNativeMovingMarkedMasses_of_proposition10 support hsupport hPrinted P hs ρ κo hρ.le hκo hDisc
  obtain ⟨κs, hκs, hSeed⟩ := selectedNativeUVTransfer_preparedMovingSeed P
  obtain ⟨rs, _, hrs, _, hSeed⟩ := hSeed 0 1 hκs.le le_rfl
  let d := min rm (min ro (min rv (min rs (min δb (min δt δm)))))
  let K := 256 * ENNReal.ofReal θb * (BX * BY)
  have hK : K < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top hBX hBY)
  let a := decay (1/4)
  let K' := K * ENNReal.ofReal a⁻¹
  have hK' : K' < ⊤ := ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top
  refine ⟨d, κ, ρ, K', lt_min hrm (lt_min hro (lt_min hrv (lt_min hrs
    (lt_min hδb (lt_min hδt hδm))))), hκ, hρ, hFloor', hK', ?_⟩
  intro i w g hg hMultiplier c
  have hgM := ball_subset_ball (min_le_left rm _) hg
  have hDiscO : ball (0 : ℂ) d ⊆ ball 0 ro := ball_subset_ball (by dsimp [d]; simp)
  have hgn : ‖g‖ < d := mem_ball_zero_iff.mp hg
  have hgBirth := hgn.trans_le (show d ≤ δb by dsimp [d]; simp)
  have hgTransfer := hgn.trans_le (show d ≤ δt by dsimp [d]; simp)
  have hgRemainder := hgn.trans_le (show d ≤ δm by dsimp [d]; simp)
  have hgS : g ∈ ball (0 : ℂ) rs := ball_subset_ball (by change d ≤ rs; dsimp [d]; simp) hg
  obtain ⟨X₀, hUV, hMRows⟩ := hMass i w g hgM hMultiplier
  refine ⟨X₀, hUV, ?_⟩
  intro j
  obtain ⟨hz, hVac, u, hu, _⟩ := hRows i
  have hZ (z : ℂ) (hz' : z ∈ ball (0 : ℂ) d) := hz z (hDiscO hz')
  have hV (k : ℕ) := (hVac k).mono fun L h z hz' => h z (hDiscO hz')
  have hOrd : SelectedOrdinaryUniformReceivingRows (D i) d κo ρ e u :=
    fun k => (hu k).mono fun L h z hz' => h z (hDiscO hz')
  have hLog := hVacLog i d κo ρ e (by dsimp [d]; simp) hκo.le
    (hWeight Γv ((le_max_left ..).trans (le_max_right ..))) (hSmall θv (le_max_right ..)) u hOrd hZ hV
  let cR := ((2 : ℝ)^j)⁻¹
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ c/2*L :=
    ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos (D i))).mpr
      tendsto_id).eventually_ge_atTop 1
  have hRadius : ∀ᶠ L : ℝ in atTop, 1 ≤ cR*L :=
    ((tendsto_const_mul_atTop_of_pos (show 0 < cR by dsimp [cR]; positivity)).mpr
      tendsto_id).eventually_ge_atTop 1
  filter_upwards [hUV, hMRows j, hSeed i, hOrd j, hLog j, hV j, eventually_gt_atTop (0 : ℝ),
    hSide, hRadius] with L hUVL hML hSeedL hOL hLogL hVacL hL hTL hRL
  intro _ T R unit Y birth hb X n
  let window : Window := ⟨D i, L, hL, 0⟩
  let period := c/2*L
  let radius := ((2 : ℝ)^j)⁻¹
  have hPeriod : 0 < period := mul_pos (packet7InitialRadius_half_pos (D i)) hL
  let : Fact (0 < period) := ⟨hPeriod⟩
  let : Fact (0 < (1 : ℝ)*period) := ⟨by simpa using hPeriod⟩
  obtain ⟨seed, _, hSeedLimit, _, hCenteredEven, hCenteredCharge⟩ := hSeedL hL g hgS w
    (fun β dirs n μ u => finiteWindowTransferWord_coord_eq_zero_of_not_all_phi
      window β dirs (fun _ => n) μ u)
  have hSame := nativeUVCalibratedTransferInsertion_limit_unique (D i) g w L hSeedLimit hUVL.2
  rw [hSame] at hCenteredEven hCenteredCharge
  obtain ⟨hYGood, hFirstGood⟩ := birthSourceSymmetry_of_centeredSeed
    (D i) g w L j (X₀ L) ⟨hCenteredEven, hCenteredCharge⟩
    (fun k z Z => hTransfer i g hgTransfer L hL hTL k period z Z)
    (fun k Z hZ => hRemainder i g hgRemainder L hL hTL k w Z hZ.1 hZ.2)
  have hXGood : BirthSourceSymmetry (D i) L X := hFirstGood birth
  obtain ⟨hX, hY⟩ := hML hL
  obtain ⟨hOmass, hOread⟩ := hOL g hg
  obtain ⟨hUVVac, hIRVac, hOrdLog⟩ := hLogL g hg
  have hZero := scalarPart_nativeReceivingExponent_eq_zero_of_vacua (D i) g L j hUVVac hIRVac
  have hLogSum : Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick (nativeReceivingCovariance (D i) g L j))
        (substitute (p8Exponent (D i) g L j))) t‖) := by
    simpa only [p8Exponent, nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, zero_add,
      vacuumLogCoefficient_eq_cumulant, stepLogCoefficient_eq_cumulant,
      scalarPart_phiEmbed, map_smul, smul_eq_mul] using hOrdLog
  let base := nativePositionOrdinaryTrackSeedLabels
  let labels := (nativePositionTrackLabels base j).2
  let U := nativePositionTorusTrack base (D i) g 0 (u g) j L
  let row := ordinaryBirthWord j U
  obtain ⟨hO, hRead⟩ := ordinaryBirthRows_of_torusTrack window g j κ κo ρ hκo'
    (ENNReal.ofReal e) U hOmass hOread
  let EX := BX * ENNReal.ofReal (decay (3/4))^(j-(birth.getD 0+1))
  have hEX : EX < ⊤ := ENNReal.mul_lt_top hBX (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hAct : ENNReal.ofReal θb * ENNReal.ofReal e ≤ 1/4 := by
    rw [← ENNReal.ofReal_mul hθb.le]
    have hh := hSmall (2*θb) (le_max_left ..)
    refine (ENNReal.ofReal_le_ofReal (show θb*e ≤ 1/4 by linarith)).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    simp
  obtain ⟨H, words, hBudget, hEven, hNeutral, hSigned⟩ :=
    hBirth i g hgBirth j L hL hTL (hZ g hg j) hRL (hVacL g hg) hZero hLogSum
      κ ρ hκ.le (hκo'.trans hκCap) hDegree row X Y (-n) (ENNReal.ofReal e) EX BY
      ENNReal.ofReal_lt_top hEX hBY hAct hO hRead
      (terminalRep_le_degreeWeight hρ.le hρA (hX birth hb))
      (terminalRep_le_degreeWeight hρ.le hρA hY)
      (by simpa only [neg_neg] using hXGood.1 n) (hYGood.1 (-n))
      (by simpa only [neg_neg] using hXGood.2 n) (hYGood.2 (-n))
  refine ⟨H, words, hBudget.trans ?_, by simpa using hEven, by simpa using hNeutral,
    by simpa using hSigned⟩
  have hLag := ENNReal.ofReal_le_ofReal (terminalRate_lag j (birth.getD 0))
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (decay_pos _).le),
    ENNReal.ofReal_pow (decay_pos _).le, ENNReal.ofReal_pow (decay_pos _).le] at hLag
  calc
    _ = K * ENNReal.ofReal (decay (3/4))^(j-(birth.getD 0+1)) := by
      dsimp only [K, EX]
      ac_rfl
    _ ≤ K * (ENNReal.ofReal a⁻¹ * ENNReal.ofReal a^(j-birth.getD 0)) :=
      mul_le_mul' le_rfl hLag
    _ = _ := (mul_assoc K (ENNReal.ofReal a⁻¹) (ENNReal.ofReal a^(j-birth.getD 0))).symm

/-- The signed earlier-join birth and its propagated terminal price use
one ordinary track, with its reserves fixed before the chart and depths. -/
theorem selectedNativeEarlierJoinBirth_and_trackPrice_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b),
        s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val →
    let D := packet7C3SelectedChart P
    ∀ {r : ℝ} {multiplier : _ → ℤˣ → ℂ → ℂ},
    Packet7C3NativeOneSourceComplexDisc D r multiplier →
    ∃ d κ ρ : ℝ, ∃ K : ℝ≥0∞, 0 < d ∧ 0 < κ ∧ 0 < ρ ∧ K < ⊤ ∧
    ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖multiplier i w g‖ ≤ 1 →
    let c := packet7InitialRadius (D i)
    (∃ X₀ : ∀ L : ℝ, (ℤ × ℤ) → Alg (irDim c L),
      (∀ᶠ L : ℝ in atTop, X₀ L 0 = nativeCalibratedInsertion (D i) g w L 0 ∧
        ∀ n u, Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion (D i) g w L N n))
          atTop (𝓝 ((basis _).coord u (X₀ L n)))) ∧
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        let T := nativeReceivingTransferByTransfer (D i) g L
        let R := nativeReceivingRemainderByTransfer (D i) g w L
        let unit := nativeSourceUnitAtTransfer (D i) g w L
        let Y := sourceRemainderEvolution T 0 j (X₀ L)
        ∀ birth : Option ℕ, birth.getD 0 ≤ j →
          let X := match birth with
            | none => sourceRemainderEvolution R 0 j (X₀ L - nativeFiniteDensity (D i) g w L 0 • unit 0)
            | some k => sourceRemainderEvolution R k j (unit k)
          ∀ n : ℤ × ℤ,
            let q (k : Fin 2) := if k = 0 then n else -n
            let window : Window := ⟨D i, L, hL, 0⟩
            let J := (nativeReceivingPairStep (D i) g L j (Y (-n)) (X n, 0)).2
            NativeEarlierJoinBirthOnVolume window j κ ρ q J
              (K * ENNReal.ofReal (decay (1/4))^(j-birth.getD 0))) ∧
    (∀ j lag, ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n : ℤ × ℤ)
      (J Y : Alg (irDim c L)) (M : ℝ≥0∞), M < ⊤ →
    NativeEarlierJoinBirthOnVolume ⟨D i, L, hL, 0⟩ j κ ρ (fun l => if l = 0 then n else -n) J M →
    ‖earlierJoinTerminalRead (D i) g L (j+1+lag) Y
      (sourceRemainderEvolution (nativeReceivingTransfer (D i) g L) (j+1) (j+1+lag) J)‖ ≤
      (M.toReal / 2) * (9/16 : ℝ)^lag) := by
  intro W b s P hs D r multiplier hDisc
  obtain ⟨δp, Θ, ρp, κp, hδp, hΘ, hρp, hκp, hPrice⟩ :=
    selectedEarlierJoinPrice_of_ordinaryTrack P
  obtain ⟨d, κb, ρ, K, hd, hκb, hρ, hρp', hK, hBirth⟩ :=
    selectedNativeEarlierJoinBirth_quarterRate_withDegreeFloor support hsupport hPrinted
      P hs ρp hρp.le hDisc
  obtain ⟨θv, Γv, rv, hθv, hΓv, hrv, hVacLog⟩ :=
    selectedNativeColumnVacuumLog_of_uniformReceivingRows P
  let θ := max (2048*Θ) θv
  let Γ := max ((ρ / 20)^2) Γv
  let ordinary := selectedNativeSharpReceivingRows_of_proposition10 support hsupport hPrinted
  obtain ⟨ro, κ, ρo, e, _, hro, hκ, hκCap, hρo, hρΓ, he, heSmall, _, _, _, hRows⟩ :=
    ordinary.choose_spec.2 P (hs.trans (min_le_left ..)) θ Γ (min κb κp)
      (hθv.trans_le (le_max_right ..)) (hΓv.trans (le_max_right ..)) (lt_min hκb hκp)
  have hρo' : ρ ≤ ρo := by
    have ht := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ Γv))
      (by norm_num : (0 : ℝ) ≤ 20)).trans hρΓ
    rw [Real.sqrt_sq (by positivity : 0 ≤ ρ / 20)] at ht
    linarith only [ht]
  have hPriceSmall : ENNReal.ofReal Θ * ENNReal.ofReal e ≤ ENNReal.ofReal (1/4096 : ℝ) := by
    rw [← ENNReal.ofReal_mul hΘ.le]
    have ht := (mul_le_mul_of_nonneg_right (le_max_left (2048*Θ) θv) he.le).trans heSmall
    exact ENNReal.ofReal_le_ofReal (by linarith only [ht])
  let d' := min d (min δp (min ro rv))
  refine ⟨d', κ, ρ, K, lt_min hd (lt_min hδp (lt_min hro hrv)), hκ, hρ, hK, ?_⟩
  intro i w g hg hMultiplier c
  constructor
  · obtain ⟨X₀, hUV, h⟩ := hBirth i w g (ball_subset_ball (min_le_left ..) hg) hMultiplier
    refine ⟨X₀, hUV, fun j => (h j).mono ?_⟩
    intro L hL hPos T R unit Y birth hb X n
    exact (hL hPos birth hb n).mono_spatial (hκCap.trans (min_le_left ..))
  · obtain ⟨hz, hVac, u, hu, _⟩ := hRows i
    have hDiscO : ball (0 : ℂ) d' ⊆ ball 0 ro := ball_subset_ball (by dsimp [d']; simp)
    have hZ z (hz' : z ∈ ball (0 : ℂ) d') := hz z (hDiscO hz')
    have hV (k : ℕ) := (hVac k).mono fun _ h z hz' => h z (hDiscO hz')
    have hOrd : SelectedOrdinaryUniformReceivingRows (D i) d' κ ρo e u :=
      fun k => (hu k).mono fun _ h z hz' => h z (hDiscO hz')
    have hLog := hVacLog i d' κ ρo e (by dsimp [d']; simp) hκ.le
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right ..)) (by norm_num)).trans hρΓ)
      ((mul_le_mul_of_nonneg_right (le_max_right ..) he.le).trans heSmall) u hOrd hZ hV
    exact hPrice i g ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [d']; simp))
      d' κ κ ρo ρ e hg hκ.le le_rfl hρo' (hκCap.trans (min_le_right ..)) hρp' hPriceSmall
      u hOrd (hZ g hg) (fun t => (hV t).mono fun _ ht => ht g hg)
      (fun t => (hLog t).mono fun _ ht => ht g hg)

/-- The initial and local-birth columns have the signed joint birth budget. -/
theorem selectedNativeEarlierJoinBirth_quarterRate_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b),
        s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val →
    let D := packet7C3SelectedChart P
    ∀ {r : ℝ} {multiplier : _ → ℤˣ → ℂ → ℂ},
    Packet7C3NativeOneSourceComplexDisc D r multiplier →
    ∃ d κ ρ : ℝ, ∃ K : ℝ≥0∞, 0 < d ∧ 0 < κ ∧ 0 < ρ ∧ K < ⊤ ∧
    ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖multiplier i w g‖ ≤ 1 →
    let c := packet7InitialRadius (D i)
    ∃ X₀ : ∀ L : ℝ, (ℤ × ℤ) → Alg (irDim c L),
      (∀ᶠ L : ℝ in atTop, X₀ L 0 = nativeCalibratedInsertion (D i) g w L 0 ∧
        ∀ n u, Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion (D i) g w L N n))
          atTop (𝓝 ((basis _).coord u (X₀ L n)))) ∧
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        let T := nativeReceivingTransferByTransfer (D i) g L
        let R := nativeReceivingRemainderByTransfer (D i) g w L
        let unit := nativeSourceUnitAtTransfer (D i) g w L
        let Y := sourceRemainderEvolution T 0 j (X₀ L)
        ∀ birth : Option ℕ, birth.getD 0 ≤ j →
          let X := match birth with
            | none => sourceRemainderEvolution R 0 j (X₀ L - nativeFiniteDensity (D i) g w L 0 • unit 0)
            | some k => sourceRemainderEvolution R k j (unit k)
          ∀ n : ℤ × ℤ,
            let q (k : Fin 2) := if k = 0 then n else -n
            let window : Window := ⟨D i, L, hL, 0⟩
            let J := (nativeReceivingPairStep (D i) g L j (Y (-n)) (X n, 0)).2
            NativeEarlierJoinBirthOnVolume window j κ ρ q J
              (K * ENNReal.ofReal (decay (1/4))^(j-birth.getD 0)) := by
  intro W b s P hs D r multiplier hDisc
  obtain ⟨d, κ, ρ, K, hd, hκ, hρ, _, hK, h⟩ :=
    selectedNativeEarlierJoinBirth_quarterRate_withDegreeFloor support hsupport hPrinted
      P hs 0 le_rfl hDisc
  exact ⟨d, κ, ρ, K, hd, hκ, hρ, hK, h⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
