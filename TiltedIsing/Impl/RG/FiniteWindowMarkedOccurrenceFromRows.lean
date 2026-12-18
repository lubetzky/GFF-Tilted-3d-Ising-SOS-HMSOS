-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedRowsUpTo
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceAssembly
public import TiltedIsing.Impl.RG.FiniteWindowMarkedSupportedRead
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLimit
public import TiltedIsing.Impl.RG.UVPhysicalPeriodBall
import TiltedIsing.Impl.RG.FiniteWindowMarkedReadFromRatioBall
import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrencePricedCutoff
import all TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorOnIncoming

/-! # From the common priced word trajectory to signed plane occurrences -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Reference
open Packet7R1 GMT20Parameters TwoBlock
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The all-order prepared words on the selected trajectory give the signed
occurrence passage. First remove the UV cutoff on the transported ratio ball,
then compare the same occurrences with the plane words. -/
theorem p267OccurrenceRowsM_of_markedRowsUpTo
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
      (Z : ℕ → ℝ → ℂ) (κ κ' ρ B : ℝ) (hB : C ≤ B) (hρ : 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ)
      {σ : ℝ≥0} (hg : ‖(g : ℂ)‖₊ < σ),
      let D := packet7C3SelectedChart P i
      (∀ j, ‖nativeStepRatio D (g : ℂ) j‖ < 1 / 4) →
      (∀ j, Tendsto (Z j) atTop (𝓝 (nativeStepRatio D (g : ℂ) j))) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt (⟨D,L,hL,N⟩ : Window) g j) atTop (𝓝 (Z j L))) →
      (∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
        ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ) →
      (∀ {m : ℕ} (hm : 0 < m) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {r : ℝ},
        Packet9FourierSupportedIn r J → ∀ j, ∃ δ K : ℝ, Packet9SignedShellUniformRatioBall D g J j δ K) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        let c := packet7InitialRadius D
        let z := zAt w g j
        let P := packet7C3Parameters D
        j < jointStop w ∧ irModes c L ⊆ irModes (gmt20NativeUVRadius N) L ∧
        (∀ {m : ℕ} (F : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
          ScalarHistoryRegularity w g (packet9BareProfileFourier F
            (packet9InitialDensity D g)) (jointStop w)) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c L j z)
          (substitute (gmt20NativeShellInput P c L z (logNormalized (packet9PilotAmplitudeHistory w g
            (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖)) →
      (∀ m, 0 < m → ∀ j, P267MarkedRowsUpTo D g κ κ' ρ B j m
        (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0)) →
      P267OccurrenceRowsM D g Z := by
  classical
  obtain ⟨C₁, hC₁, hPeriod⟩ := p267OccurrenceRowsM_of_preparedWordTables P
  obtain ⟨C₂, hC₂, hUV⟩ := packet9MarkedOccurrence_cutoff_of_pricedWords P
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left ..), ?_⟩
  intro i g Z κ κ' ρ B hB hρ σ hg D hNative hZ hCut hPhysical hBall hReg hRows
  have hB₁ : C₁ ≤ B := (le_max_left ..).trans hB
  have hB₂ : C₂ ≤ B := (le_max_right ..).trans hB
  apply hPeriod i g Z hNative hZ
  intro m hm
  let anchor : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  have hκ := (hRows m hm 0).1
  have hκ' := (hRows m hm 0).2.1
  have hρPos := (hRows m hm 0).2.2.1
  choose δ M U V Y hδ hM hX hSmall hPlane hWin hDiff using fun j => (hRows m hm j).2.2.2.2
  let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
  let T (L : ℝ) := packet7InitialRadius D / 2 * L
  have hZeroBound (j : ℕ) (L : ℝ) [Fact (0 < R j * T L)]
      (A : SelectedPlaneWords) (p : PlaneInputIndex) (hp : 0 < p.1) (η : ℝ) (hη : 0 ≤ η) :
      torusReceivingWordMass (T L) 0 j A p ≤ torusReceivingWordMass (T L) η j A p := by
    obtain ⟨f,n,β,col⟩ := p
    letI : Nonempty (Slots f n) := ⟨.inl ⟨0,hp⟩⟩
    exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (R j * T L) hη (R j • x)
  have hPlaneZero j p (hp : Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ m) :
      (∫⁻ x, referencePlanar_steinerWeight 0 (R j • x)
        ∂(Y j p.1 p.2.1 p.2.2.1 p.2.2.2).variation) ≤ M j p := by
    letI : Nonempty (Slots p.1 p.2.1) := ⟨.inl ⟨0,hp.2.1⟩⟩
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' 0
      (hκ.trans hκ').le (R j • x)).trans (hPlane j p hp)
  refine ⟨fun j _ => V j, fun j _ => Y j, fun j _ => M j, fun j _ => hM j,
    fun j _ => ⟨ρ,δ j,hρPos,hδ j,hρ,hX j,(mul_le_mul' (ENNReal.ofReal_le_ofReal hB₁) le_rfl).trans_lt (hSmall j)⟩,
    fun j _ => hPlaneZero j, ?_, ?_, ?_⟩
  · intro j
    filter_upwards [hWin j] with L hL hPos
    let : Fact (0 < R j*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
      (mul_pos (packet7InitialRadius_half_pos D) hPos)⟩
    exact fun χ p hp => (hZeroBound j L (V j L) p hp.2.1 κ' (hκ.trans hκ').le).trans ((hL hPos).1 p hp)
  · intro j χ p hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hDiff j p hp) (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    let : Fact (0 < R j*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
      (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    simp only [dite_eq_left hL]
    exact hZeroBound j L (fun f n β col => V j L f n β col - Y j f n β col) p hp.2.1 κ hκ.le
  · intro J r hJ j
    obtain ⟨d,K,hBallJ⟩ := hBall hm J hJ j
    let e (o : Packet9MarkedOccurrence m) := packet9MarkedOccurrenceEnvelope C₂ j (M j) o.2.1 o.2.2.1
    have he : (∑' o, e o) ≠ ⊤ := by
      change (∑' o : (Fin m → Bool) × _, e o) ≠ ⊤
      rw [ENNReal.tsum_prod', tsum_fintype]
      refine (ENNReal.sum_lt_top.mpr fun χ _ => ?_).ne
      exact packet9MarkedOccurrenceEnvelope_tsum_lt_top C₂ ρ (δ j) j (M j)
        hC₂.le hρPos (hδ j) hρ (fun p => (hM j p).ne) (hX j)
        ((mul_le_mul' (ENNReal.ofReal_le_ofReal hB₂) le_rfl).trans_lt (hSmall j))
    refine packet9MarkedCutoffFree_read_hasSum_of_ratioBall D g anchor J j Z hJ hg hPhysical hBallJ
      (fun k _ => hZ k) (fun k _ => hCut k) (fun _ L N => if hL : 0 < L then U j ⟨D,L,hL,N⟩ else 0)
      (fun _ => V j) e he ?_
    have hSide := ((tendsto_const_mul_atTop_of_pos (show 0 < R j by dsimp [R]; positivity)).mpr tendsto_id).eventually_ge_atTop 1
    have hRatio := (hZ j).norm.eventually (eventually_lt_nhds
      ((hNative j).trans (by norm_num : (1/4 : ℝ) < 1/2)))
    filter_upwards [hSide,hRatio,hCut j,hWin j,hReg j] with L hSideL hRat hCutL hWinL hRegL hPos
    let w (N : ℕ) : Window := ⟨D,L,hPos,N⟩
    let : Fact (0 < R j*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
      (mul_pos (packet7InitialRadius_half_pos D) hPos)⟩
    obtain ⟨hV0,hU0,hLim⟩ := hWinL hPos
    have hV (_ : Fin m → Bool) (p : PlaneInputIndex) (hp : Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ m) := (hZeroBound j L (V j L) p hp.2.1 κ' (hκ.trans hκ').le).trans (hV0 p hp)
    have hU := hU0.mono fun N hN (χ : Fin m → Bool) (p : PlaneInputIndex) (hp : Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ m) =>
      (hZeroBound j L (U j (w N)) p hp.2.1 κ' (hκ.trans hκ').le).trans (hN.1 p hp)
    obtain ⟨hBound,hVBound,hVar⟩ := hUV i g j L hPos anchor (fun _ N => U j (w N))
      (fun _ => V j L) (fun _ => M j) (Z j L) hSideL hRat (hCutL hPos)
      (fun _ => hM j) hU hV (fun _ => hLim)
    simp only [dite_eq_left hPos]
    refine ⟨hVBound,hBound,hVar,?_⟩
    filter_upwards [hU0,hBound,hRegL hPos] with N hWords hPrice hGuards
    obtain ⟨hStop,hModes,hRegular,hVac⟩ := hGuards
    refine packet9MarkedWindowShell_read_hasSum_of_supportedPreparedJets (w N) g hm J anchor j hStop
      hJ (hRegular J) hModes (U j (w N)) e he hRegular hPrice hVac ?_ hWords.2
    intro f n legs col hEven hf hn
    exact wordFinite_of_torusMass (T L) (R j) κ' (hκ.trans hκ').le hf _
      ((hWords.1 ⟨f,n,legs,col⟩ ⟨hEven,hf,hn⟩).trans_lt (hM j _))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
