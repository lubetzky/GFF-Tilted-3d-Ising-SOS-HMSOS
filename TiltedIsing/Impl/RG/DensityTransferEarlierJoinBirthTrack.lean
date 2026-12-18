-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackPrice
import all TiltedIsing.Impl.RG.DensityTransferHistoryRouting
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock PlaneContract
open TiltedIsing.Impl.Grassmann

/-- A signed birth at the successor of a native creation shell, with
the charge, parity and volume-weighted read used by the later track. -/
@[expose] def NativeEarlierJoinBirthOnVolume
    (window : Window) (j : ℕ) (κ ρ : ℝ) (q : Fin 2 → ℤ × ℤ)
    (J : Alg (irDim (packet7InitialRadius window.D) window.L)) (B : ℝ≥0∞) : Prop :=
  let c := packet7InitialRadius window.D
  let T := c/2*window.L
  let Q := nativeReceivingLowModeProjection c window.L (j+1)
  ∃ (H : Type) (words : H → NativeEarlierJoinWord 2),
    nativeEarlierJoinFamilyMass words T κ ρ (((2 : ℝ)^j)⁻¹/2) ≤ B ∧
    parityMap _ J = J ∧ (∀ z, nativeOrdinaryTranslate c window.L T z J = J) ∧
    ∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval window q (words a))))
      ((basis _).coord u (Q J))

private theorem oppositeBirthCharacters_prod_eq_one
    (T : ℝ) (z : ℝ × ℝ) (n : ℤ × ℤ) :
    (∏ l : Fin 2, finiteWindowTransferCharacter T z (if l = 0 then -n else n)) = 1 := by
  have hmode : packet7C3WardPeriodicMode T (-n) = -packet7C3WardPeriodicMode T n := by
    ext <;> simp [packet7C3WardPeriodicMode, mul_neg]
  rw [Fin.prod_univ_two]
  simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  apply inv_injective
  rw [mul_inv, finiteWindowTransferCharacter_inv_eq_fourier,
    finiteWindowTransferCharacter_inv_eq_fourier, hmode, ← Complex.exp_add, inv_one]
  rw [show Complex.I * (dot (-packet7C3WardPeriodicMode T n) z : ℂ) +
      Complex.I * (dot (packet7C3WardPeriodicMode T n) z : ℂ) = 0 by
    simp only [dot, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring, Complex.exp_zero]

/-- The signed successor birth is the initial family of the native lag
track. Its budget supplies the area-normalized terminal price. -/
theorem selectedEarlierJoinBirth_trackTerminal_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ Θ ρ₀ κ₀ : ℝ, 0 < δ ∧ 0 < Θ ∧ 0 < ρ₀ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let window : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let V := p8Exponent D g L
    1 ≤ T →
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    ∀ (j lag : ℕ) {I : ℕ → Type} (ordinary : ∀ k, I k → NativeEarlierJoinWord 0)
      (n : ℤ × ℤ) (J Y : Alg (irDim c L)) (κ ρ : ℝ) (e M : ℝ≥0∞),
    let start := j+1
    let stop := start+lag
    let q (l : Fin 2) := if l = 0 then n else -n
    0 ≤ κ → κ ≤ κ₀ → ρ₀ ≤ ρ →
    (∀ k ≤ stop, nativeReceivingVacuum D g L k ≠ 0) →
    M < ⊤ → NativeEarlierJoinBirthOnVolume window j κ ρ q J M →
    ENNReal.ofReal Θ * e ≤ ENNReal.ofReal (1/4096 : ℝ) →
    (∀ k ≤ lag, let t := start+k
      ‖nativeStepRatio D g t‖ ≤ 1/201 ∧ 1 ≤ R t * L ∧
      nativeEarlierJoinFamilyMass (ordinary t) T κ ρ (R t) ≤ e ∧
      (∀ u, HasSum (fun a => (basis _).coord u (Q t (earlierJoinEval window Fin.elim0 (ordinary t a))))
        ((basis _).coord u (Q t (V t))))) →
    (∀ k < lag, Summable (fun r => ‖scalarPart
      (stepLogCoefficient (nativeReceivingCovariance D g L (start+k)) (substitute (V (start+k))) r)‖)) →
    scalarPart (substitute (V stop)) = 0 →
    Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick (nativeReceivingCovariance D g L stop))
        (substitute (V stop))) t‖) →
    ‖earlierJoinTerminalRead D g L stop Y
      (sourceRemainderEvolution (nativeReceivingTransfer D g L) start stop J)‖ ≤
      (M.toReal / 2) * (9/16 : ℝ)^lag := by
  obtain ⟨δ, Θ, ρ₀, κ₀, hδ, hΘ, hρ₀, hκ₀, hTrack⟩ :=
    selectedEarlierJoinTrack_terminal_enorm_le_of_receivingRows P
  refine ⟨δ, Θ, ρ₀, κ₀, hδ, hΘ, hρ₀, hκ₀, ?_⟩
  intro i g hg L hL D c T window Q R V hSide hUV j lag I ordinary n J Y κ ρ e M start stop q
    hκ hcap hρ hVac hM hBirth hSmall hRows hLogs hZero hLog
  obtain ⟨H, birth, hMass, hEven, hNeutral, hRead⟩ := hBirth
  have hRadius : R start = R j / 2 := by
    simp only [R, start, pow_succ, mul_inv, div_eq_mul_inv]
  have hq (l : Fin 2) : (if l = 0 then -(-n) else -n) = q l := by simp [q]
  refine hTrack i g hg L hL hSide hUV birth start lag ordinary (-n) J Y κ ρ e M
    hκ hcap hρ (fun z => ?_) hEven hNeutral hVac hM ?_ hSmall hRows hLogs ?_ hZero hLog
  · simpa only [hq, neg_neg, q] using oppositeBirthCharacters_prod_eq_one T z (-n)
  · change nativeEarlierJoinFamilyMass birth T κ ρ (R start) ≤ M
    rw [hRadius]
    exact hMass
  · simpa only [hq] using hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
