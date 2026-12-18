-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackRead
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinMask
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import TiltedIsing.Impl.Reference.PositionMaskedReads

/-! # Area-normalized terminal read of the signed earlier-join track -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Filter
open scoped ENNReal
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Read the joined insertion in inverse-area units at the receiving shell. -/
@[expose] noncomputable def earlierJoinTerminalRead (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (Y : Alg (irDim (packet7InitialRadius D) L)) : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ :=
  (((L : ℂ)^2)⁻¹ • (scalarPart.comp (nativeReceivingMixed D g L j Y))).comp
    (LinearMap.inr ℂ (Alg (irDim (packet7InitialRadius D) L)) (Alg (irDim (packet7InitialRadius D) L)))

/-- The joined scalar uses the field divisor of the native mixed read. -/
theorem earlierJoinTerminalRead_apply (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (Y z : Alg (irDim (packet7InitialRadius D) L)) :
    earlierJoinTerminalRead D g L j Y z =
      ((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j Y (0, z)) := rfl

private theorem earlierJoinTerminalRead_mask (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    (j : ℕ) (Y : Alg (irDim (packet7InitialRadius D) L)) (hVac : nativeReceivingVacuum D g L j ≠ 0)
    (z : Alg (irDim (packet7InitialRadius D) L)) :
    earlierJoinTerminalRead D g L j Y (nativeReceivingLowModeProjection (packet7InitialRadius D) L j z) =
      earlierJoinTerminalRead D g L j Y z := by
  let c := packet7InitialRadius D
  let Q := nativeReceivingLowModeProjection c L j
  have hIdem : Q (Q z) = Q z := by
    rw [show Q = _ from nativeReceivingLowModeProjection_eq c L j]
    exact torus_apply_idempotent _ (fun i => by split_ifs <;> simp) z
  change ((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j Y (0, Q z)) =
    ((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j Y (0, z))
  exact congrArg (fun a : ℂ => ((L : ℂ)^2)⁻¹ * a)
    (nativeReceivingJointTerminalScalar_eq_of_mask D g L j Y (Q z) z hVac hIdem)

/-- A masked coordinate read of the iterated track gives a signed
terminal sum over that same track, with the physical area divisor. -/
theorem nativeEarlierJoinTrack_terminal_hasSum_of_maskedRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {H : Type} (birth : H → NativeEarlierJoinWord 2) (start lag : ℕ)
    {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0)
    (q : Fin 2 → ℤ × ℤ) (x Y : Alg (irDim (packet7InitialRadius D) L))
    (hVac : nativeReceivingVacuum D g L (start+lag) ≠ 0) :
    let j := start+lag
    let c := packet7InitialRadius D
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L j
    let track := nativeEarlierJoinTrack birth D g L start ordinary lag
    let J := sourceRemainderEvolution (nativeReceivingTransfer D g L) start j x
    let read := earlierJoinTerminalRead D g L j Y
    (∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w q (track.2 a))))
      ((basis _).coord u (Q J))) →
    HasSum (fun a => read (earlierJoinEval w q (track.2 a))) (read J) := by
  classical
  intro j c w Q track J read hRows
  let E := earlierJoinTerminalRead D g L j Y
  have hMask (z : Alg (irDim c L)) : E (Q z) = E z :=
    earlierJoinTerminalRead_mask D g L j Y hVac z
  let F (a : track.1) := earlierJoinEval w q (track.2 a)
  have hCoord u (hu : ∀ Z, (basis _).coord u (Q Z) = (basis _).coord u Z) :
      HasSum (fun a => (basis _).coord u (F a)) ((basis _).coord u J) := by
    simpa only [F, hu] using hRows u
  have h : HasSum (fun a => read (F a)) (read (Q J)) :=
    hasSum_maskedRead_of_maskedCoordinates c L j F J hCoord read hMask
  rwa [hMask] at h

/-- The signed terminal scalar is the sum over the track propagated
from birth, using the same ordinary families at every receiving depth. -/
theorem selectedEarlierJoinTrack_terminal_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ θ Γ κ₀ : ℝ, 0 < δ ∧ 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let A j := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
    1 ≤ T →
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    ∀ {H : Type} (birth : H → NativeEarlierJoinWord 2) (start lag : ℕ)
      {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0)
      (q : Fin 2 → ℤ × ℤ) (x Y : Alg (irDim c L)) (κ ρ : ℝ) (e : ℝ≥0∞),
      0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
    (∀ z, ∏ l, finiteWindowTransferCharacter T z (q l) = 1) →
    parityMap _ x = x → (∀ z, nativeOrdinaryTranslate c L T z x = x) →
    (∀ k < start+lag, nativeReceivingVacuum D g L k ≠ 0) →
    nativeEarlierJoinFamilyMass birth T κ ρ (R start) < ⊤ →
    ENNReal.ofReal θ * e ≤ ENNReal.ofReal (1/4096 : ℝ) →
    (∀ n < lag, let j := start+n
      ‖nativeStepRatio D g j‖ ≤ 1/201 ∧ 1 ≤ R j * L ∧
      nativeEarlierJoinFamilyMass (ordinary j) T κ ρ (R j) ≤ e ∧
      Summable (fun r => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute (A j)) r)‖) ∧
      ∀ u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w Fin.elim0 (ordinary j a))))
        ((basis _).coord u (Q j (A j)))) →
    (∀ u, HasSum (fun a => (basis _).coord u (Q start (earlierJoinEval w q (birth a))))
      ((basis _).coord u (Q start x))) →
    nativeReceivingVacuum D g L (start+lag) ≠ 0 →
    let track := nativeEarlierJoinTrack birth D g L start ordinary lag
    let J := sourceRemainderEvolution (nativeReceivingTransfer D g L) start (start+lag) x
    let read := earlierJoinTerminalRead D g L (start+lag) Y
    HasSum (fun a => read (earlierJoinEval w q (track.2 a))) (read J) := by
  obtain ⟨δ, hδ, hTrack⟩ := selectedEarlierJoinTrack_masked_hasSum P
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hPrice⟩ := selectedNativeEarlierJoinTrack_mass_le P
  refine ⟨δ, θ, Γ, κ₀, hδ, hθ, hΓ, hκ₀, ?_⟩
  intro i g hg L hL D c T w Q R V A hSide hUV H birth start lag I ordinary q x Y κ ρ e hκ hκ₀'
    hρΓ hq hx hChar hIR hBirthMass hSmall hGuards hBirth hVac
  letI : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  have hρ : 0 < ρ := (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have he : e < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    (hSmall.trans_lt ENNReal.ofReal_lt_top).ne (ENNReal.ofReal_pos.mpr hθ).ne'
  have hOrd n (hn : n < lag) := hGuards n hn
  have hMass n (hn : n ≤ lag) :
      nativeEarlierJoinFamilyMass (nativeEarlierJoinTrack birth D g L start ordinary n).2
        T κ ρ (R (start+n)) < ⊤ := by
    refine (hPrice i g L hL κ ρ hκ hκ₀' hρΓ birth start n ordinary e hBirthMass hSmall
      (fun k hk => ?_)).trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hBirthMass)
    obtain ⟨hz, hs, hm, _⟩ := hOrd k (lt_of_lt_of_le hk hn)
    exact ⟨hz, hs, hm⟩
  have hRead := hTrack i g hg L hL hSide hUV birth start lag ordinary q x κ ρ hκ hρ hq hx hChar hIR
    (fun n hn => by
      obtain ⟨hz, _, hm, hLog, hr⟩ := hOrd n hn
      exact ⟨hz.trans (by norm_num), hLog, hm.trans_lt he, hr⟩) hMass hBirth
  exact nativeEarlierJoinTrack_terminal_hasSum_of_maskedRead D g L hL birth start lag ordinary q x Y hVac hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
