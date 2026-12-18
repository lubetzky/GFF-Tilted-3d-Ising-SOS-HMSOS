-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.CenteredReceivingMemory
import Mathlib.Tactic

/-! # The lag bound of the native one-source recursion from the per-scale path gain

The lags of `nativeComplexDensity_succ_of_receiving_limits` are limits of the
finite-volume receiving columns. A lag bound at rate `θ^l` therefore follows
from the same finite-volume bound, eventually in the period. Combined with
`nativeReceivingLag_le_of_centered_oneStep`, the bound `A‖g‖·decay(3/4)^l`
(the proof of Proposition 5.50 [`thm:sharp-source-flow`]) reduces to the per-scale gain `decay(3/4)` of the
trimmed one-source remainder on centered inputs, the path reserve of
`lem:marked-source-comparison` (Lemma 5.32 [`lem:marked-source-comparison`]) and `prop:source-flow-bound`
(Proposition 5.31 [`prop:source-flow-bound`]), together with the readout, birth and initial estimates. -/

public section

open Filter Finset
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- A finite-volume column bound, eventually in the period, passes to the
lags of the limiting recursion at the same rate. -/
theorem nativeLag_le_of_eventually_column_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {k : ℕ → ℕ → ℂ} {u : ℕ → ℂ}
    {C θ : ℝ}
    (hk : ∀ j t, t ≤ j → Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t) atTop
      (𝓝 (k j t)))
    (hu : ∀ j, Tendsto (fun L : ℝ => nativeInitialColumn D g w L j) atTop (𝓝 (u j)))
    (hcol : ∀ j t, t ≤ j → ∀ᶠ L : ℝ in atTop,
      ‖nativeBirthColumn D g w L j t +
          (if t = 0 then nativeInitialColumn D g w L j else 0)‖ ≤ C * θ ^ (j - t))
    (j l : ℕ) (hl : l ≤ j) :
    ‖k j (j - l) + (if l = j then u j else 0)‖ ≤ C * θ ^ l := by
  have ht : j - l ≤ j := Nat.sub_le j l
  have hiff : (l = j) ↔ (j - l = 0) := by omega
  have hlim : Tendsto (fun L : ℝ => nativeBirthColumn D g w L j (j - l) +
      (if j - l = 0 then nativeInitialColumn D g w L j else 0)) atTop
      (𝓝 (k j (j - l) + (if l = j then u j else 0))) := by
    by_cases h : l = j
    · simpa [h] using (hk j (j - l) ht).add (hu j)
    · have h' : ¬ j - l = 0 := fun h0 => h (hiff.mpr h0)
      simpa [h, h'] using hk j (j - l) ht
  have hpow : j - (j - l) = l := by omega
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [hcol j (j - l) ht] with L hL
  simpa [hpow] using hL

/-- **Conditional helper.** The lag bound of the native recursion at rate
`decay(3/4)`, from the per-scale gain of the trimmed remainder on centered
inputs (`hstep`), the centered readout, the birth, local and initial
estimates, all with constants independent of the period. -/
theorem nativeLag_le_of_centered_oneStep_eventually
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {k : ℕ → ℕ → ℂ} {u : ℕ → ℂ}
    {A B I : ℝ} (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hk : ∀ j t, t ≤ j → Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t) atTop
      (𝓝 (k j t)))
    (hu : ∀ j, Tendsto (fun L : ℝ => nativeInitialColumn D g w L j) atTop (𝓝 (u j)))
    (hdiv : ∀ j, nativeDivisor D g j ≠ 0)
    (hgain : ∀ᶠ L : ℝ in atTop, 0 < L ∧
      ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L ∧
      ∃ size : ℕ → Alg (irDim (packet7InitialRadius D) L) → ℝ,
        let T := nativeReceivingTransfer D g L
        let R := nativeReceivingRemainder D g w L
        let read := nativeOutgoingProbe D g w L
        let unit := nativeSourceUnit D g w L
        let X₀ := nativeCalibratedInsertion D g w L 0 -
          nativeFiniteDensity D g w L 0 • unit 0
        (∀ j x, read j x = 0 → size (j + 1) (R j x) ≤ decay (3 / 4) * size j x) ∧
        (∀ j x, read j x = 0 → ‖read (j + 1) (T j x)‖ ≤ B * size j x) ∧
        (∀ j, size (j + 1) (R j (unit j)) ≤ A * ‖g‖) ∧
        (∀ j, ‖read (j + 1) (T j (unit j)) - nativeCarry D j g‖ ≤ A * ‖g‖) ∧
        size 0 X₀ ≤ I * ‖g‖)
    (j l : ℕ) (hl : l ≤ j) :
    ‖k j (j - l) + (if l = j then u j else 0)‖ ≤
      (max A (B * A / decay (3 / 4)) + B * I) * ‖g‖ * decay (3 / 4) ^ l := by
  refine nativeLag_le_of_eventually_column_le D g w hk hu (fun j t ht => ?_) j l hl
  filter_upwards [hgain] with L ⟨hL, hn, size, hstep, hread, hbirth, hlocal, hinit⟩
  exact nativeReceivingLag_le_of_centered_oneStep D g w hL hn hdiv size hB hI
    hstep hread hbirth hlocal hinit j t ht

end TiltedIsing.Impl.Reference.Packet7R1
