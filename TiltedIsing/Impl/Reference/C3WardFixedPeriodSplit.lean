-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardFixedPeriod
import all TiltedIsing.Impl.Reference.C3WardEven
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic.Abel

/-! # The UV-first tested Ward split at any guarded stop -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TwoBlock

private theorem wardCoordLimits_of_evenPositive {m : ℕ} (A : ℤ → Alg m)
    (hEven : ∀ N, wardSign m (A N) = A N)
    (hScalar : ∀ᶠ N in atTop, scalarPart (A N) = 0)
    (hPos : ∀ S : Finset (Fin (4*m)), 2 ≤ S.card → Even S.card →
      ∃ d, Tendsto (fun N => (basis m).coord S (A N)) atTop (𝓝 d)) :
    ∀ S, ∃ d, Tendsto (fun N => (basis m).coord S (A N)) atTop (𝓝 d) := by
  intro S
  by_cases hS : S = ∅
  · subst S
    exact ⟨0, tendsto_const_nhds.congr' (hScalar.mono fun N hN => hN.symm)⟩
  by_cases hE : Even S.card
  · have h₂ : 2 ≤ S.card := by
      obtain ⟨k,hk⟩ := hE
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      omega
    exact hPos S h₂ hE
  · exact ⟨0, tendsto_const_nhds.congr fun N => (wardSign_even_coord (hEven N) S hE).symm⟩

private theorem wardLogInsertion_scalarPart_zero {m : ℕ} (W B : Alg m) :
    scalarPart (gmt20NativeLogInsertion W B) = 0 := by
  unfold gmt20NativeLogInsertion
  rw [map_sub, scalarPart_algebraMap, sub_self]

private theorem wardEventually_atTop_int_of_nat {p : ℤ → Prop}
    (h : ∀ᶠ N : ℕ in atTop, p N) : ∀ᶠ N : ℤ in atTop, p N := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (n : ℤ)] with N hN
  have hN₀ : 0 ≤ N := (Int.natCast_nonneg n).trans hN
  have hLe : n ≤ N.toNat := by
    exact_mod_cast hN.trans_eq (Int.toNat_of_nonneg hN₀).symm
  simpa only [Int.toNat_of_nonneg hN₀] using hn N.toNat hLe

/-- At fixed period the UV scalar, including its contact, has a limit
given by subtracting the actual limiting zero-stop terminal from the
full tested limit. The same UV scalar therefore enters every guarded
prefix of the proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]. Only the positive
even exterior coordinates require limits. The two labels are independent. -/
theorem packet7C3WardFixedPeriod_split_of_fullLimit_and_coordinateLimits
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ) (value : ℂ) (H : ℕ) :
    let a₁ := packet7C3WardPeriodizedFourier G L Jhat₁
    let a₂ := packet7C3WardPeriodizedFourier G L Jhat₂
    let W N := packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂
    let W' N := packet7C3WardZeroStopWeights G g L N ω₁ ω₂ Jhat₁ Jhat₂
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂
    let z k := P.scalarRatio (GMT20Parameters.limitLocalValues c (V k))
    let T k := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L k) (V k L) (A k)
    let uv := limUnder atTop fun N : ℕ => scalarPart (W' N).1.mixedLog
    (∀ S, 2 ≤ S.card → Even S.card → ∃ d, Tendsto (fun N => (basis _).coord S (logNormalized (W N).ordinary)) atTop (𝓝 d)) →
    (∀ S, 2 ≤ S.card → Even S.card → ∃ d, Tendsto (fun N => (basis _).coord S (W N).normalizedMarks.1) atTop (𝓝 d)) →
    (∀ S, 2 ≤ S.card → Even S.card → ∃ d, Tendsto (fun N => (basis _).coord S (W N).normalizedMarks.2.1) atTop (𝓝 d)) →
    (∀ S, 2 ≤ S.card → Even S.card → ∃ d, Tendsto (fun N => (basis _).coord S (W N).normalizedMarks.2.2) atTop (𝓝 d)) →
    (∀ᶠ N : ℕ in atTop, scalarPart (W N).ordinary ≠ 0) →
    (∀ k < H, ‖z k‖ < 1 ∧ scalarPart (packet7C3WardAbsorbedWeight G g L k (A k)).ordinary ≠ 0) →
    (∀ k ≤ H, scalarPart (T k).ordinary ≠ 0) →
    Tendsto (fun N => scalarPart (W' N).1.mixedLog + scalarPart (W' N).2.mixedLog) atTop (𝓝 value) →
    Tendsto (fun N => scalarPart (W' N).1.mixedLog) atTop (𝓝 uv) ∧
      value = uv + (∑ k ∈ Finset.range H, packet7C3WardTestedShellScalar G g L ω₁ ω₂ a₁ a₂ k) +
        packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ H := by
  intro a₁ a₂ W W' P c V A z T uv hOrd hLeft hRight hMixed hUV₀ hShell hT hFull
  have hUV : ∀ᶠ N : ℤ in atTop, scalarPart (W N).ordinary ≠ 0 := wardEventually_atTop_int_of_nat hUV₀
  let t := packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ 0
  have hEven (N : ℤ) := wardSign_uvWeight G g L N ω₁ ω₂ a₁ a₂
  have hMarks (N : ℤ) := wardSign_marks (W N) (hEven N).1 (hEven N).2.1
    (hEven N).2.2.1 (hEven N).2.2.2
  have hOrd' := wardCoordLimits_of_evenPositive (fun N => logNormalized (W N).ordinary)
    (fun N => wardSign_log _ (hEven N).1) (hUV.mono fun _ hN => scalarPart_logNormalized hN) hOrd
  have hLeft' := wardCoordLimits_of_evenPositive (fun N => (W N).normalizedMarks.1)
    (fun N => (hMarks N).1)
    (Eventually.of_forall fun N => wardLogInsertion_scalarPart_zero (W N).ordinary (W N).left) hLeft
  have hRight' := wardCoordLimits_of_evenPositive (fun N => (W N).normalizedMarks.2.1)
    (fun N => (hMarks N).2.1)
    (Eventually.of_forall fun N => wardLogInsertion_scalarPart_zero (W N).ordinary (W N).right) hRight
  have hMixed' := wardCoordLimits_of_evenPositive (fun N => (W N).normalizedMarks.2.2)
    (fun N => (hMarks N).2.2)
    (Eventually.of_forall fun N => by
      change scalarPart ((W N).mixedLog - algebraMap ℂ _ (scalarPart (W N).mixedLog)) = 0
      rw [map_sub, scalarPart_algebraMap, sub_self]) hMixed
  have hTerm := packet7C3WardZeroStop_terminal_tendsto_of_coordinateLimits
    G g L ω₁ ω₂ Jhat₁ Jhat₂ hOrd' hLeft' hRight' hMixed' (hT 0 (Nat.zero_le _))
  have hDiff : Tendsto (fun N => scalarPart (W' N).1.mixedLog) atTop (𝓝 (value - t)) :=
    (hFull.sub hTerm).congr fun N => add_sub_cancel_right _ _
  have huv : uv = value - t := hDiff.limUnder_eq
  have hPrefix := packet7C3WardTestedTerminal_eq_prefix_add_of_guards
    G g L hL ω₁ ω₂ a₁ a₂ H hUV hShell hT
  refine ⟨huv.symm ▸ hDiff, ?_⟩
  rw [huv]
  rw [show t = _ from hPrefix]
  abel

end TiltedIsing.Impl.Reference
