-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardSelectedPrefixVolume
import Mathlib.Tactic

/-! # Removing the Ward stop using the signed absorbed prefix -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

/-- A guarded prefix-plus-terminal volume limit and the signed shell
volume limits determine the terminal at each fixed stop. A bound on the
finite-period tested terminal, eventually in the period at each stop,
suffices for sending the stop to infinity. The two source labels and
the UV scalar are retained (the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem packet7C3WardTestedShellSum_eq_of_prefixVolumes_and_terminalBound
    (G : TiltedIsing.Impl.RG.AdaptedInfraredCutoffData) (g : ℂ) (ω₁ ω₂ : ℤˣ)
    (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ) (value uv : ℂ) (shell : ℕ → ℂ) (tail : ℕ → ℝ) :
    let a₁ L := packet7C3WardPeriodizedFourier G L Jhat₁
    let a₂ L := packet7C3WardPeriodizedFourier G L Jhat₂
    let S (L : Set.Ici (1 : ℝ)) :=
      packet7C3WardTestedShellScalar G g L.val ω₁ ω₂ (a₁ L.val) (a₂ L.val)
    let T (L : Set.Ici (1 : ℝ)) :=
      packet7C3WardTestedTerminalScalar G g L.val ω₁ ω₂ (a₁ L.val) (a₂ L.val)
    (∀ j, Tendsto (fun L => S L j) atTop (𝓝 (shell j))) →
    (∀ H, Tendsto (fun L => (∑ j ∈ Finset.range H, S L j) + T L H) atTop (𝓝 (value - uv))) →
    (∀ H, ∀ᶠ L in atTop, ‖T L H‖ ≤ tail H) →
    Tendsto tail atTop (𝓝 0) → Summable (fun j => ‖shell j‖) →
    (∀ H, Tendsto (fun L => T L H) atTop (𝓝 ((value - uv) - ∑ j ∈ Finset.range H, shell j))) ∧
      HasSum shell (value - uv) ∧ uv + (∑' j, shell j) = value := by
  intro a₁ a₂ S T hShell hPrefix hBound hTail hSum
  have hPartial (H : ℕ) :
      Tendsto (fun L => ∑ j ∈ Finset.range H, S L j) atTop
        (𝓝 (∑ j ∈ Finset.range H, shell j)) :=
    tendsto_finsetSum (Finset.range H) fun j _ => hShell j
  have hTerminal (H : ℕ) :
      Tendsto (fun L => T L H) atTop (𝓝 ((value - uv) - ∑ j ∈ Finset.range H, shell j)) := by
    simpa only [add_sub_cancel_left] using (hPrefix H).sub (hPartial H)
  have hErr (H : ℕ) : ‖(∑ j ∈ Finset.range H, shell j) - (value - uv)‖ ≤ tail H := by
    rw [norm_sub_rev]
    exact le_of_tendsto (hTerminal H).norm (hBound H)
  have hLimit : Tendsto (fun H => ∑ j ∈ Finset.range H, shell j) atTop (𝓝 (value - uv)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hErr hTail
  have hHas := (hasSum_iff_tendsto_nat_of_summable_norm hSum).mpr hLimit
  refine ⟨hTerminal, hHas, ?_⟩
  rw [hHas.tsum_eq]
  abel

end TiltedIsing.Impl.Reference
