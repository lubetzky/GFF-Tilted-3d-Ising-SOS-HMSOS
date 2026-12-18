-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
import Mathlib.Tactic

/-! # The `lem:reference-terminal-tail` implies the clause

Proof, for the statement of `ReferenceTerminalTailRepaired.lean`,
of the implication to the clause `Packet8ReferenceTerminalTailClause` (`ReferenceRunBilinear.lean`; its form `Packet8ReferenceTerminalTailClauseSmall`,
`ReferenceTerminalTailSmall.lean`). The file cannot be imported here; the clause is the
mirror `Packet9TerminalTailClause` of `ReferenceTerminalTailClause.lean` (same text, compiled
there; the current text of the clause is unchanged since that mirror was made).

* `packet9TerminalTailClause_of_tailU`: `Packet9ReferenceTerminalTailU D → ∃ g₀ r₀ > 0, ∀ real
 |g| < g₀, ∀ 0 < r ≤ r₀, Packet9TerminalTailClause D g (packet9FourierSupportedPairs r)`.
 This is the conclusion shape of `Packet8ReferenceTerminalTailClauseSmall D g₀ r₀`. PROVEN UNDER
 FURTHER ASSUMPTIONS: it is an implication from the unproved Prop `Packet9ReferenceTerminalTailU D`.
* **Which variant the clause needs.** Variant (ii) (`Packet9TerminalUVOnU`) suffices. The clause
 needs from the lemma: R1 shell analyticity at `m = 4` for every pair, eventual in the period
 (the common clause);
 R2 shells at `m = 2` (`Packet9TerminalPlaneTail`, common); R2 ultraviolet scalar at `m = 2` on `U`
 (`Packet9PlaneUVLimit`, in `Packet9InfraredSumAt` at `m = 2`, in both variants); and R1 ULTRAVIOLET
 at `m = 4` on `U`: `ContDiffAt ℂ 2` of the function `t ↦ packet9UVScalarFun D g (⋯) L t` for a
 four-source list supported in `U`, i.e. `Packet9UVAnalytic` at `m = 4`. The last item is supplied by
 variant (ii) (`Packet9InfraredSumAt` at `m = 4` on `U`), and NOT by variant (i), whose `m ≥ 3`
 conclusion `Packet9InfraredSumDFAt` is about the derivative-first scalar and asserts no
 differentiability of the function `t ↦ S_UV(t)`. So with variant (i) the clause needs one more
 input, exactly `Packet9UVAnalytic` for four-source lists with Fourier support in a small disc
 (`packet9TerminalTailClause_of_tailDF_of_uvAnalytic`, PROVEN UNDER FURTHER ASSUMPTIONS: the
 hypothesis `hUV` is that input, a conditional helper and not a source result).
* What neither implication gives: any `g` with `|g| ≥ g₀` (the clause asserts no smallness, the
 consumer places `g` in the range) and, for the `S := packet8TestPairs r`, the inclusion into
 `packet9FourierSupportedPairs r'` (proved on the side,
 `packet8TestPairs_subset_fourierSupportedPairs`, with `r' = r`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Grassmann
open TiltedIsing.Impl.Reference

/-- A pair with Fourier support in the disc of radius `r` gives a four-source list with Fourier
support in that disc (each slot is `J₁`, `J₂` or `0`). -/
theorem packet9FourierSupportedIn_four {r : ℝ} {J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)}
    (h : (J₁, J₂) ∈ packet9FourierSupportedPairs r) :
    Packet9FourierSupportedIn r (packet9FourProfiles J₁ J₂) := by
  intro i ω k hk
  have h1 := h 0 ω k hk
  have h2 := h 1 ω k hk
  change 𝓕 ((J₁ : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ) _ = 0 at h1
  change 𝓕 ((J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ) _ = 0 at h2
  have hz : ∀ x, 𝓕 (((0 : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ)) x = 0 := by
    intro x; simp [Real.fourier_eq]
  fin_cases i <;> cases ω <;> first | exact h1 | exact h2 | exact hz _

/-- **The lemma, variant (ii), implies the clause.** PROVEN UNDER FURTHER
ASSUMPTIONS: it is an implication from the unproved Prop `Packet9ReferenceTerminalTailU D`. There are
`g₀, r₀ > 0` such that for every real `|g| < g₀` and every `0 < r ≤ r₀` the clause
`Packet9TerminalTailClause` holds on the pairs of Schwartz profiles with Fourier support in the disc
of radius `r`. Gives: R1 shells for every pair (common shell half, `m = 4`), R1 ultraviolet on `U`
(`Packet9InfraredSumAt`, `m = 4`), R2 shells for every pair (plane tail, `m = 2`), R2 ultraviolet on
`U` (`Packet9InfraredSumAt`, `m = 2`). -/
theorem packet9TerminalTailClause_of_tailU {D : AdaptedInfraredCutoffData}
    (h : Packet9ReferenceTerminalTailU D) :
    ∃ g₀ r₀ : ℝ, 0 < g₀ ∧ 0 < r₀ ∧ ∀ g : ℝ, |g| < g₀ → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      Packet9TerminalTailClause D g (packet9FourierSupportedPairs r) := by
  obtain ⟨g₀, hg₀, ⟨-, hShell, hTail, -⟩, hU⟩ := h
  obtain ⟨r₂, hr₂, h2⟩ := hU 2 le_rfl
  obtain ⟨r₄, hr₄, h4⟩ := hU 4 (by norm_num)
  obtain ⟨C, -, hC⟩ := hTail 2 le_rfl
  refine ⟨g₀, min r₂ r₄, hg₀, lt_min hr₂ hr₄, fun g hg r hr hrr J₁ J₂ hJ => ?_⟩
  have hr2 : r ≤ r₂ := hrr.trans (min_le_left _ _)
  have hr4 : r ≤ r₄ := hrr.trans (min_le_right _ _)
  have hSA := (h4 g hg r hr hr4 (packet9FourProfiles J₁ J₂)
    (packet9FourierSupportedIn_four hJ)).1
  have hShellA := hShell g hg 4 (packet9FourProfiles J₁ J₂) (by norm_num)
  refine ⟨⟨fun j => ?_, ?_⟩, fun ω₁ ω₂ => ⟨fun j => ?_, ?_⟩⟩
  · filter_upwards [packet9TorusSize_eventually D] with L hL
    exact (hShellA L hL j).contDiffAt
  · filter_upwards [packet9TorusSize_eventually D] with L hL
    exact (hSA L hL).1.contDiffAt
  · exact (hC g hg (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂)).1 j
  · exact (h2 g hg r hr hr2
      (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂)
      (packet9FourierSupportedIn_labelled hJ ω₁ ω₂)).2.2.2.1

/-- **The lemma, variant (i), implies the clause given one further input.**
PROVEN UNDER FURTHER ASSUMPTIONS: it assumes the unproved Prop `Packet9ReferenceTerminalTailDF D` and
the hypothesis `hUV`, the ultraviolet half `Packet9UVAnalytic` of bridge (B1) for four-source lists
with Fourier support in a small disc, which variant (i) does not provide (it is what variant (ii)
asserts at `m = 4`). `hUV` is a conditional helper hypothesis, not a source result. Under it the
conclusion is that of `packet9TerminalTailClause_of_tailU`. -/
theorem packet9TerminalTailClause_of_tailDF_of_uvAnalytic {D : AdaptedInfraredCutoffData}
    (h : Packet9ReferenceTerminalTailDF D)
    (hUV : ∃ g₁ r₁ : ℝ, 0 < g₁ ∧ 0 < r₁ ∧ ∀ g : ℝ, |g| < g₁ → ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ∀ J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ), (J₁, J₂) ∈ packet9FourierSupportedPairs r →
        Packet9UVAnalytic D g (packet9FourProfiles J₁ J₂)) :
    ∃ g₀ r₀ : ℝ, 0 < g₀ ∧ 0 < r₀ ∧ ∀ g : ℝ, |g| < g₀ → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      Packet9TerminalTailClause D g (packet9FourierSupportedPairs r) := by
  obtain ⟨g₀, hg₀, ⟨-, hShell, hTail, -⟩, -, ⟨r₂, hr₂, h2⟩⟩ := h
  obtain ⟨g₁, r₁, hg₁, hr₁, hA⟩ := hUV
  obtain ⟨C, -, hC⟩ := hTail 2 le_rfl
  refine ⟨min g₀ g₁, min r₂ r₁, lt_min hg₀ hg₁, lt_min hr₂ hr₁, fun g hg r hr hrr J₁ J₂ hJ => ?_⟩
  have hgA : |g| < g₀ := hg.trans_le (min_le_left _ _)
  have hgB : |g| < g₁ := hg.trans_le (min_le_right _ _)
  have hr2 : r ≤ r₂ := hrr.trans (min_le_left _ _)
  have hr1 : r ≤ r₁ := hrr.trans (min_le_right _ _)
  have hSA := hA g hgB r hr hr1 J₁ J₂ hJ
  have hShellA := hShell g hgA 4 (packet9FourProfiles J₁ J₂) (by norm_num)
  refine ⟨⟨fun j => ?_, ?_⟩, fun ω₁ ω₂ => ⟨fun j => ?_, ?_⟩⟩
  · filter_upwards [packet9TorusSize_eventually D] with L hL
    exact (hShellA L hL j).contDiffAt
  · filter_upwards [packet9TorusSize_eventually D] with L hL
    exact (hSA L hL).contDiffAt
  · exact (hC g hgA (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂)).1 j
  · exact (h2 g hgA r hr hr2
      (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂)
      (packet9FourierSupportedIn_labelled hJ ω₁ ω₂)).2.2.2.1

end TiltedIsing.Impl.RG.Weak51
