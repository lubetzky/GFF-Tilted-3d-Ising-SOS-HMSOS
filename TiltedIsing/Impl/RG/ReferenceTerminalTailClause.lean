-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTail
import Mathlib.Tactic

/-! # `lem:reference-terminal-tail` implies the terminal-tail clause

The clause `Packet8ReferenceTerminalTailClause D g S` (`ReferenceRunBilinear.lean`) is
mirrored here (`Packet9TerminalTailClause`: same text, with the `packet8SignedShellScalar`,
`packet8SignedUVScalar`, `packet8FourProfiles`, `packet8CoupledProfiles` replaced by their
definitional equals `packet9ShellScalarFun`, `packet9UVScalarFun`, `packet9FourProfiles`,
`packet9CoupledProfiles`; the first two are `rfl` by unfolding), and the implication
`packet9TerminalTailClause_of_terminalTail` is PROVEN (compiled) from the Prop
`Packet9ReferenceTerminalTail D` (a statement, not a result):

 `Packet9ReferenceTerminalTail D` ⟹ `∃ g₀ r₀ > 0`, for every real `|g| < g₀` and every `0 < r ≤ r₀`,
 `Packet9TerminalTailClause D g (packet9FourierSupportedPairs r)`.

The theorem is conditional on the (unproved) statement. What it does and does not give, exactly:

* (R1) is given for EVERY Schwartz pair (clause 2 for `m = 4 ≥ 3`, bridge B1 `Packet9SourceAnalytic`:
 analytic, hence `C²`, at `t = 0` for every torus size `≥ 8`, which is eventually in `L`).
* (R2), shells, is given for every Schwartz pair (clause 3, `m = 2`, `Packet9PlaneShellLimits`).
* (R2), UV scalar, is given only for pairs whose Fourier transforms vanish outside the disc of radius
 `r ≤ r₀` (clause 2 for `m = 2`, `Packet9PlaneUVLimit`; the lemma gives `m = 2` only on the small
 ball `U`, Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
* It is given only for REAL `|g| < g₀` (the lemma's "sufficiently small real `|g|`", Lemma 5.51 [`lem:reference-terminal-tail`]), while
 the clause asserts no smallness of `g`: the consumer must place `g` in `|g| < g₀`.

For the `S := packet8TestPairs r` the remaining bridge is the inclusion
`packet8TestPairs r ⊆ packet9FourierSupportedPairs r'` for some `r' ≤ r₀` (the test profiles of
the proof of Proposition 5.50 [`thm:sharp-source-flow`] have Fourier transforms supported in `tsupport ψ ∪ tsupport Ĵ₂ ⊆ U`, and the ball
`U` of radius `r` lies in the Euclidean disc of radius `√2 r`), which involves the definitions
and is theirs to prove.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Grassmann
open TiltedIsing.Impl.Reference

/-- The four-source list `(1,+), (1,-), (2,+), (2,-)`: source `(i, w)` carries `J_i` in the chirality
slot `w` and `0` in the other (the definition of the `packet8FourProfiles`). -/
noncomputable def packet9FourProfiles (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) :
    Fin 4 → Bool → 𝓢(ReferenceSamplingPlane, ℂ) :=
  ![fun ω => if ω = true then J₁ else 0, fun ω => if ω = false then J₁ else 0,
    fun ω => if ω = true then J₂ else 0, fun ω => if ω = false then J₂ else 0]

/-- The pairs of Schwartz profiles with Fourier transforms vanishing outside the disc of radius `r`
(the small momentum ball `U`). -/
def packet9FourierSupportedPairs (r : ℝ) :
    Set (𝓢(ReferenceSamplingPlane, ℂ) × 𝓢(ReferenceSamplingPlane, ℂ)) :=
  {p | Packet9FourierSupportedIn r ![fun _ => p.1, fun _ => p.2]}

/-- **The clause ** (`Packet8ReferenceTerminalTailClause`, `ReferenceRunBilinear.lean`),
mirrored. (R1) the four-source finite-torus scalars (every shell `j` and the UV scalar) are `C²` at
`t = 0` eventually in `L`; (R2) for each labelled chirality pair the mixed derivatives of the
labelled two-source scalars converge as `L → ∞` to `packet9PlaneShell` and `packet9PlaneUVScalar`. -/
def Packet9TerminalTailClause (D : AdaptedInfraredCutoffData) (g : ℝ)
    (S : Set (𝓢(ReferenceSamplingPlane, ℂ) × 𝓢(ReferenceSamplingPlane, ℂ))) : Prop :=
  ∀ J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ), (J₁, J₂) ∈ S →
    ((∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
        ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
          packet9ShellScalarFun D g (packet9FourProfiles J₁ J₂) j L t) 0) ∧
      ∀ᶠ L : ℝ in atTop,
        ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
          packet9UVScalarFun D g (packet9FourProfiles J₁ J₂) L t) 0) ∧
    ∀ ω₁ ω₂ : Bool,
      (∀ j : ℕ, Tendsto (fun L : ℝ => gmt20MixedDerivative fun t =>
          packet9ShellScalarFun D g
            (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j L t) atTop
        (𝓝 (packet9PlaneShell D g
          (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j))) ∧
      Tendsto (fun L : ℝ => gmt20MixedDerivative fun t =>
          packet9UVScalarFun D g
            (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) L t) atTop
        (𝓝 (packet9PlaneUVScalar D g
          (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂)))

/-- The torus size at scale `0` is eventually at least `8`. -/
theorem packet9TorusSize_eventually (D : AdaptedInfraredCutoffData) :
    ∀ᶠ L : ℝ in atTop, 8 ≤ packet9TorusSize D L 0 := by
  have hs : 0 < infraredScale D.shell 0 := by
    rw [packet9_infraredScale_zero]; exact D.shell.dStar.property
  have hd : 0 < Real.sqrt (referenceLatticeOrientedMatrix D).det :=
    Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D)
  filter_upwards [eventually_ge_atTop
    (8 * Real.sqrt (referenceLatticeOrientedMatrix D).det / infraredScale D.shell 0)] with L hL
  unfold packet9TorusSize
  rw [le_div_iff₀ hd]
  rw [div_le_iff₀ hs] at hL
  linarith

/-- The Fourier transform is linear over `ℂ` on the coercions of Schwartz profiles (pointwise
form). -/
theorem packet9_fourier_smul_apply (a : ℂ) (J : 𝓢(ReferenceSamplingPlane, ℂ))
    (x : ReferenceSamplingPlane) :
    𝓕 (((a • J : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ)) x =
      a * 𝓕 (J : ReferenceSamplingPlane → ℂ) x := by
  have hcoe : (((a • J : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ)) =
      a • (J : ReferenceSamplingPlane → ℂ) := rfl
  have hF : 𝓕 (a • (J : ReferenceSamplingPlane → ℂ)) = a • 𝓕 (J : ReferenceSamplingPlane → ℂ) := by
    rw [← hcoe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_smul]
    rfl
  rw [hcoe, hF]
  rfl

/-- A labelled pair (chirality coefficients `δ_{ω₁}, δ_{ω₂}`) of a pair with Fourier support in the
disc of radius `r` has Fourier support in that disc. -/
theorem packet9FourierSupportedIn_labelled {r : ℝ} {J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)}
    (h : (J₁, J₂) ∈ packet9FourierSupportedPairs r) (ω₁ ω₂ : Bool) :
    Packet9FourierSupportedIn r
      (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) := by
  intro i ω k hk
  have hi := h i ω k hk
  fin_cases i
  · change 𝓕 (((((Pi.single ω₁ 1 : Bool → ℂ) ω) • J₁ : 𝓢(ReferenceSamplingPlane, ℂ)) :
      ReferenceSamplingPlane → ℂ)) _ = 0
    change 𝓕 ((J₁ : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ) _ = 0 at hi
    rw [packet9_fourier_smul_apply, hi, mul_zero]
  · change 𝓕 (((((Pi.single ω₂ 1 : Bool → ℂ) ω) • J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) :
      ReferenceSamplingPlane → ℂ)) _ = 0
    change 𝓕 ((J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ) _ = 0 at hi
    rw [packet9_fourier_smul_apply, hi, mul_zero]

/-- **`lem:reference-terminal-tail` implies the clause.** CONDITIONAL on the Prop
`Packet9ReferenceTerminalTail D` (not proved): there are `g₀, r₀ > 0` such that for every real
`|g| < g₀` and every `0 < r ≤ r₀` the clause `Packet9TerminalTailClause` holds on the pairs of
Schwartz profiles with Fourier support in the disc of radius `r`. -/
theorem packet9TerminalTailClause_of_terminalTail {D : AdaptedInfraredCutoffData}
    (h : Packet9ReferenceTerminalTail D) :
    ∃ g₀ r₀ : ℝ, 0 < g₀ ∧ 0 < r₀ ∧ ∀ g : ℝ, |g| < g₀ → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      Packet9TerminalTailClause D g (packet9FourierSupportedPairs r) := by
  obtain ⟨g₀, hg₀, -, ⟨hA, r₀, hr₀, hB⟩, ⟨c₀, hT⟩, -⟩ := h
  obtain ⟨C, -, hC⟩ := hT 2 le_rfl
  refine ⟨g₀, r₀, hg₀, hr₀, fun g hg r hr hrr J₁ J₂ hJ => ?_⟩
  have hSA := (hA g hg 4 (packet9FourProfiles J₁ J₂) (by norm_num)).1
  refine ⟨⟨fun j => ?_, ?_⟩, fun ω₁ ω₂ => ⟨fun j => ?_, ?_⟩⟩
  · filter_upwards [packet9TorusSize_eventually D] with L hL
    exact ((hSA L hL).2 j).contDiffAt
  · filter_upwards [packet9TorusSize_eventually D] with L hL
    exact (hSA L hL).1.contDiffAt
  · exact (hC g hg (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂)).2.2.1 j
  · exact (hB g hg r hr hrr
      (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂)
      (packet9FourierSupportedIn_labelled hJ ω₁ ω₂)).2.2.2.1

end TiltedIsing.Impl.RG.Weak51
