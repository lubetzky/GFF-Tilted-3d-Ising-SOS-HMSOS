-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowEventualViaUVJoint
import Mathlib.Tactic

/-! # The estimates behind the joint-stop hypothesis 

`Packet9JointStopBound` (`FiniteWindowEventualViaUVJoint.lean`) is the single joint-stop
hypothesis of the eventual fixed-stop tail. It splits into the four clauses of
`Packet9TelescopeRegularity` at `N = jointStop w` and the tested-shell bound. The two guard clauses come from the recurrence (`Packet9JointStopGuards`), and the other
two estimates are stated as named propositions with the quantifier order of the consumer
(`∀ᶠ L`, `∀ h: 0 < L`, `∀ᶠ M`):

* `Packet9JointStopVacua`: the physical vacua, clause 5 of `ScalarHistoryRegularity`, at every
 depth `j ≤ N` (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]: `all preceding vacuum factors are exponentials of finite
 convergent connected sums`);
* `Packet9JointStopTerminalVacuum`: the joint terminal vacuum, clause 10, at `N` (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]: `integrating the nonconstant interaction differs from one by O(|g|) ... this
 factor is nonzero`);
* `Packet9JointStopTestedShellBound`: `‖comparisonShell w u F N j‖ ≤ C 2^{-j/2}` for `j ≤ N`
 (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`], and the finite-cutoff assertion in the proof of Proposition 5.56 [`prop:smooth-source-cumulants`], where the
 constant is `C = C_m (1+k)^m` for `L ≥ C' k`, uniformly in `L, M`).

The assembly `packet9JointStopBound_of_estimates` shows that these three propositions and the
guards give exactly the hypothesis of
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_jointStop_eventual`. -/

public section
open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped Topology SchwartzMap NNReal
namespace TiltedIsing.Impl.RG.Weak51
open FiniteWindow

/-- The guard clauses of `Packet9TelescopeRegularity` at the joint stop: for `j < N` the shell
rescaling `1 + z_j` and the dressed denominators `1 + z_j χ_j` of the torus modes do not vanish.
Supplied by the recurrence (the conjunct `Step` for `j < N`), not. -/
@[expose] def Packet9JointStopGuards (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (_J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    (∀ j < jointStop ⟨D,L,h,M⟩, 1 + zAt ⟨D,L,h,M⟩ u j ≠ 0) ∧
    ∀ j < jointStop ⟨D,L,h,M⟩,
      ∀ n : Fin (irDim (packet7InitialRadius D) L),
        1 + zAt ⟨D,L,h,M⟩ u j *
          ((packet7C3Parameters D).irCutoff (packet7InitialRadius D) j
            (adaptedMode L ((irEquiv (packet7InitialRadius D) L).symm n).1.1) : ℂ) ≠ 0

/-- (physical vacua) The vacuum scalar of every history through the joint stop does not
vanish: clause 5 of `ScalarHistoryRegularity` (the field `vacuum` of
`Packet9TelescopeRegularity`) at every depth `j ≤ N = jointStop ⟨D,L,h,M⟩`, eventually in `L`,
for every `h: 0 < L`, eventually in `M`. Source: the proof of Lemma 5.51 [`lem:reference-terminal-tail`] (the vacuum factors are
exponentials of finite convergent connected sums; in the UV one uses the per-volume vacuum
increment without summing it uniformly in `M`). It holds only for small `|u|`, which the outer
hypotheses of the consumer provide. -/
@[expose] def Packet9JointStopVacua (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    ∀ j ≤ jointStop ⟨D,L,h,M⟩,
      scalarPart (W ⟨D,L,h,M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u)) j 0) ≠ 0

/-- (joint terminal vacuum) The terminal scalar at the joint stop does not vanish at the
zero source: clause 10 of `ScalarHistoryRegularity` (the field `terminal` of
`Packet9TelescopeRegularity`) at `N = jointStop ⟨D,L,h,M⟩`, eventually in `L`, for every
`h: 0 < L`, eventually in `M`. Source: the proof of Lemma 5.51 [`lem:reference-terminal-tail`] (the integral of the joint last
covariance against the nonconstant interaction differs from one by `O(|u|)`). -/
@[expose] def Packet9JointStopTerminalVacuum (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    scalarPart (integrate (low ⟨D,L,h,M⟩ (jointStop ⟨D,L,h,M⟩))
      (logNormalized (W ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) (jointStop ⟨D,L,h,M⟩) 0))) ≠ 0

/-- (joint-stop tested-shell bound) Some `C ≥ 0` such that, eventually in `L`, for every
`h: 0 < L`, eventually in `M`, the signed comparison shells at the joint stop `N` satisfy
`‖comparisonShell ⟨D,L,h,M⟩ u F N j‖ ≤ C 2^{-j/2}` for every `j ≤ N`, where `j = N` is the terminal
derivative. Source: the tail estimate `eq:tested-reference-tail` (Lemma 5.51 [`lem:reference-terminal-tail`], proved in the proof of Lemma 5.51 [`lem:reference-terminal-tail`]: running coefficients of the lifted input, `s_N ≍ L^{-1}`, the joint last
covariance as a final shell, the geometric tail) and its use in the finite-cutoff assertion
(the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]), where `C = C_m (1+k)^m` for `L ≥ C' k` and all `M` for the transported
sources of scale `k`. -/
@[expose] def Packet9JointStopTestedShellBound (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    ∀ j ≤ jointStop ⟨D,L,h,M⟩,
      ‖comparisonShell ⟨D,L,h,M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u))
        (jointStop ⟨D,L,h,M⟩) j‖ ≤ C * (Real.sqrt 2)⁻¹ ^ j

/-- The joint-stop hypothesis is exactly the guards, the two vacua and the tested-shell bound. -/
theorem packet9JointStopBound_of_estimates (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hGuard : Packet9JointStopGuards D u J) (hVac : Packet9JointStopVacua D u J)
    (hTerm : Packet9JointStopTerminalVacuum D u J)
    (hShell : Packet9JointStopTestedShellBound D u J) :
    Packet9JointStopBound D u J := by
  obtain ⟨C, hC, hb⟩ := hShell
  refine ⟨C, hC, ?_⟩
  filter_upwards [hGuard, hVac, hTerm, hb] with L hg hv ht hbL h
  filter_upwards [hg h, hv h, ht h, hbL h] with M g v t b
  exact ⟨⟨v, g.1, g.2, t⟩, b⟩

end TiltedIsing.Impl.RG.Weak51
