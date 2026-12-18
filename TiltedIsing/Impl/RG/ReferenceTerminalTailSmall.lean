-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceRunBilinear
import Mathlib.Tactic

/-!
# The terminal-tail clause on a small ball and small coupling

As in `packet9TerminalTailClause_of_terminalTail`
(`ReferenceTerminalTailClause.lean`): from the stated
`Packet9ReferenceTerminalTail D` there are `g₀, r₀ > 0` such that for every real `|g| < g₀` and every
`0 < r ≤ r₀` the clause holds on the pairs of Schwartz profiles whose Fourier transforms vanish
outside the disc of radius `r` (`packet9FourierSupportedPairs r`). The files are not imported;
`Packet8FourierSupportedIn` and `packet8FourierSupportedPairs` below have the same text, and
`Packet8ReferenceTerminalTailClauseSmall D g₀ r₀` is the conclusion of that theorem in terms of
the `Packet8ReferenceTerminalTailClause`.

PROVEN here: the inclusion `packet8TestPairs r ⊆ packet8FourierSupportedPairs r`
(`packet8TestPairs_subset_fourierSupportedPairs`, with `r' = r`), the restriction of the clause from
Fourier supported pairs to test pairs, and the chain `…_smallClause` with `|g| < g₀` and `r ≤ r₀` as
hypotheses.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology FourierTransform SchwartzMap ContDiff

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer

noncomputable section

/-- The Fourier transforms (convention of `packet8ProfileFourier`) of all components of the profile
list vanish outside the disc of radius `r` (same text as the `Packet9FourierSupportedIn`). -/
def Packet8FourierSupportedIn (r : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ (i : Fin m) (ι : Bool) (k : ℝ × ℝ), r ≤ GMT20Parameters.planeNorm k →
    𝓕 (J i ι : ReferenceSamplingPlane → ℂ)
      ((2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![k.1, k.2] : ReferenceSamplingPlane)) = 0

/-- The pairs of Schwartz profiles with Fourier transforms vanishing outside the disc of radius `r`
(same text as the `packet9FourierSupportedPairs`). -/
def packet8FourierSupportedPairs (r : ℝ) :
    Set (𝓢(ReferenceSamplingPlane, ℂ) × 𝓢(ReferenceSamplingPlane, ℂ)) :=
  {p | Packet8FourierSupportedIn r ![fun _ => p.1, fun _ => p.2]}

theorem norm_packet8ReflInv (k : ℝ × ℝ) :
    ‖packet8ReflInv k‖ = GMT20Parameters.planeNorm k := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, packet8ReflInv_apply_zero,
    packet8ReflInv_apply_one]
  simp [GMT20Parameters.planeNorm, Real.norm_eq_abs, sq_abs]

theorem mem_packet8NativeBall_iff (r : ℝ) (k : ℝ × ℝ) :
    k ∈ packet8NativeBall r ↔ GMT20Parameters.planeNorm k < r := by
  rw [packet8NativeBall, mem_preimage, mem_ball_zero_iff, norm_packet8ReflInv]

theorem planeNorm_neg (k : ℝ × ℝ) : GMT20Parameters.planeNorm (-k) = GMT20Parameters.planeNorm k := by
  simp [GMT20Parameters.planeNorm]

/-- **The inclusion** `packet8TestPairs r ⊆ packet8FourierSupportedPairs r`: the test profiles of
the proof of Proposition 5.50 [`thm:sharp-source-flow`] have Fourier transforms `Ĵ₁(k) = ψ(-k)` and `Ĵ₂` supported in the native ball of
radius `r`, which is the Euclidean disc of radius `r` (`r' = r`). -/
theorem packet8TestPairs_subset_fourierSupportedPairs (r : ℝ) :
    packet8TestPairs r ⊆ packet8FourierSupportedPairs r := by
  rintro ⟨J₁, J₂⟩ ⟨ψ, -, -, hψU, hJ1, -, -, hJ2U⟩
  intro i ι k hk
  have hk' : k ∉ packet8NativeBall r := by
    rw [mem_packet8NativeBall_iff]; exact not_lt.mpr hk
  have hk'' : -k ∉ packet8NativeBall r := by
    rw [mem_packet8NativeBall_iff, planeNorm_neg]; exact not_lt.mpr hk
  fin_cases i
  · change packet8ProfileFourier J₁ k = 0
    have h := hJ1 (-k)
    rw [neg_neg] at h
    rw [h]
    have hn : -k ∉ tsupport ψ := fun hm => hk'' (hψU hm).1
    rw [image_eq_zero_of_notMem_tsupport hn]
    simp
  · change packet8ProfileFourier J₂ k = 0
    exact image_eq_zero_of_notMem_tsupport fun hm => hk' (hJ2U hm).1

/-- The clause of `lem:reference-terminal-tail` as delivered by the 
`packet9TerminalTailClause_of_terminalTail` (mirrored): for `|g| < g₀` and `0 < r ≤ r₀` it holds on
the Fourier supported pairs. -/
def Packet8ReferenceTerminalTailClauseSmall (D : AdaptedInfraredCutoffData) (g₀ r₀ : ℝ) : Prop :=
  ∀ g : ℝ, |g| < g₀ → ∀ r : ℝ, 0 < r → r ≤ r₀ →
    Packet8ReferenceTerminalTailClause D g (packet8FourierSupportedPairs r)

/-- The clause restricts to a subset of the pairs. -/
theorem Packet8ReferenceTerminalTailClause.mono {D : AdaptedInfraredCutoffData} {g : ℝ}
    {S S' : Set (𝓢(ReferenceSamplingPlane, ℂ) × 𝓢(ReferenceSamplingPlane, ℂ))}
    (h : Packet8ReferenceTerminalTailClause D g S) (hS : S' ⊆ S) :
    Packet8ReferenceTerminalTailClause D g S' :=
  fun J₁ J₂ hJ => h J₁ J₂ (hS hJ)

/-- The clause on the test pairs of radius `r`, from the clause on a small ball at small coupling. -/
theorem Packet8ReferenceTerminalTailClauseSmall.testPairs {D : AdaptedInfraredCutoffData}
    {g₀ r₀ : ℝ} (h : Packet8ReferenceTerminalTailClauseSmall D g₀ r₀) {g r : ℝ} (hg : |g| < g₀)
    (hr : 0 < r) (hr₀ : r ≤ r₀) :
    Packet8ReferenceTerminalTailClause D g (packet8TestPairs r) :=
  (h g hg r hr hr₀).mono (packet8TestPairs_subset_fourierSupportedPairs r)

/-- **T4 from the pair forms and the clause on a small ball at small coupling.** As
`packet8_edgeSpectralExpansion_of_pairInputs_clause`, with the clause replaced by the form delivered
 (`Packet8ReferenceTerminalTailClauseSmall T.native g₀ r₀`), and the two smallness hypotheses
`|g| < g₀` (`g = R.coupling T.quarticLimit`, the lemma's "sufficiently small real `|g|`", Lemma 5.51 [`lem:reference-terminal-tail`])
and `r ≤ r₀` placed on the chain. PROVEN UNDER FURTHER ASSUMPTIONS: the clause (input) and the
other named inputs of the chain. -/
theorem packet8_edgeSpectralExpansion_of_pairInputs_smallClause
    {ν : StationaryErgodicLozengeLaw} {Fs : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (hF : EdgeSpectralDensity ν Fs)
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    {T : Packet8NativeTrajectoryAt hb hx w d} (Mem : Packet8NativeSelectedMemberAt ν T)
    {R : Packet8ReferenceDensityHistory T.native} {C : ℝ}
    (Md : Packet8NativeSelectedDensityAt Mem R C)
    (hread : Packet9ReferenceRunReadsNative T.native R (R.coupling T.quarticLimit))
    {m : ℝ} (hm0 : 0 < m) (hm : ∀ r, m ≤ coefficientRgLiquidEdgeWeight w r) (hCd : C * d < m)
    (hg : |R.coupling T.quarticLimit| < 4 * Real.pi * (packet7C3Parameters T.native).discriminant)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {g₀ r₀ : ℝ} (hsmall : Packet8ReferenceTerminalTailClauseSmall T.native g₀ r₀)
    (hg₀ : |R.coupling T.quarticLimit| < g₀) (hr₀ : r ≤ r₀)
    (hW : Packet8WardMultiplierInputPair T.native (R.coupling T.quarticLimit) r)
    (hUV : Packet8UVMultiplierInputPair T.native (R.coupling T.quarticLimit) r)
    {Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ}
    (hP5 : Packet8PlaneShellMultiplier T.native (R.coupling T.quarticLimit) (packet8NativeBall r)
      (packet9ChiralityTransport T.native Md.c) Dpl)
    (hP4 : Packet8TwoDensityShell T r Dpl)
    (hL1 : T.ShellSeries) (hL2 : T.ShellPointwise) (hL3 : T.UVPointwise) :
    EdgeSpectralExpansion (fun p a b => Fs a b (momentumTorusPoint p))
      (packet8HeightDispersionOfChart T.native) :=
  packet8_edgeSpectralExpansion_of_pairInputs_clause hF Mem Md hread hm0 hm hCd hg hr hr1
    (hsmall.testPairs hg₀ hr hr₀) hW hUV hP5 hP4 hL1 hL2 hL3

end

end TiltedIsing.Impl.RG.Weak51

