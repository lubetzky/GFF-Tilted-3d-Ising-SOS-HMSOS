-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.OnBandTestedDecomposition
public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
import Mathlib.Tactic

/-! # Scalar half (n = 0)

Statement only. Sources: Lemma 5.32 [`lem:marked-source-comparison`]; Theorem 5.34 [`thm:bulk-source-functional`]; Lemma 5.49 [`lem:gaussian-uv-input`].

This is the n = 0 half at the selected native trajectory `T`, matched coupling `g`, and transported
density coefficients `c`. Its lattice and plane marked groups each carry a spatially weighted
measure budget. The tested scalar identity is pinned to the `packet9PlaneShell`; there is no free
plane functional.
-/

@[expose] public section

open MeasureTheory Filter TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open GMT20Parameters TwoBlock
open scoped Topology SchwartzMap ENNReal NNReal
noncomputable section

namespace TiltedIsing.Impl.RG.Weak51

local notation "P" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

/-- Integer lattice coordinates embedded in the plane chart. This is definitionally the chart used
by the `packet8LatticePosition` (the latter is imported after its module is copied). -/
def packet9ScalarLatticePosition (x : Z) : P :=
  WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)]

/-- The last source at zero with `k` labelled offsets. Every row is a separate marked group, in its
own measure (Lemma 5.32 [`lem:marked-source-comparison`]; Lemma 5.49 [`lem:gaussian-uv-input`]). -/
structure Packet9ScalarGroups (k : ℕ) (X : Type) [MeasurableSpace X] [AddZeroClass X] where
  count : ℕ
  row : Fin count → (Fin (k + 1) → Fin 3) → Packet9PlaneMeasure (Fin k → X)
  position : X → P
  position_measurable : Measurable position
  massIntegrand_measurable : ∀ (κ s : ℝ) t c,
    Measurable (fun u : Fin k → X => ENNReal.ofReal (Real.exp (κ * Real.sqrt
      (s * Metric.diam (insert 0 (Set.range (position ∘ u)))))) * ‖(row t c).density u‖ₑ)
  testIntegrand_measurable : ∀ (a : Fin (k + 1) → Fin 3 → 𝓢(P, ℂ)) t c,
    Measurable (fun z : X × (Fin k → X) => (row t c).density z.2 *
      ∏ i, a i (c i) (position (z.1 + Fin.snoc (α := fun _ => X) z.2 0 i)))

/-- The reserved spatial weight before subtraction. The degree reserve is one at zero external
fermions (Lemma 5.32 [`lem:marked-source-comparison`]; §5.7.1 [`sec:sharp-source-flow`]; the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]). -/
def Packet9ScalarGroups.mass {k X} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups k X) (κ s : ℝ) : ℝ≥0∞ :=
  ∑ t, ∑ c, ∫⁻ u, ENNReal.ofReal (Real.exp (κ * Real.sqrt
    (s * Metric.diam (insert 0 (Set.range (G.position ∘ u)))))) * ‖(G.row t c).density u‖ₑ
    ∂(G.row t c).base

/-- Restore the free translation and polarize one ordered Taylor row (Lemma 5.49 [`lem:gaussian-uv-input`]; the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]). The lattice chart alias is definitionally the 
`packet8LatticePosition`. -/
def Packet9ScalarGroups.test {k X} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups k X) (μ : Measure X)
    (a : Fin (k + 1) → Fin 3 → 𝓢(P, ℂ)) : ℂ :=
  ((k + 1).factorial : ℂ) * ∑ t, ∑ c,
    ∫ z : X × (Fin k → X), (G.row t c).density z.2 *
      ∏ i, a i (c i) (G.position (z.1 + Fin.snoc (α := fun _ => X) z.2 0 i))
      ∂(μ.prod (G.row t c).base)

/-- R0's selected inverse on the compact family (§5.7.1 [`sec:sharp-source-flow`]). -/
def packet9ScalarInverse {ι : Type*} {N : ι → AdaptedInfraredCutoffData}
    (H : Packet7C3NativeCouplingSelection N) (i : ι) : ℝ → ℝ :=
  (H.choose_spec.choose_spec.choose_spec.2.2.2 i).choose_spec.choose

/-- Existence the inner UV coefficient limits on the source germ (Lemma 5.49 [`lem:gaussian-uv-input`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). Only sufficiently large periods enter the plane limit. -/
def Packet9ScalarUVGerm (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(P, ℂ)) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ᶠ t : Fin m → ℂ in 𝓝 0,
    ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius D) L)), ∃ v : ℂ,
      Tendsto (fun n : ℤ => (basis _).repr (logNormalized (gmt20SignedUVWeight
        (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian
        (g : ℂ) (packet9BareProfileFourier J (packet9InitialDensity D g)) L n t)) S)
        atTop (𝓝 v)

/-- **Scalar statement at the selected member.** R0 and density transport: §5.7.1 [`sec:sharp-source-flow`]. Finite-support shell germs: Theorem 5.34 [`thm:bulk-source-functional`]. Band and local cancellation: §5.7.1 [`sec:sharp-source-flow`]. Weighted estimate at `m = q + 2`: §5.7.1 [`sec:sharp-source-flow`]. Actual signed
shells and their limits: Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]. Absolute lattice testing and the pre-`J`
use: the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]. The lattice row remains in height coordinates. For every
plane-side guard, the plane shell and its tested integral use `aN = a ∘ R` componentwise, where
`R(x₀,x₁) = (x₀,-x₁)` (§5.5.3 [`sec:fixed-sector-limit`], with native momentum `k = R p`). The shell remains
exactly the `packet9PlaneShell`.
-/
def Packet9ScalarMarkedAt {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d C₇ : ℝ} {ν : StationaryErgodicLozengeLaw}
    (T : Packet8NativeTrajectoryAt hb hx w d) (M : Packet8NativeSelectedMemberAt ν T)
    {ι : Type*} {N : ι → AdaptedInfraredCutoffData} (H : Packet7C3NativeCouplingSelection N)
    (i : ι) (_hi : N i = T.native)
    (hf : ∀ u : ℝ, |u| < H.choose → ∀ j, 0 < (packet7C3Field T.native u j).re)
    (Md : Packet8NativeSelectedDensityAt M (packet7C3ReferenceDensityHistory T.native
      (packet9ScalarInverse H i) H.choose H.choose_spec.choose_spec.choose_spec.1 hf) C₇) : Prop :=
  let g := packet9ScalarInverse H i T.quarticLimit
  let c := packet9ChiralityTransport T.native Md.c
  |T.quarticLimit| < H.choose_spec.choose ∧
  (∀ (E : Finset CoefficientRgEdge) j, AnalyticAt ℂ (T.shellSource (E := E) j) 0) ∧
  ∃ κ r : ℝ, 0 < κ ∧ Packet9BandRadius T.native r ∧
    ∃ (L : ∀ q : ℕ, ℕ → Packet9ScalarGroups (q + 1) Z)
      (V : ∀ q : ℕ, ℕ → Packet9ScalarGroups (q + 1) P),
      ∀ q : ℕ, ∃ C : ℝ≥0, ∀ j : ℕ,
        let s := infraredScale T.native.shell j
        let l := L q j
        let v := V q j
        l.position = packet9ScalarLatticePosition ∧ v.position = id ∧
        (∀ t col, (l.row t col).base = Measure.count) ∧
        ENNReal.ofReal (s ^ q) * (l.mass κ s + v.mass κ s)
          ≤ ENNReal.ofReal ((C : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 128)) ∧
        ∀ a : Fin (q + 2) → Fin 3 → 𝓢(P, ℂ),
          let aN := fun h f =>
            SchwartzMap.compCLMOfContinuousLinearEquiv ℂ packet8ModeMomentum.toContinuousLinearEquiv
              (a h f)
          (∀ h, Packet9SourceBandTest r (aN h)) →
          let A := fun h => smoothSource_latticeProfile 1 (a h)
          let J := fun h ω => ∑ f, c f ω • aN h f
          let S := fun E => T.shellSource (E := E) j
          Packet9TaylorPairingSummable S A ∧ Packet9ScalarUVGerm T.native g J ∧
          Packet9ShellAnalytic T.native g J ∧ Packet9PlaneShellLimits T.native g J ∧
          packet9TaylorPairing S A - l.test Measure.count a =
            packet9PlaneShell T.native g J j - v.test volume aN

end TiltedIsing.Impl.RG.Weak51
end
