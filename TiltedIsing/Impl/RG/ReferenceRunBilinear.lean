-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceRunFourSource
public import TiltedIsing.Impl.RG.WardInputsPairs
import Mathlib.Tactic

/-!
# Bilinearity of the plane run in the chirality coefficients, from one clause of
`lem:reference-terminal-tail`

* (R1, finite torus) the four-source finite-torus scalars (`packet8SignedShellScalar`,
 `packet8SignedUVScalar` for `packet8FourProfiles J₁ J₂`) are `C²` at the formal source `t = 0`
 for every large period `L` (the regularity under which the mixed derivative `K_{m,L}`
 is defined: the finite-cutoff normalization is nonzero, uniformly in `L, M`,
 by Lemma 5.51 [`lem:reference-terminal-tail`], and the `N → ∞` limit is the "UV-first" limit of Lemma 5.51 [`lem:reference-terminal-tail`]);
* (R2, plane limit) for each labelled pair `(ω₁, ω₂)` the `L → ∞` limits of the mixed derivatives
 of the labelled two-source run exist (and are, by definition, `packet9PlaneShell j` and
 `packet9PlaneUVScalar`): "the UV-first, then plane, limit" of Lemma 5.51 [`lem:reference-terminal-tail`].

From it we PROVE the bilinearity of the plane shells and of the integrated ultraviolet scalar in
the chirality coefficients (`packet8PlaneRunBilinearFor_of_clause`), for the pairs in `S`, and the
chain of `WardInputsPairs.lean` with this clause in place of the hypothesis `hbil`
(`packet8_edgeSpectralExpansion_of_pairInputs_clause`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology FourierTransform SchwartzMap ContDiff

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer

noncomputable section

/-- **(Clause of Lemma 5.51 [`lem:reference-terminal-tail`].)** For all pairs `(J₁, J₂) ∈ S`
of Schwartz profiles, at the native reference run of `D` at the coupling `g`:

(R1) for the four-source list `packet8FourProfiles J₁ J₂` (`m = 4 ≥ 3`, profiles Schwartz), for
every shell `j` and for the ultraviolet scalar, the finite-torus scalar is `C²` at the source
`t = 0` for every sufficiently large period `L`;

(R2) for every labelled pair `(ω₁, ω₂)` (the two-source list `packet8CoupledProfiles (δ_{ω₁})
(δ_{ω₂}) J₁ J₂`, `m = 2`; the lemma gives `m = 2` on the momentum ball `U`, so `S` is taken among
pairs of profiles with momenta in `U`), the mixed derivatives at `t = 0` of the finite-torus shell
scalar (for every `j`) and of the finite-torus ultraviolet scalar converge as `L → ∞` to the plane
scalar shell `packet9PlaneShell D g` and to the integrated ultraviolet scalar `packet9PlaneUVScalar
D g` (these are `limUnder` of those sequences, so this clause says that the limits exist).

No smallness of `g` is asserted here; the lemma requires `|g|` small, and the consumers place `g` in
the range. Where a limit or a derivative does not exist `limUnder` and `iteratedFDeriv` are junk,
which makes this clause false (never vacuous). The clause contains no summability and no
identification of the sum of the shells with the ultraviolet scalar; it is exactly what is needed to
differentiate in the coefficients and to pass to the limit. -/
def Packet8ReferenceTerminalTailClause (D : AdaptedInfraredCutoffData) (g : ℝ)
    (S : Set (𝓢(ReferenceSamplingPlane, ℂ) × 𝓢(ReferenceSamplingPlane, ℂ))) : Prop :=
  ∀ J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ), (J₁, J₂) ∈ S →
    ((∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
        ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
          packet8SignedShellScalar D g (packet8FourProfiles J₁ J₂) j L t) 0) ∧
      ∀ᶠ L : ℝ in atTop,
        ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
          packet8SignedUVScalar D g (packet8FourProfiles J₁ J₂) L t) 0) ∧
    ∀ ω₁ ω₂ : Bool,
      (∀ j : ℕ, Tendsto (fun L : ℝ => gmt20MixedDerivative fun t =>
          packet8SignedShellScalar D g
            (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j L t) atTop
        (𝓝 (packet9PlaneShell D g
          (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j))) ∧
      Tendsto (fun L : ℝ => gmt20MixedDerivative fun t =>
          packet8SignedUVScalar D g
            (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) L t) atTop
        (𝓝 (packet9PlaneUVScalar D g
          (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂)))

/-- Bilinearity of the plane scalars in the chirality coefficients, for the pairs of `S`
(`Packet8PlaneRunBilinear` restricted to `S`). -/
def Packet8PlaneRunBilinearFor (D : AdaptedInfraredCutoffData) (g : ℝ)
    (S : Set (𝓢(ReferenceSamplingPlane, ℂ) × 𝓢(ReferenceSamplingPlane, ℂ))) : Prop :=
  ∀ (a₁ a₂ : Bool → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)), (J₁, J₂) ∈ S →
    (∀ j, packet9PlaneShell D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) j =
      ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ *
        packet9PlaneShell D g
          (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j) ∧
    packet9PlaneUVScalar D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) =
      ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ *
        packet9PlaneUVScalar D g
          (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂)

theorem packet8PlaneRunBilinear_iff_for_univ (D : AdaptedInfraredCutoffData) (g : ℝ) :
    Packet8PlaneRunBilinear D g ↔ Packet8PlaneRunBilinearFor D g Set.univ :=
  ⟨fun h a₁ a₂ J₁ J₂ _ => h a₁ a₂ J₁ J₂, fun h a₁ a₂ J₁ J₂ => h a₁ a₂ J₁ J₂ (Set.mem_univ _)⟩

/-- **The limit of the coupled mixed derivative.** If `G L` is `C²` at `0` for large `L` and the
mixed derivatives of the labelled four-source compositions converge to `ℓ ω₁ ω₂`, then the
coupled mixed derivative converges to `∑ a₁(ω₁) a₂(ω₂) ℓ(ω₁, ω₂)`; in particular its `limUnder`
is that bilinear combination. -/
theorem limUnder_coupled {G : ℝ → (Fin 4 → ℂ) → ℂ}
    (hG : ∀ᶠ L : ℝ in atTop, ContDiffAt ℂ 2 (G L) 0) (ℓ : Bool → Bool → ℂ)
    (hℓ : ∀ ω₁ ω₂, Tendsto (fun L : ℝ => gmt20MixedDerivative fun t : Fin 2 → ℂ =>
        G L (packet8FourSourceMap (Pi.single ω₁ 1) (Pi.single ω₂ 1) t)) atTop (𝓝 (ℓ ω₁ ω₂)))
    (a₁ a₂ : Bool → ℂ) :
    limUnder atTop (fun L : ℝ => gmt20MixedDerivative fun t : Fin 2 → ℂ =>
        G L (packet8FourSourceMap a₁ a₂ t)) = ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * ℓ ω₁ ω₂ := by
  have hlim : Tendsto (fun L : ℝ => ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ *
      gmt20MixedDerivative fun t : Fin 2 → ℂ =>
        G L (packet8FourSourceMap (Pi.single ω₁ 1) (Pi.single ω₂ 1) t)) atTop
      (𝓝 (∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * ℓ ω₁ ω₂)) :=
    tendsto_finsetSum _ fun ω₁ _ => tendsto_finsetSum _ fun ω₂ _ =>
      (hℓ ω₁ ω₂).const_mul _
  have heq : (fun L : ℝ => ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ *
      gmt20MixedDerivative fun t : Fin 2 → ℂ =>
        G L (packet8FourSourceMap (Pi.single ω₁ 1) (Pi.single ω₂ 1) t)) =ᶠ[atTop]
      (fun L : ℝ => gmt20MixedDerivative fun t : Fin 2 → ℂ =>
        G L (packet8FourSourceMap a₁ a₂ t)) :=
    hG.mono fun L hL => (iteratedFDeriv_two_comp_fourSourceMap hL a₁ a₂).symm
  exact (Tendsto.congr' heq hlim).limUnder_eq

/-- **Bilinearity of the plane run in the chirality coefficients from the clause of
`lem:reference-terminal-tail`.** -/
theorem packet8PlaneRunBilinearFor_of_clause {D : AdaptedInfraredCutoffData} {g : ℝ}
    {S : Set (𝓢(ReferenceSamplingPlane, ℂ) × 𝓢(ReferenceSamplingPlane, ℂ))}
    (h : Packet8ReferenceTerminalTailClause D g S) : Packet8PlaneRunBilinearFor D g S := by
  intro a₁ a₂ J₁ J₂ hJ
  obtain ⟨⟨hs, huv⟩, hlim⟩ := h J₁ J₂ hJ
  refine ⟨fun j => ?_, ?_⟩
  · have hℓ : ∀ ω₁ ω₂, Tendsto (fun L : ℝ => gmt20MixedDerivative fun t : Fin 2 → ℂ =>
        packet8SignedShellScalar D g (packet8FourProfiles J₁ J₂) j L
          (packet8FourSourceMap (Pi.single ω₁ 1) (Pi.single ω₂ 1) t)) atTop
        (𝓝 (packet9PlaneShell D g
          (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j)) :=
      fun ω₁ ω₂ => by
        simpa only [packet8SignedShellScalar_coupled] using (hlim ω₁ ω₂).1 j
    have key := limUnder_coupled (G := fun L t =>
      packet8SignedShellScalar D g (packet8FourProfiles J₁ J₂) j L t) (hs j) _ hℓ a₁ a₂
    rw [packet9PlaneShell_eq_limUnder_fourSource]
    simp only [packet8SignedShellScalar_coupled]
    exact key
  · have hℓ : ∀ ω₁ ω₂, Tendsto (fun L : ℝ => gmt20MixedDerivative fun t : Fin 2 → ℂ =>
        packet8SignedUVScalar D g (packet8FourProfiles J₁ J₂) L
          (packet8FourSourceMap (Pi.single ω₁ 1) (Pi.single ω₂ 1) t)) atTop
        (𝓝 (packet9PlaneUVScalar D g
          (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂))) :=
      fun ω₁ ω₂ => by
        simpa only [packet8SignedUVScalar_coupled] using (hlim ω₁ ω₂).2
    have key := limUnder_coupled (G := fun L t =>
      packet8SignedUVScalar D g (packet8FourProfiles J₁ J₂) L t) huv _ hℓ a₁ a₂
    rw [packet9PlaneUVScalar_eq_limUnder_fourSource]
    simp only [packet8SignedUVScalar_coupled]
    exact key

/-- The pairs `(J₁, J₂)` of test profiles of the proof of Proposition 5.50 [`thm:sharp-source-flow`] for some test function `ψ`, with
Fourier support in the native ball of radius `r`: the pairs on which the Ward and ultraviolet multiplier inputs are used, and
the class of profiles whose momenta lie in the small ball `U` (`lem:reference-terminal-tail`,
`m = 2`). -/
def packet8TestPairs (r : ℝ) : Set (𝓢(ReferenceSamplingPlane, ℂ) × 𝓢(ReferenceSamplingPlane, ℂ)) :=
  {p | ∃ ψ : ℝ × ℝ → ℝ, Packet8WardTestProfiles (packet8NativeBall r) ψ p.1 p.2}

/-- **Bridge (Ward).** The pair form of the Ward multiplier input and the bilinearity of the plane run on the test pairs give the
coefficient form `Packet8WardMultiplierInput` used by the chain, for `|τ| < 1`. -/
theorem packet8WardMultiplierInput_of_pairs_clause {D : AdaptedInfraredCutoffData} {g r : ℝ}
    (hτ : |(packet7C3Parameters D).tau g| < 1) (hbil : Packet8PlaneRunBilinearFor D g (packet8TestPairs r))
    (hW : Packet8WardMultiplierInputPair D g r) :
    Packet8WardMultiplierInput D g (packet8NativeBall r) := by
  obtain ⟨κ, hκ⟩ := hW
  refine ⟨κ, fun a₁ a₂ ψ J₁ J₂ ht => ?_⟩
  obtain ⟨hshell, huv⟩ := hbil a₁ a₂ J₁ J₂ ⟨ψ, ht⟩
  have hpair := fun ω₁ ω₂ => hκ ω₁ ω₂ ψ J₁ J₂ ht
  have hint : ∀ ω₁ ω₂, Integrable fun k => (ψ k : ℂ) * packet8WardMultiplier D g κ ω₁ ω₂ k :=
    fun ω₁ ω₂ => by
      obtain ⟨B, hB⟩ := packet8WardMultiplier_bdd D g κ hτ ω₁ ω₂
      exact integrable_test_mul_bdd ht.1.continuous ht.2.1
        (measurable_packet8WardMultiplier D g κ ω₁ ω₂) hB
  have hsum : ∀ ω₁ ω₂, Summable fun j => ‖packet9PlaneShell D g
      (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j‖ :=
    fun ω₁ ω₂ => (hpair ω₁ ω₂).1
  refine ⟨?_, ?_⟩
  · have h1 : Summable fun j => ∑ ω₁, ∑ ω₂, ‖a₁ ω₁‖ * ‖a₂ ω₂‖ * ‖packet9PlaneShell D g
        (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j‖ :=
      summable_sum fun ω₁ _ => summable_sum fun ω₂ _ => (hsum ω₁ ω₂).mul_left _
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) h1
    rw [hshell j]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω₂ _ => ?_)
    rw [norm_mul, norm_mul]
  · have hs' : ∑' j, packet9PlaneShell D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) j =
        ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * ∑' j, packet9PlaneShell D g
          (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j := by
      simp only [hshell]
      rw [Summable.tsum_finsetSum fun ω₁ _ => summable_sum fun ω₂ _ =>
        ((hsum ω₁ ω₂).of_norm).mul_left _]
      refine Finset.sum_congr rfl fun ω₁ _ => ?_
      rw [Summable.tsum_finsetSum fun ω₂ _ => ((hsum ω₁ ω₂).of_norm).mul_left _]
      refine Finset.sum_congr rfl fun ω₂ _ => ?_
      rw [tsum_mul_left]
    rw [hs', huv, packet8PlanePairing_sum ψ _ a₁ a₂ hint, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    rw [← mul_add, (hpair ω₁ ω₂).2]

/-- **Bridge (ultraviolet).** The pair form of the ultraviolet multiplier input and the bilinearity of the plane run on the test pairs give the
coefficient form `Packet8UVMultiplierInput` used by the chain. -/
theorem packet8UVMultiplierInput_of_pairs_clause {D : AdaptedInfraredCutoffData} {g r : ℝ}
    (hbil : Packet8PlaneRunBilinearFor D g (packet8TestPairs r)) (hUV : Packet8UVMultiplierInputPair D g r) :
    Packet8UVMultiplierInput D g (packet8NativeBall r) := by
  obtain ⟨UV, K, hK, hm, htie, hlip⟩ := hUV
  refine ⟨UV, K, hK, hm, fun a₁ a₂ ψ J₁ J₂ ht => ?_, hlip⟩
  have hψc : Continuous ψ := ht.1.continuous
  have hint : ∀ ω₁ ω₂, Integrable fun k => (ψ k : ℂ) * UV ω₁ ω₂ k := fun ω₁ ω₂ => by
    set B : ℝ := ‖UV ω₁ ω₂ 0‖ + K * r with hBdef
    have hU : ∀ k, ψ k ≠ 0 → ‖UV ω₁ ω₂ k‖ ≤ B := fun k hk => by
      have hkU : k ∈ packet8NativeBall r := (ht.2.2.1 (subset_tsupport ψ hk)).1
      have hkr : ‖k‖ ≤ r := by
        have h1 := norm_packet8Refl_le (packet8ReflInv k)
        rw [packet8Refl_packet8ReflInv] at h1
        exact h1.trans (mem_ball_zero_iff.1 hkU).le
      calc ‖UV ω₁ ω₂ k‖ = ‖UV ω₁ ω₂ 0 + (UV ω₁ ω₂ k - UV ω₁ ω₂ 0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖UV ω₁ ω₂ 0‖ + ‖UV ω₁ ω₂ k - UV ω₁ ω₂ 0‖ := norm_add_le _ _
        _ ≤ ‖UV ω₁ ω₂ 0‖ + K * ‖k‖ := add_le_add le_rfl (hlip ω₁ ω₂ k hkU)
        _ ≤ B := add_le_add le_rfl (mul_le_mul_of_nonneg_left hkr hK)
    have hψi : Integrable fun k => ‖ψ k‖ :=
      hψc.norm.integrable_of_hasCompactSupport ht.2.1.norm
    refine Integrable.mono' (g := fun k => ‖ψ k‖ * B) (hψi.mul_const B)
      ((Complex.measurable_ofReal.comp hψc.measurable).mul (hm ω₁ ω₂)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => ?_)
    by_cases h0 : ψ k = 0
    · simp [h0]
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hU k h0) (norm_nonneg _)
  rw [(hbil a₁ a₂ J₁ J₂ ⟨ψ, ht⟩).2, packet8PlanePairing_sum ψ UV a₁ a₂ hint]
  refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
  rw [htie ω₁ ω₂ ψ J₁ J₂ ht]

/-- **From the pair forms and the clause of `lem:reference-terminal-tail`.** The chain
`packet8_edgeSpectralExpansion_of_inputs` with the Ward and ultraviolet multiplier inputs in the pair form, the
bilinearity of the plane run PROVEN from `hclause` (`packet8PlaneRunBilinearFor_of_clause`).
PROVEN UNDER FURTHER ASSUMPTIONS: `hclause` (`Packet8ReferenceTerminalTailClause`, input), the pair
inputs `hW`, `hUV`, L1--L3, and the hypotheses of the chain. -/
theorem packet8_edgeSpectralExpansion_of_pairInputs_clause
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
    (hclause : Packet8ReferenceTerminalTailClause T.native (R.coupling T.quarticLimit)
      (packet8TestPairs r))
    (hW : Packet8WardMultiplierInputPair T.native (R.coupling T.quarticLimit) r)
    (hUV : Packet8UVMultiplierInputPair T.native (R.coupling T.quarticLimit) r)
    {Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ}
    (hP5 : Packet8PlaneShellMultiplier T.native (R.coupling T.quarticLimit) (packet8NativeBall r)
      (packet9ChiralityTransport T.native Md.c) Dpl)
    (hP4 : Packet8TwoDensityShell T r Dpl)
    (hL1 : T.ShellSeries) (hL2 : T.ShellPointwise) (hL3 : T.UVPointwise) :
    EdgeSpectralExpansion (fun p a b => Fs a b (momentumTorusPoint p))
      (packet8HeightDispersionOfChart T.native) :=
  packet8_edgeSpectralExpansion_of_inputs hF Mem Md hread hm0 hm hCd hg hr hr1
    (packet8WardMultiplierInput_of_pairs_clause (abs_tau_lt_one _ hg)
      (packet8PlaneRunBilinearFor_of_clause hclause) hW)
    (packet8UVMultiplierInput_of_pairs_clause (packet8PlaneRunBilinearFor_of_clause hclause) hUV) hP5 hP4 hL1 hL2 hL3

/-- **(Labelled form.)** `Dl j ω₁ ω₂` is a continuous multiplier of the native momentum whose
pairing with a real test `ψ` is the plane shell `j` of the run for the labelled profile pair
`(ω₁, ω₂)` and the test profiles `J₁, J₂` of `ψ` (the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
def Packet8PlaneShellMultiplierLabelled (D : AdaptedInfraredCutoffData) (g : ℝ) (U : Set (ℝ × ℝ))
    (Dl : ℕ → Bool → Bool → ℝ × ℝ → ℂ) : Prop :=
  (∀ j ω₁ ω₂, Continuous (Dl j ω₁ ω₂)) ∧
  ∀ (j : ℕ) (ω₁ ω₂ : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
    Packet8WardTestProfiles U ψ J₁ J₂ →
      packet9PlaneShell D g (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j =
        packet8PlanePairing ψ (Dl j ω₁ ω₂)

/-- **The coupled form from the labelled form.** The labelled plane shell multipliers
`Dl` and the bilinearity of the plane run on the test pairs
(`packet8PlaneRunBilinearFor_of_clause`) give `Packet8PlaneShellMultiplier` (coupled form,
`WardPlaneSide.lean`) with `Dpl j i t = ∑ c_i(ω₁) c_t(ω₂) Dl j ω₁ ω₂`. -/
theorem packet8PlaneShellMultiplier_of_labelled {D : AdaptedInfraredCutoffData} {g r : ℝ}
    (hbil : Packet8PlaneRunBilinearFor D g (packet8TestPairs r)) (c : Fin 3 → Bool → ℂ)
    {Dl : ℕ → Bool → Bool → ℝ × ℝ → ℂ}
    (h : Packet8PlaneShellMultiplierLabelled D g (packet8NativeBall r) Dl) :
    Packet8PlaneShellMultiplier D g (packet8NativeBall r) c
      (fun j i t k => ∑ ω₁, ∑ ω₂, c i ω₁ * c t ω₂ * Dl j ω₁ ω₂ k) := by
  refine ⟨fun j i t => ?_, fun j i t ψ J₁ J₂ ht => ?_⟩
  · exact continuous_finsetSum _ fun ω₁ _ => continuous_finsetSum _ fun ω₂ _ =>
      continuous_const.mul (h.1 j ω₁ ω₂)
  · have hint : ∀ ω₁ ω₂, Integrable fun k => (ψ k : ℂ) * Dl j ω₁ ω₂ k := fun ω₁ ω₂ => by
      have h1 : HasCompactSupport fun k => (ψ k : ℂ) := ht.2.1.comp_left Complex.ofReal_zero
      exact ((Complex.continuous_ofReal.comp ht.1.continuous).mul (h.1 j ω₁ ω₂)
        ).integrable_of_hasCompactSupport (h1.mul_right)
    rw [(hbil (c i) (c t) J₁ J₂ ⟨ψ, ht⟩).1 j]
    rw [packet8PlanePairing_sum ψ (fun ω₁ ω₂ => Dl j ω₁ ω₂) (c i) (c t) hint]
    refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
    rw [h.2 j ω₁ ω₂ ψ J₁ J₂ ht]

end

end TiltedIsing.Impl.RG.Weak51

