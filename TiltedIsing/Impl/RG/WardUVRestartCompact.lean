-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUVMixedRestart
public import TiltedIsing.Impl.RG.WardUVSingletonRestart
public import TiltedIsing.Impl.RG.WardUVSingletonCompact
import TiltedIsing.Impl.RG.UVPhysicalCompactBall
import all TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV
import all TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
import TiltedIsing.Impl.RG.WardMixedDerivative
import TiltedIsing.Impl.RG.ReferenceTerminalTailSmall

/-! # Retained labelled Ward marks on the common compact-chart UV disc -/

public section

open Filter Set
open scoped NNReal ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

private theorem wardUVVacuum_eventually_ne_zero_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D/2)*L →
      ∀ g : ℂ, ‖g‖₊ < R → ∀ᶠ N : ℤ in atTop,
        scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0 := by
  obtain ⟨R, hR, hVac⟩ := packet9UV_physicalRescaledBall_on_compact hlo hd₀ ε hε hsmall
    (packet9UV_compactSmoothedPairBound (Icc lo hi) isCompact_Icc
      (fun _ h => hlo.trans_le h.1) ε hε hsmall)
  refine ⟨R, hR, ?_⟩
  intro D hWidth hDisc L hL hSide g hg
  obtain ⟨δ, _, B, hV, _⟩ := hVac D hWidth hDisc hL hSide
    (fun _ : Fin 1 => (1 : ℤˣ)) (fun _ => (0, 0))
  have hgV : (g, (0 : Fin 1 → ℂ)) ∈ Metric.eball 0 (R : ℝ≥0∞) := by
    apply mem_eball_zero_iff.mpr
    rwa [enorm_eq_nnnorm, ENNReal.coe_lt_coe, Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
  refine hV.mono fun N hN => ?_
  have hOrd := hN _ hgV
  dsimp only at hOrd
  rwa [smul_zero, gmt20SignedUVWeight_zero] at hOrd

/-- The mixed derivative of each nonempty retained UV coordinate of the
signed run is the corresponding coordinate of the depth-zero Ward mark.
The cutoff convergence of the differentiated signed logarithm determines
the limit used to construct the Ward mark. -/
theorem packet8WardUV_mixedRestart_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ (g r : ℝ), ‖(g : ℂ)‖₊ < R →
      ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        ∀ᶠ L : ℝ in atTop,
          let P := packet7C3Parameters D
          let c := packet7InitialRadius D
          let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
          let F := packet9BareProfileFourier J (packet9InitialDensity D g)
          let f₁ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
          let f₂ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
          ∀ S : Finset (Fin (4 * irDim c L)), S.Nonempty →
            gmt20MixedDerivative (fun t => (basis _).coord S
              (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) F L t)) =
            (basis _).coord S (packet7C3WardAbsorbedMarks D (g : ℂ) L
              (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂ 0).2.2 := by
  obtain ⟨Ru, hRu, hCutoff⟩ :=
    packet8WardUV_coord_mixedDerivative_tendsto_on_compact (hi := hi) hlo hd₀ ε hε hsmall
  obtain ⟨Rv, hRv, hGuard⟩ := wardUVVacuum_eventually_ne_zero_on_compact (hi := hi)
    hlo hd₀ ε hε hsmall
  refine ⟨min Ru Rv, lt_min hRu hRv, ?_⟩
  intro D hWidth hDisc g r hg a b ψ J₁ J₂ hTests
  let c := packet7InitialRadius D
  have hu := hg.trans_le (min_le_left _ _)
  have hv := hg.trans_le (min_le_right _ _)
  filter_upwards [eventual_admissible_period D] with L hPeriod
  intro P c' J F f₁ f₂ S hS
  obtain ⟨hPos, hSide⟩ := hPeriod
  let X (N : ℤ) := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
    (g : ℂ) F L N
  let W (N : ℤ) := packet7C3WardUVWeight D (g : ℂ) L N
    (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂
  let E := (basis (irDim c L)).coord S
  have hEq : (fun N => gmt20MixedDerivative (fun t => E (logNormalized (X N t)))) =ᶠ[atTop]
      (fun N => E (W N).normalizedMarks.2.2) := by
    filter_upwards [hGuard D hWidth hDisc hPos hSide (g : ℂ) hv] with N hN
    have hW : scalarPart (W N).ordinary ≠ 0 := hN
    have hX : scalarPart (X N 0) ≠ 0 := by
      change scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
        (g : ℂ) F L N 0) ≠ 0
      rw [gmt20SignedUVWeight_zero]
      exact hW
    have hLog := FiniteWindow.packet9FiniteWindowCoordsAnalyticLogNormalized
      (FiniteWindow.gmt20SignedUVWeight_algCoordsAnalytic P packet7C3UVProfile c packet7Gaussian (g : ℂ) F L N) hX S
    rw [packet8WardMixedDerivative_eq_of_contDiffAt hLog.contDiffAt]
    exact (packet8WardSignedUVLog_normalizedDerivatives D g L hPos N a b J₁ J₂ E hW).2.2
  have hSupp : Packet9FourierSupportedIn r J :=
    packet9FourierSupportedIn_labelled (packet8TestPairs_subset_fourierSupportedPairs r ⟨ψ, hTests⟩) a b
  have hLimit := (hCutoff D hWidth hDisc hPos hSide hSupp (packet9InitialDensity D g) (g : ℂ) hu S hS.ne_empty).congr' hEq
  change _ = E (packet7C3UVMarkLimit fun N => (W N).normalizedMarks.2.2)
  unfold packet7C3UVMarkLimit
  rw [map_sum, Finset.sum_eq_single S]
  · simpa only [E, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] using hLimit.limUnder_eq.symm
  · intro T _ hTS
    simp [E, Module.Basis.coord_apply, Ne.symm hTS]
  · simp

/-- Both singleton derivatives of a nonempty coordinate of the signed UV
restart agree with the corresponding depth-zero Ward marks. -/
theorem packet8WardUV_singletonRestart_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ (g r : ℝ), ‖(g : ℂ)‖₊ < R →
      ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        ∀ᶠ L : ℝ in atTop,
          let P := packet7C3Parameters D
          let c := packet7InitialRadius D
          let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
          let F := packet9BareProfileFourier J (packet9InitialDensity D g)
          let f₁ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
          let f₂ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
          let A := packet7C3WardAbsorbedMarks D (g : ℂ) L
            (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂ 0
          ∀ (i : Fin 2) (S : Finset (Fin (4 * irDim c L))), S.Nonempty →
            deriv (fun s => (basis _).coord S
              (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) F L
                (Pi.single i s))) 0 =
            (basis _).coord S (if i = 0 then A.1 else A.2.1) := by
  obtain ⟨Ru, hRu, hCutoff⟩ :=
    packet8WardUV_coord_singletonDerivative_tendsto_on_compact (hi := hi) hlo hd₀ ε hε hsmall
  obtain ⟨Rv, hRv, hGuard⟩ := wardUVVacuum_eventually_ne_zero_on_compact (hi := hi)
    hlo hd₀ ε hε hsmall
  refine ⟨min Ru Rv, lt_min hRu hRv, ?_⟩
  intro D hWidth hDisc g r hg a b ψ J₁ J₂ hTests
  let c := packet7InitialRadius D
  have hu := hg.trans_le (min_le_left _ _)
  have hv := hg.trans_le (min_le_right _ _)
  filter_upwards [eventual_admissible_period D] with L hPeriod
  intro P c' J F f₁ f₂ A i S hS
  obtain ⟨hPos, hSide⟩ := hPeriod
  let X (N : ℤ) := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
    (g : ℂ) F L N
  let W (N : ℤ) := packet7C3WardUVWeight D (g : ℂ) L N
    (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂
  let E := (basis (irDim c L)).coord S
  let mark (N : ℤ) := if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1
  have hEq : (fun N => deriv (fun s => E (logNormalized (X N (Pi.single i s)))) 0) =ᶠ[atTop]
      (fun N => E (mark N)) := by
    filter_upwards [hGuard D hWidth hDisc hPos hSide (g : ℂ) hv] with N hN
    have hW : scalarPart (W N).ordinary ≠ 0 := hN
    have hMarks := packet8WardSignedUVLog_normalizedDerivatives D g L hPos N a b J₁ J₂ E hW
    change deriv (fun s => E (logNormalized (X N (Pi.single i s)))) 0 =
      E (if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1)
    by_cases hi : i = 0
    · have hs (s : ℂ) : Pi.single (0 : Fin 2) s = ![s, 0] := by
        ext k
        fin_cases k <;> simp
      rw [ite_eq_left hi, hi]
      simp only [hs]
      exact hMarks.1
    · have hi' : i = 1 := by omega
      have hs (s : ℂ) : Pi.single (1 : Fin 2) s = ![0, s] := by
        ext k
        fin_cases k <;> simp
      rw [ite_eq_right hi, hi']
      simp only [hs]
      exact hMarks.2.1
  have hSupp : Packet9FourierSupportedIn r J :=
    packet9FourierSupportedIn_labelled (packet8TestPairs_subset_fourierSupportedPairs r ⟨ψ, hTests⟩) a b
  have hLimit := (hCutoff D hWidth hDisc hPos hSide hSupp (packet9InitialDensity D g)
    (g : ℂ) hu i S hS.ne_empty).congr' hEq
  have hMark : (if i = 0 then A.1 else A.2.1) = packet7C3UVMarkLimit mark := by
    change (if i = 0 then A.1 else A.2.1) =
      packet7C3UVMarkLimit (fun N =>
        if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1)
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      rfl
    · simp only [ite_eq_right hi]
      rfl
  rw [hMark]
  change _ = E (packet7C3UVMarkLimit mark)
  unfold packet7C3UVMarkLimit
  rw [map_sum, Finset.sum_eq_single S]
  · simpa only [E, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] using hLimit.limUnder_eq.symm
  · intro T _ hTS
    simp [E, Module.Basis.coord_apply, Ne.symm hTS]
  · simp

end TiltedIsing.Impl.RG.Weak51
