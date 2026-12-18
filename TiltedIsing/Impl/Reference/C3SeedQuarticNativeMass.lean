-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedQuarticPermutation
public import TiltedIsing.Impl.Reference.C3QuarticPinnedRestart
public import TiltedIsing.Impl.Reference.C3SeedFourierSeries
public import TiltedIsing.Impl.Reference.C3QuarticLimit
import all TiltedIsing.Impl.Reference.C3QuarticPinnedOrder
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import TiltedIsing.Impl.Reference.C3QuarticPlanePair
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import Mathlib.Tactic

/-! # Evaluation and the native C.3 quartic volume limit -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

private theorem quarticPhase_eq_retained (T : ℝ) (n : ℤ × ℤ) (ε : Fin 4 → Bool) :
    packet7C3QuarticFourierPhase T n ε = packet7C3RetainedFourierPhase T (fun _ => n) ε := by
  funext x
  unfold packet7C3QuarticFourierPhase packet7C3RetainedFourierPhase
  apply Finset.prod_congr rfl
  intro i _
  cases h : ε i <;> simp only [h, packet7C3RetainedPhaseSign, Bool.false_eq_true,
    ite_true, ite_false, one_smul, neg_one_smul]

/-- At one period the native quartic tests the evaluated measure in the
same sign convention as the sampled local quartic. The physical factor
is Δ, with a separate factor for the outgoing normalization. -/
theorem packet7C3UVRestart_quartic_eq_evaluatedTest_of_cutoffLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
      let s := packet7InitialRadius G / 2
      let c := packet7InitialRadius G
      let P := packet7C3Parameters G
      ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)], 1 ≤ s*L →
        ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
        (∀ M : ℕ, ∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
        ∀ (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L),
        ∀ (U : (Fin 4 → Bool × Bool) → ℕ → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ β r, IsFiniteMeasure (U β r).variation) →
        (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
          (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β (.inl 0)))
          atTop (𝓝 0)) →
        ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
        let d := g / (P.discriminant : ℂ)
        ∀ hMass : ∀ β, (∑' r, (d^(r+1) • U β r).variation univ) ≠ ⊤,
        let W β := referenceUV_sumCoefficients (fun r : ℕ => d^(r+1) • U β r) (hMass β)
        quarticKernel c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) =
          (P.discriminant : ℂ) * ∑ β, packet7C3QuarticPinnedTest c L (s*L) (0,0) hn β (W β) := by
  obtain ⟨γ, hγ, H⟩ :=
    packet7C3WardUVRestart_quartic_hasSum_of_pinnedLimits_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro G hWidth s c P L hL hs hFact hSide k hk top htop hn U hU hLim g hg d hMass W
  let b := packet7C3SeedLabelEquiv G 4 referenceTorus_jetToLabel
  have hNative := H G hWidth L hL hs hSide k hk top htop hn U hU hLim g hg
  have hFourier := (packet7C3RetainedFourier_hasSum_of_orderMass (s*L) (fun _ => (0,0))
    b d U hU hMass).mul_left (P.discriminant : ℂ)
  simp only [Function.comp_def] at hFourier
  have hTest (μ : (Fin 4 → Bool × Bool) → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
      (∑ β, packet7C3QuarticPinnedTest c L (s*L) (0,0) hn β (μ β)) =
        ∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) *
          ∫ᵛ x, packet7C3RetainedFourierPhase (s*L) (fun _ => (0,0)) (fun j => (b (π j)).2) x
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ (b ∘ π)] := by
    simp only [packet7C3QuarticPinnedTest, quarticPhase_eq_retained]
    exact packet7C3QuarticLabelSign_sum_eq_seedPermutations G c L (0,0) hn _
  rw [hTest]
  exact hNative.unique (HasSum.congr_fun hFourier fun r => by
    rw [hTest]
    ac_rfl)

/-- At one period the native quartic tests the evaluated measure in the
same sign convention as the sampled local quartic. The physical factor
is Δ, with a separate factor for the outgoing normalization. -/
theorem packet7C3UVRestart_quartic_eq_evaluatedTest_of_cutoffLimits
    (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∃ γ > 0, ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)], 1 ≤ s*L →
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
      (∀ M : ℕ, ∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
      ∀ (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L),
      ∀ (U : (Fin 4 → Bool × Bool) → ℕ → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ β r, IsFiniteMeasure (U β r).variation) →
      (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
        (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β (.inl 0)))
        atTop (𝓝 0)) →
      ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
      let d := g / (P.discriminant : ℂ)
      ∀ hMass : ∀ β, (∑' r, (d^(r+1) • U β r).variation univ) ≠ ⊤,
      let W β := referenceUV_sumCoefficients (fun r : ℕ => d^(r+1) • U β r) (hMass β)
      quarticKernel c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) =
        (P.discriminant : ℂ) * ∑ β, packet7C3QuarticPinnedTest c L (s*L) (0,0) hn β (W β) := by
  intro s c P
  have hs : 0 < s := packet7C3PositionScale_pos G
  obtain ⟨γ, hγ, H⟩ := packet7C3UVRestart_quartic_eq_evaluatedTest_of_cutoffLimits_on_compact
    {s} isCompact_singleton (singleton_subset_iff.mpr hs)
  exact ⟨γ, hγ, H G rfl⟩

/-- Evaluated measures converging in total variation give the first
native quartic readout in exactly the outgoing units of the sampled
subtraction. Both limits use the same plane measure. -/
theorem packet7C3Pretrim_quartic_eq_native_of_evaluatedVolume
    (G : AdaptedInfraredCutoffData) (g : ℂ)
    (V : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (U : ℝ → (Fin 4 → Bool × Bool) → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius G
    let s := c/2
    let P := packet7C3Parameters G
    let X := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g
    let ζ := 1 + P.scalarRatio (limitLocalValues c X)
    let N := packet7C3OrdinaryPhysicalCoefficients G V
    let V₄ β := ((P.discriminant : ℂ)⁻¹) • V 4 β
    (∀ L β, IsFiniteMeasure (U L β).variation) →
    (∀ β, IsFiniteMeasure (V₄ β).variation) →
    (∀ β, Tendsto (fun L => VectorMeasure.etvDist (V₄ β) (U L β)) atTop (𝓝 0)) →
    (∀ᶠ L in atTop, ∃ hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L,
      quarticKernel c L (X L) = (P.discriminant : ℂ) *
        ∑ β, packet7C3QuarticPinnedTest c L (s*L) (0,0) hn β (U L β)) →
    (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N 3 b).variation) →
    (∀ b, ∀ᵐ u ∂(referencePlanar_endpointMarks N 3 b).variation, u 0 = 0) →
    (((o4PretrimEndpoint G N).normalize ζ).localReadout (infraredScale G.shell 0)).quartic =
      packet7C3ComplexQuartic G 0 g := by
  intro c s P X ζ N V₄ hU hV hLim hNative hfin hpin
  have hs : 0 < s := packet7C3PositionScale_pos G
  obtain ⟨L₀, hn₀, _⟩ := hNative.exists
  let sign := packet7C3QuarticLabelSign c L₀ (0,0) hn₀
  have hT : Tendsto (fun L : ℝ => s*L) atTop atTop := tendsto_id.const_mul_atTop hs
  have hQuartic : Tendsto (fun L => quarticKernel c L (X L)) atTop
      (𝓝 ((P.discriminant : ℂ) * ∑ β, sign β * V₄ β univ)) := by
    have hPair (β : Fin 4 → Bool × Bool) := by
      let finitePlane := hV β
      exact packet7C3QuarticPhase_pair_tendsto_mass _ hT (0,0) (fun j => (β j).2)
        (fun L => U L β) (V₄ β) (Eventually.of_forall fun L => hU L β) (hLim β)
    have h := (tendsto_finsetSum Finset.univ (fun β _ =>
      (hPair β).const_mul (sign β))).const_mul (P.discriminant : ℂ)
    refine h.congr' ?_
    filter_upwards [hNative] with L hL
    obtain ⟨hn, he⟩ := hL
    rw [he]
    simp only [packet7C3QuarticPinnedTest, sign,
      packet7C3QuarticLabelSign_eq c L c L₀ (0,0) (0,0) hn hn₀]
  have hΔ : (P.discriminant : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne'
  have hMass : (P.discriminant : ℂ) * ∑ β, sign β * V₄ β univ =
      ∑ β, sign β * V 4 β univ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [V₄, VectorMeasure.smul_apply, smul_eq_mul]
    rw [mul_left_comm, ← mul_assoc (P.discriminant : ℂ), mul_inv_cancel₀ hΔ, one_mul]
  rw [packet7C3Pretrim_quartic_eq_labelMass_of_finitePinned G c L₀ _ (0,0) hn₀ V ζ hfin hpin]
  change _ = (limitLocalValues c X).quartic / ζ^2
  change _ = (limUnder atTop fun L => quarticKernel c L (X L)) / ζ^2
  rw [hQuartic.limUnder_eq, hMass, div_eq_mul_inv, ← inv_pow, mul_comm]

end TiltedIsing.Impl.Reference
