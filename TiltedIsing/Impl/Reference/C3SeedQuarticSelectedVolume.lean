-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedQuarticNativeMass
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import TiltedIsing.Impl.RG.ReferencePlanarEndpointSupport
import TiltedIsing.Impl.Reference.C3SeedCommonVolume
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import TiltedIsing.Impl.RG.ReferencePlanarPhysicalMarkBound
import Mathlib.Tactic

/-! # The initial quartic subtraction on the actual C.3 cutoff -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

/-- The actual native restart uses the chart's dyadic shift and top
dilation. Read its quartic at each sufficiently large physical period
from the evaluated coefficient at the rescaled period. -/
theorem packet7C3RestartQuartic_eventually_of_cutoffLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
      let s := packet7InitialRadius G / 2
      let c := packet7InitialRadius G
      let P := packet7C3Parameters G
      ∃ top : NativeUVC3TopDilation,
        ∀ (U : Ici (1 : ℝ) → (Fin 4 → Bool × Bool) → ℕ →
          VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (_hFinite : ∀ T β r, IsFiniteMeasure (U T β r).variation),
        (∀ (T : Ici (1 : ℝ)) β r,
          let hT : 0 < T.val := zero_lt_one.trans_le T.property
          letI _positivePeriod : Fact (0 < T.val) := ⟨hT⟩
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U T β r)
            (nativeUVC3TopCoefficient T.val s hT (packet7C3PositionScale_pos G)
              top 0 M (r+1) Fin.elim0 β (.inl 0))) atTop (𝓝 0)) →
        ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
        let u := g / (P.discriminant : ℂ)
        ∀ (hU : ∀ T β, (∑' r, (u^(r+1) • U T β r).variation univ) ≠ ⊤),
        ∀ᶠ L : ℝ in atTop, ∃ hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L,
          quarticKernel c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) =
            (P.discriminant : ℂ) * ∑ β, packet7C3QuarticPinnedTest c L (s*L) (0,0) hn β
              (referenceUV_sumCoefficients
                (fun r : ℕ => u^(r+1) • U ⟨max 1 (s*L), le_max_left _ _⟩ β r)
                (hU ⟨max 1 (s*L), le_max_left _ _⟩ β)) := by
  obtain ⟨γ, hγ, H⟩ :=
    packet7C3UVRestart_quartic_eq_evaluatedTest_of_cutoffLimits_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro G hWidth s c P
  obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier G
  have hs' : 0 < c / 2 := hs
  have hc : 0 < c := by linarith only [hs']
  refine ⟨top, ?_⟩
  intro U hFinite hCutoff g hg u hU
  have hMode := eventually_minimalMode_mem c hc (m := (0, 0)) (Or.inl rfl)
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ s*L :=
    (tendsto_id.const_mul_atTop hs).eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop (0 : ℝ), hSide, hMode] with L hL hSL hn
  let T : Ici (1 : ℝ) := ⟨s*L, hSL⟩
  let positivePeriod : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
  have hT : (⟨max 1 (s*L), le_max_left _ _⟩ : Ici (1 : ℝ)) = T :=
    Subtype.ext (max_eq_right hSL)
  have he := H G hWidth L hL hs hSL k hk top (htop L hL) hn (U T) (hFinite T)
    (hCutoff T) g hg (hU T)
  refine ⟨hn, he.trans ?_⟩
  exact congrArg (fun (t : Ici (1 : ℝ)) => (P.discriminant : ℂ) * ∑ β,
    packet7C3QuarticPinnedTest c L (s*L) (0,0) hn β
      (referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • U t β r) (hU t β))) hT.symm

/-- At degree four, the rescaled cutoff readout and the volume limit
use the same evaluated signed endpoint. Multiplying that endpoint by
the physical factor Δ gives the local quartic on the native
outgoing field normalization. -/
theorem packet7C3Pretrim_quartic_eq_native_of_cutoffLimits_and_volume_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
      let s := packet7InitialRadius G / 2
      let c := packet7InitialRadius G
      let P := packet7C3Parameters G
      ∃ top : NativeUVC3TopDilation,
        ∀ (U : Ici (1 : ℝ) → (Fin 4 → Bool × Bool) → ℕ →
          VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ T β r, IsFiniteMeasure (U T β r).variation) →
        (∀ (T : Ici (1 : ℝ)) β r,
          let hT : 0 < T.val := zero_lt_one.trans_le T.property
          letI _positivePeriod : Fact (0 < T.val) := ⟨hT⟩
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U T β r)
            (nativeUVC3TopCoefficient T.val s hT (packet7C3PositionScale_pos G)
              top 0 M (r+1) Fin.elim0 β (.inl 0))) atTop (𝓝 0)) →
        ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
        ∀ (hU : ∀ T β, (∑' r, ((g / (P.discriminant : ℂ))^(r+1) • U T β r).variation univ) ≠ ⊤)
          (V : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ β, IsFiniteMeasure (((P.discriminant : ℂ)⁻¹) • V 4 β).variation) →
        (∀ β, Tendsto (fun T : Ici (1 : ℝ) =>
          VectorMeasure.etvDist (((P.discriminant : ℂ)⁻¹) • V 4 β)
            (referenceUV_sumCoefficients
              (fun r : ℕ => (g / (P.discriminant : ℂ))^(r+1) • U T β r) (hU T β)))
            atTop (𝓝 0)) →
        let ζ := 1 + P.scalarRatio
          (limitLocalValues c (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g))
        let N := packet7C3OrdinaryPhysicalCoefficients G V
        (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N 3 b).variation) →
        (∀ b, ∀ᵐ y ∂(referencePlanar_endpointMarks N 3 b).variation, y 0 = 0) →
        (((o4PretrimEndpoint G N).normalize ζ).localReadout (infraredScale G.shell 0)).quartic =
          packet7C3ComplexQuartic G 0 g := by
  obtain ⟨γ, hγ, H⟩ := packet7C3RestartQuartic_eventually_of_cutoffLimits_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro G hWidth s c P
  obtain ⟨top, H⟩ := H G hWidth
  refine ⟨top, ?_⟩
  intro U hFinite hCutoff g hg hU V hV hVolume ζ N hfin hpin
  let T (L : ℝ) : Ici (1 : ℝ) := ⟨max 1 (s*L), le_max_left _ _⟩
  have hs : 0 < s := packet7C3PositionScale_pos G
  have hT : Tendsto T atTop atTop := tendsto_Ici_atTop.mpr
    (tendsto_atTop_mono (fun L => le_max_right (1 : ℝ) (s*L)) (tendsto_id.const_mul_atTop hs))
  let W (L : ℝ) (β : Fin 4 → Bool × Bool) :=
    referenceUV_sumCoefficients (fun r : ℕ => (g / (P.discriminant : ℂ))^(r+1) • U (T L) β r)
      (hU (T L) β)
  exact packet7C3Pretrim_quartic_eq_native_of_evaluatedVolume G g V W
    (fun L β => referencePlanar_endpointSeries_finite _ (hU (T L) β)) hV
    (fun β => (hVolume β).comp hT) (H U hFinite hCutoff g hg hU) hfin hpin

private theorem quarticEndpointMarks_support
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hfin : ∀ β, IsFiniteMeasure (ν 4 β).variation)
    (hpin : ∀ β, ∀ᵐ x ∂(ν 4 β).variation, x (.inl 0) = 0)
    (α : Fin 4 → Fin 4) :
    let μ := referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G ν) 3 α
    IsFiniteMeasure μ.variation ∧ ∀ᵐ x ∂μ.variation, x 0 = 0 := by
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  let ν' f β := ν f (packet7C3SeedLabelEquiv G f β)
  let β := packet7C3SeedLabelEquiv G 4 (referenceTorus_jetToLabel ∘ α)
  intro μ
  change IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure
      (fun f β => (ν' f β).map (fun x => e ∘ x)) 2 α).variation ∧
    ∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure
      (fun f β => (ν' f β).map (fun x => e ∘ x)) 2 α).variation, x 0 = 0
  rw [referencePlanar_positionMap_labelConversion]
  have hMark : referenceTorus_uvLimitMarkMeasure ν' 2 α =
      (ν 4 β).map (referenceTorus_dropSources 4) := by
    simp only [referenceTorus_uvLimitMarkMeasure, ite_eq_left (by decide : Even (2+2)), ν', β]
  rw [hMark]
  let finiteSource := hfin β
  let finiteMarked : IsFiniteMeasure ((ν 4 β).map (referenceTorus_dropSources 4)).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  refine ⟨isFiniteMeasure_of_le _ VectorMeasure.variation_map_le, ?_⟩
  apply referencePlanar_positionMap_pin e 0
  apply ae_mono VectorMeasure.variation_map_le
  exact (ae_map_iff (μ := (ν 4 β).variation)
    (referenceTorus_dropSources_measurable 4).aemeasurable
    (p := fun x : Fin 4 → ℝ × ℝ => x 0 = 0)
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mpr (hpin β)

/-- For a supplied width in the compact family, the geometric
cutoff and volume estimates of the sampled ordinary seed give the
scale-zero quartic in the native outgoing units (§5.7.1 [`sec:sharp-source-flow`]).
The evaluated measure is the one used to construct the sampled seed. -/
theorem packet7C3Pretrim_quartic_eq_native_of_seedVolume_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData) (hWidth : packet7InitialRadius G / 2 ∈ K),
      let s := packet7InitialRadius G / 2
      let c := packet7InitialRadius G
      let P := packet7C3Parameters G
      let w : K := ⟨s,hWidth⟩
        ∀ (U : (Fin 4 → Bool × Bool) → K → Ici (1 : ℝ) → ℕ →
          VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (V : (Fin 4 → Bool × Bool) → K → ℕ → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (A δ : (Fin 4 → Bool × Bool) → ℝ≥0∞),
        (∀ β, A β ≠ ⊤) → (∀ β, 0 < δ β) →
        (∀ β (a : K) (L : Ici (1 : ℝ)) top M,
          let hL := zero_lt_one.trans_le L.property
          letI _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
          (∑' r, (δ β)^r * VectorMeasure.etvDist (U β a L r)
            (nativeUVC3TopCoefficient L a hL (hpos a.property) top 0 M r Fin.elim0 β (.inl 0))) ≤
              A β * (3/4 : ℝ≥0∞)^M) →
        (∀ β r ε, 0 < ε → ∀ᶠ L in (atTop : Filter (Ici (1 : ℝ))), ∀ a : K,
          VectorMeasure.etvDist (U β a L r) (V β a r) ≤ ε) →
        ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
        ∀ (ν : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (hV : ∀ β, (∑' r : ℕ, ((g / (P.discriminant : ℂ))^(r+1) • V β w (r+1)).variation univ) ≠ ⊤),
        (∀ β, ν 4 β = (packet7C3SeedPhysicalFactor G 4 : ℂ) •
          referenceUV_sumCoefficients (fun r : ℕ => (g / (P.discriminant : ℂ))^(r+1) • V β w (r+1)) (hV β)) →
        let ζ := 1 + P.scalarRatio
          (limitLocalValues c (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g))
        let N := packet7C3OrdinaryPhysicalCoefficients G ν
        (((o4PretrimEndpoint G N).normalize ζ).localReadout (infraredScale G.shell 0)).quartic =
          packet7C3ComplexQuartic G 0 g := by
  obtain ⟨γ, hγ, H⟩ := packet7C3Seed_sameFamily_evaluatedVolume_of_geometricCutoff K hK hpos
  obtain ⟨η, hη, HQ⟩ := packet7C3Pretrim_quartic_eq_native_of_cutoffLimits_and_volume_on_compact K hK hpos
  refine ⟨min γ η, lt_min hγ hη, ?_⟩
  intro G hWidth s c P w
  obtain ⟨top, HQ⟩ := HQ G hWidth
  intro U V A δ hA hδ hCut hVolume g hg ν hV hν ζ N
  let u := g / (P.discriminant : ℂ)
  have hFin β := (H 4 (by decide) β (U β) (V β) (A β) (δ β) (hA β) (hδ β)
    (hCut β) (hVolume β) w).1
  have hPin β := (H 4 (by decide) β (U β) (V β) (A β) (δ β) (hA β) (hδ β)
    (hCut β) (hVolume β) w).2.1
  have hLim β := (H 4 (by decide) β (U β) (V β) (A β) (δ β) (hA β) (hδ β)
    (hCut β) (hVolume β) w).2.2 u (hg.trans_le (min_le_left _ _))
  choose hU hP hLim using hLim
  let E β := referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • V β w (r+1)) (hV β)
  have hΔ : (P.discriminant : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne'
  have hUnscale β : ((P.discriminant : ℂ)⁻¹) • ν 4 β = E β := by
    rw [hν β, packet7C3SeedPhysicalFactor_four, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hΔ, one_smul]
  have hEFin β : IsFiniteMeasure (E β).variation :=
    referencePlanar_endpointSeries_finite _ (hV β)
  have hνFin β : IsFiniteMeasure (ν 4 β).variation := by
    rw [hν β, VectorMeasure.variation_smul]
    let finiteEvaluated := hEFin β
    infer_instance
  have hνPin β : ∀ᵐ x ∂(ν 4 β).variation, x (.inl 0) = 0 := by
    rw [hν β, VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure
      (referenceTorus_sumCoefficients_ae (fun r => V β w (r+1)) (fun r => u^(r+1))
        (hV β) (fun x => x (.inl 0) = 0) (hPin β)) _
  refine HQ (fun L β r => U β w L (r+1)) (fun L β r => hFin β L (r+1)) ?_
    g (hg.trans_le (min_le_right _ _)) (fun L β => hU β L) ν
    (fun β => by rw [hUnscale β]; exact hEFin β) ?_
    (fun α => (quarticEndpointMarks_support G ν hνFin hνPin α).1)
    (fun α => (quarticEndpointMarks_support G ν hνFin hνPin α).2)
  · intro L β r hL
    let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
    exact packet7C3Seed_orderCutoff_tendsto_of_geometric (U β w L) _
      (hδ β) (hA β) (hCut β w L top) (r+1)
  · intro β
    rw [hUnscale β]
    exact (hLim β).congr' (Eventually.of_forall fun _ => VectorMeasure.etvDist_comm _ _)

end TiltedIsing.Impl.Reference
