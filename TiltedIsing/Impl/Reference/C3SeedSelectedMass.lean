-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedChiralEvaluation
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import all TiltedIsing.Impl.Reference.C3SelectedSeedKinetic
import all TiltedIsing.Impl.Reference.C3QuarticRestartHolomorphy
import TiltedIsing.Impl.Reference.C3QuarticInversion
import TiltedIsing.Impl.Reference.C3SeedCommonVolume
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusMarkKernelSymmetry
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import Mathlib.Tactic

/-! # Zero initial mass on the compact C.3 ordinary seed -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

private theorem nativeRestartMass_eq_zero_of_probeSeries
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (hSide : 1 ≤ (packet7InitialRadius G / 2)*L) (ω : ℤˣ)
    (γ : ℝ) (hγ : 0 < γ)
    (a : (ℤ × ℤ) → ℕ → ℂ)
    (hSeries : let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      ∀ n ∈ ({(0,0),(-1,0),(0,-1),(-1,-1)} : Finset (ℤ × ℤ)),
      ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
        HasSum (fun r => (g / (P.discriminant : ℂ))^(r+1) * a n r)
          (twoPointKernel c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) n ω))
    (g : ℂ) (hg : ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ < γ/2) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    (finiteLocalValues c L
      (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)).nu ω = 0 := by
  classical
  dsimp only
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let V g := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
  let R := γ * P.discriminant
  have hΔ : 0 < P.discriminant := P.discriminant_pos
  have hR : 0 < R := mul_pos hγ hΔ
  have hNorm (q : ℂ) : ‖q / (P.discriminant : ℂ)‖ = ‖q‖ / P.discriminant := by
    rw [norm_div, Complex.norm_of_nonneg hΔ.le]
  have hProbe (n : ℤ × ℤ) (hn : n ∈ ({(0,0),(-1,0),(0,-1),(-1,-1)} : Finset (ℤ × ℤ))) :
      AnalyticOnNhd ℂ (fun q => twoPointKernel c L (V q) n ω) (ball 0 (R/2)) := by
    apply restartHolomorphy_of_hasSum hR (a n)
    intro q hq
    apply hSeries n hn q
    rw [hNorm, div_lt_iff₀ hΔ]
    exact mem_ball_zero_iff.mp hq
  let F (q : ℂ) := (finiteLocalValues c L (V q)).nu ω
  have hAnalytic : AnalyticOnNhd ℂ F (ball 0 (R/2)) := by
    exact ((((hProbe (0,0) (by simp)).add (hProbe (-1,0) (by simp))).add
      (hProbe (0,-1) (by simp))).add (hProbe (-1,-1) (by simp))).div_const
  obtain ⟨ε,hε,H⟩ := packet7C3NativePotential_finiteLocalValues_nu_eq_zero G
  have hNear : ∀ᶠ q : ℂ in 𝓝 0, F q = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (mul_pos hε hΔ)] with q hq
    apply H q _ L hL hSide 0 ω
    rw [hNorm, div_lt_iff₀ hΔ]
    exact mem_ball_zero_iff.mp hq
  have hg' : g ∈ ball 0 (R/2) := by
    apply mem_ball_zero_iff.mpr
    rw [hNorm, div_lt_iff₀ hΔ] at hg
    rw [show R/2 = (γ/2) * P.discriminant by dsimp only [R]; ring]
    exact hg
  exact hAnalytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) (R/2)).isPreconnected (Metric.mem_ball_self (half_pos hR)) hNear hg'

/-- The degree-two witnesses of the compact sampled ordinary seed give zero
normalized sampled mass in both chiralities on one disc for all chart widths.
The moving antiperiodic probes use the actual dilated top cutoff of the native restart. -/
theorem packet7C3Pretrim_normalizedNu_eq_zero_of_seedVolume_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData) (hWidth : packet7InitialRadius G / 2 ∈ K),
      let c := packet7InitialRadius G
      let P := packet7C3Parameters G
      let w : K := ⟨c/2, hWidth⟩
      ∀ (U : (Fin 2 → Bool × Bool) → K → Ici (1 : ℝ) → ℕ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : (Fin 2 → Bool × Bool) → K → ℕ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (A δ : (Fin 2 → Bool × Bool) → ℝ≥0∞),
        (∀ β, A β ≠ ⊤) → (∀ β, 0 < δ β) →
        (∀ β (a : K) (L : Ici (1 : ℝ)) (top : NativeUVC3TopDilation) (M : ℕ),
          let hL : 0 < L.val := zero_lt_one.trans_le L.property
          (∑' r, (δ β)^r * VectorMeasure.etvDist (U β a L r)
            (@nativeUVC3TopCoefficient 2 0 L.val a.val ⟨hL⟩ hL (hpos a.property) top 0 M r
              Fin.elim0 β (.inl 0))) ≤
              A β * (3/4 : ℝ≥0∞)^M) →
        (∀ β r ε, 0 < ε → ∀ᶠ L in (atTop : Filter (Ici (1 : ℝ))), ∀ a : K,
          VectorMeasure.etvDist (U β a L r) (V β a r) ≤ ε) →
        ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
        let u := g / (P.discriminant : ℂ)
        ∀ (ν : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (hV : ∀ β, (∑' r, (u^(r+1) • V β w (r+1)).variation univ) ≠ ⊤),
        (∀ β, ν 2 β = (packet7C3SeedPhysicalFactor G 2 : ℂ) •
          referenceUV_sumCoefficients (fun r => u^(r+1) • V β w (r+1)) (hV β)) →
        let ζ := 1 + P.scalarRatio
          (limitLocalValues c (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g))
        let N := packet7C3OrdinaryPhysicalCoefficients G ν
        ∀ a : Fin 2, (((o4PretrimEndpoint G N).normalize ζ).localReadout
          (infraredScale G.shell 0)).nu a = 0 := by
  classical
  obtain ⟨γ, hγ, H⟩ := packet7C3Seed_sameFamily_evaluatedVolume_of_geometricCutoff K hK hpos
  obtain ⟨η, hη, HSeries⟩ := packet7C3Native_twoPoint_hasSum_of_pinnedLimits_on_compact K hK hpos
  refine ⟨min γ (η/2), lt_min hγ (half_pos hη), ?_⟩
  intro G hWidth c P w U V A δ hA hδ hCut hVolume g hg u ν hV hν ζ N a
  have hgVolume : ‖g / (P.discriminant : ℂ)‖ < γ := hg.trans_le (min_le_left _ _)
  have hgHalf : ‖g / (P.discriminant : ℂ)‖ < η/2 := hg.trans_le (min_le_right _ _)
  have hgSeries := hgHalf.trans (half_lt_self hη)
  let s := c / 2
  let C : ℂ := (s : ℂ) * (P.sqrtDisc : ℂ)
  let b (r : ℕ) := u^(r+1)
  let T (L : ℝ) : Ici (1 : ℝ) := ⟨max 1 (s*L), le_max_left _ _⟩
  let U' (L : ℝ) (β : Fin 2 → Bool × Bool) (r : ℕ) := U β w (T L) (r+1)
  obtain ⟨hs, k, hk, top, hTop⟩ := packet7C3_selectedTopCarrier G
  have hc : 0 < c := by linarith only [show 0 < c/2 from hs]
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ s*L :=
    (tendsto_id.const_mul_atTop hs).eventually_ge_atTop 1
  have hT : Tendsto T atTop atTop := tendsto_Ici_atTop.mpr
    (tendsto_atTop_mono (fun L => le_max_right (1 : ℝ) (s*L)) (tendsto_id.const_mul_atTop hs))
  have hCommon β := H 2 (by decide) β (U β) (V β) (A β) (δ β) (hA β) (hδ β)
    (hCut β) (hVolume β) w
  have hFin β := (hCommon β).1
  have hPin β := (hCommon β).2.1
  have hLim β := (hCommon β).2.2 u hgVolume
  choose hU hP hLim using hLim
  have hνScale β : ν 2 β = C •
      referenceUV_sumCoefficients (fun r => b r • V β w (r+1)) (hV β) := by
    rw [hν β, packet7C3SeedPhysicalFactor_two, Complex.ofReal_mul]
  have hνFin β : IsFiniteMeasure (ν 2 β).variation := by
    rw [hνScale β, VectorMeasure.variation_smul]
    let finiteEvaluated := referencePlanar_endpointSeries_finite _ (hV β)
    infer_instance
  have hνPin β : ∀ᵐ x ∂(ν 2 β).variation, x (.inl 0) = 0 := by
    rw [hνScale β, VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure
      (referenceTorus_sumCoefficients_ae (fun r => V β w (r+1)) b
        (hV β) (fun x => x (.inl 0) = 0) (hPin β)) _
  have hMass (L : ℝ) (β : Fin 2 → Bool × Bool) :
      (∑' r, ((b r * C) • U' L β r).variation univ) ≠ ⊤ := by
    have hTerm (r : ℕ) :
        ((b r * C) • U' L β r).variation univ =
          ‖C‖ₑ * (b r • U' L β r).variation univ := by
      rw [mul_comm, ← smul_smul, VectorMeasure.variation_smul]
      rfl
    simp only [hTerm, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top enorm_ne_top (hU β (T L))
  have hScale (L : ℝ) (β : Fin 2 → Bool × Bool) :
      referenceUV_sumCoefficients (fun r => (b r * C) • U' L β r) (hMass L β) =
        C • referenceUV_sumCoefficients (fun r => b r • U' L β r) (hU β (T L)) := by
    simpa only [VectorMeasure.map_id] using
      referenceUV_sumCoefficients_smul_map (fun r => b r • U' L β r)
        (fun r => (b r * C) • U' L β r) (hU β (T L)) (hMass L β)
        C id measurable_id (fun r => by rw [VectorMeasure.map_id, smul_smul, mul_comm C])
  let W L β := referenceUV_sumCoefficients (fun r => (b r * C) • U' L β r) (hMass L β)
  have hVar (β : Fin 2 → Bool × Bool) :
      Tendsto (fun L => VectorMeasure.etvDist (ν 2 β) (W L β)) atTop (𝓝 0) := by
    have hDist (L : ℝ) :
        VectorMeasure.etvDist (ν 2 β)
          (referenceUV_sumCoefficients (fun r => (b r * C) • U' L β r) (hMass L β)) =
        ‖C‖ₑ * VectorMeasure.etvDist
          (referenceUV_sumCoefficients (fun r => b r • U' L β r) (hU β (T L)))
          (referenceUV_sumCoefficients (fun r => b r • V β w (r+1)) (hP β)) := by
      rw [hνScale β, hScale L β, VectorMeasure.etvDist_comm, VectorMeasure.etvDist,
        ← smul_sub, VectorMeasure.variation_smul]
      rfl
    have hScaled := ENNReal.Tendsto.const_mul (a := ‖C‖ₑ)
      ((hLim β).comp hT) (Or.inr enorm_ne_top)
    rw [mul_zero] at hScaled
    exact hScaled.congr fun L => (hDist L).symm
  let S : Finset (ℤ × ℤ) := {(0,0),(-1,0),(0,-1),(-1,-1)}
  let ω := packet7C3Chirality (referenceLatticeOrientedFlavor G a)
  let χ := decide (referenceLatticeOrientedFlavor G a = 0)
  let F := o4ContinuumEndpointSymbol N 1 (jetQuadraticLabels a) (fun _ => 0)
  let V₀ g L := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
  let α (L : ℝ) (n : ℤ × ℤ) (r : ℕ) := C * ∑ β,
    packet7C3ChiralUVQuadraticTest (decide (ω = 1)) (adaptedMode (s*L) n) β (U' L β r)
  have hLocal : ∀ᶠ L : ℝ in atTop,
      (finiteLocalValues c L (V₀ g L)).nu ω = 0 ∧
      ∀ n ∈ S, twoPointKernel c L (V₀ g L) n ω =
        ∑ β, packet7C3ChiralUVQuadraticTest χ (adaptedMode (s*L) n) β (W L β) := by
    have hModes : ∀ᶠ L : ℝ in atTop,
        ∀ n ∈ ({(0,0),(-1,0),(0,-1),(-1,-1)} : Finset (ℤ × ℤ)), n ∈ irModes c L := by
      rw [eventually_all_finset]
      intro n hn
      apply eventually_minimalMode_mem c hc
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hn
    filter_upwards [eventually_gt_atTop (0 : ℝ), hSide, hModes] with L hL hSL hModes
    let positivePeriod : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
    let L' : Ici (1 : ℝ) := ⟨s*L, hSL⟩
    have hPeriod : T L = L' := Subtype.ext (max_eq_right hSL)
    have hCutoff (β : Fin 2 → Bool × Bool) (r : ℕ) :
        Tendsto (fun M : ℕ => VectorMeasure.etvDist (U' L β r)
          (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M
            (r+1) Fin.elim0 β (.inl 0))) atTop (𝓝 0) := by
      have hEq : U' L β r = U β w L' (r+1) :=
        congrArg (fun p : Ici (1 : ℝ) => U β w p (r+1)) hPeriod
      simp only [hEq]
      exact packet7C3Seed_orderCutoff_tendsto_of_geometric (U β w L') _
        (hδ β) (hA β) (hCut β w L' top) (r+1)
    have hSeries (n : ℤ × ℤ) (hn : n ∈ S) (q : ℂ)
        (hq : ‖q / (P.discriminant : ℂ)‖ < η) :=
      HSeries G hWidth L hL hs hSL k hk top (hTop L hL) n (hModes n hn) ω
        (U' L) (fun β r => hFin β (T L) (r+1)) hCutoff q hq
    refine ⟨nativeRestartMass_eq_zero_of_probeSeries G L hL hSL ω η hη (α L) ?_ g hgHalf, ?_⟩
    · intro P' c' n hn q hq
      refine (hSeries n hn q hq).congr_fun fun r => ?_
      dsimp only [α, C, s, c, P]
      exact (mul_assoc _ _ _).symm
    · intro n hn
      have hχ : decide (ω = 1) = χ := by
        change decide (packet7C3Chirality (referenceLatticeOrientedFlavor G a) = 1) =
          decide (referenceLatticeOrientedFlavor G a = 0)
        generalize referenceLatticeOrientedFlavor G a = v
        fin_cases v <;> norm_num [packet7C3Chirality]
      have h := packet7C3Native_twoPoint_eq_evaluated_of_chiralSeries G L g n ω (U' L)
        (fun β r => hFin β (T L) (r+1)) (hMass L) (hSeries n hn g hgSeries)
      change _ = ∑ β, packet7C3ChiralUVQuadraticTest (decide (ω = 1))
        (adaptedMode (s*L) n) β (W L β) at h
      rwa [hχ] at h
  have hLimit (n : ℤ × ℤ) (hn : n ∈ S) :
      Tendsto (fun L => twoPointKernel c L (V₀ g L) n ω) atTop (𝓝 (-F)) :=
    packet7C3Native_twoPoint_tendsto_of_evaluatedChiralVolume G g a n ν W hνFin
      (Eventually.of_forall fun L β => referencePlanar_endpointSeries_finite _ (hMass L β))
      hVar (hLocal.mono fun _ h => h.2 n hn)
  have hSum := (((hLimit (0,0) (by simp [S])).add (hLimit (-1,0) (by simp [S]))).add
    (hLimit (0,-1) (by simp [S]))).add (hLimit (-1,-1) (by simp [S]))
  have hLimitMass : Tendsto (fun L => (finiteLocalValues c L (V₀ g L)).nu ω) atTop (𝓝 (-F)) := by
    have h := hSum.div_const (4 : ℂ)
    change Tendsto (fun L => (finiteLocalValues c L (V₀ g L)).nu ω) atTop
      (𝓝 ((-F + -F + -F + -F) / (4 : ℂ))) at h
    rwa [show (-F + -F + -F + -F) / (4 : ℂ) = -F by ring] at h
  have hZero : Tendsto (fun L => (finiteLocalValues c L (V₀ g L)).nu ω) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hLocal.mono fun _ h => h.1.symm)
  have hF : F = 0 := neg_eq_zero.mp (tendsto_nhds_unique hLimitMass hZero)
  have hSymbol : (o4PretrimEndpoint G N).symbol 1 (jetQuadraticLabels a) (fun _ => 0) = F := by
    apply o4PretrimEndpoint_quadratic_of_finitePinned G N a 0 _
      (fun α => (kineticEndpointMarks_support G ν hνFin hνPin α).1)
      (fun α => (kineticEndpointMarks_support G ν hνFin hνPin α).2)
    simpa using (jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0).1.le
  change ((o4PretrimEndpoint G N).normalize ζ).symbol 1 (jetQuadraticLabels a) (fun _ => 0) /
    (infraredScale G.shell 0 : ℂ) = 0
  rw [JetKernel.symbol_normalize, hSymbol, hF, mul_zero, zero_div]

end TiltedIsing.Impl.Reference
