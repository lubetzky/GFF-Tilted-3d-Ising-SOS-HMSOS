-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SelectedSeedKinetic
public import TiltedIsing.Impl.Reference.C3SeedKineticAxesReadout
import all TiltedIsing.Impl.Reference.C3SelectedSeedKinetic
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import TiltedIsing.Impl.Reference.C3SeedCommonVolume
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import Mathlib.Tactic

/-! # Initial kinetic matching on the selected C.3 sampled seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On the selected ordinary seed, the same measure witnesses give
the quartic and both canonical slopes in each oriented chirality
of the physical chart at the initial cutoff. The radius is common to the selected
member's weights and dressed parameters (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3Selected_sampledOrdinarySeed_withAllKineticSlopesAndQuartic
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S d D : ℝ, 0 < S ∧ 0 < d ∧ ∃ hD : 0 < D,
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let K := Icc (s.val / 2 / Real.sqrt D) (s.val / 2 / Real.sqrt d)
      let hpos : K ⊆ Ioi 0 := fun _ h =>
        (div_pos (half_pos s.property) (Real.sqrt_pos.mpr hD)).trans_le h.1
      ∃ η R C : ℝ, 0 < η ∧ 0 < R ∧ 0 < C ∧
        ∃ (V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ f (hf : 2 ≤ f) α,
          let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
          ∃ (U : K → {L : ℝ // 1 ≤ L} → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (A δ : ℝ≥0∞), A ≠ ⊤ ∧ 0 < δ ∧
            (∀ (w : K) (L : {L : ℝ // 1 ≤ L}) top M,
              let hL := zero_lt_one.trans_le L.property
              letI _positiveL : Fact (0 < L.val) := ⟨hL⟩
              (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
                (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 α j)) ≤
                  A * (3/4 : ℝ≥0∞)^M) ∧
            (∀ r ε, 0 < ε → ∀ᶠ L in (atTop : Filter {L : ℝ // 1 ≤ L}), ∀ w : K,
              VectorMeasure.etvDist (U w L r) (V f hf α w r) ≤ ε)) ∧
        ∀ i, let G := packet7C3SelectedChart P i
          ∃ hs : packet7InitialRadius G / 2 ∈ K,
          ∀ g : ℂ, ‖g‖ ≤ R →
            let Q := packet7C3Parameters G
            let c := packet7InitialRadius G
            let w : K := ⟨c/2,hs⟩
            let u := g / (Q.discriminant : ℂ)
            let B f α r := if hf : 2 ≤ f then V f hf α w r else 0
            let z := Q.scalarRatio (limitLocalValues c
              (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g))
            ∃ (hfinite : ∀ f α, (∑' r : ℕ, (u^(r+1) • B f α (r+1)).variation univ) ≠ ⊤),
              let ν f α := (packet7C3SeedPhysicalFactor G f : ℂ) •
                referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • B f α (r+1)) (hfinite f α)
              let A := packet7C3SampledOrdinarySeed G ν (1+z)
              let N := packet7C3OrdinaryPhysicalCoefficients G ν
              A.IsIrrelevant ∧ A.normAt η ρ (s.val/2) ≤ ENNReal.ofReal (C * ‖g‖) ∧
              (((o4PretrimEndpoint G N).normalize (1+z)).localReadout (infraredScale G.shell 0)).quartic =
                packet7C3ComplexQuartic G 0 g ∧
              ∀ (a : Fin 2) (first : Bool),
                let ω := packet7C3Chirality (referenceLatticeOrientedFlavor G a)
                let grad := (limitLocalValues c
                  (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g)).grad ω
                HasDerivAt (fun t : ℝ => (o4PretrimEndpoint G N).symbol 1 (jetQuadraticLabels a)
                  (fun _ => Q.chart (if first then (t,0) else (0,t))))
                  (-(if first then grad.1 else grad.2)) 0 := by
  obtain ⟨S,d,D,hS,hd,hD,H⟩ := packet7C3Selected_sampledOrdinarySeed_withQuartic
    support ρ hsupport hρ
  obtain ⟨S',d',_,hS',hd',_,HDet⟩ := packet7C3Selected_restartGeometry support hsupport
  refine ⟨min S S', d, D, lt_min hS hS', hd, hD, ?_⟩
  intro W s b P hs K hpos
  obtain ⟨η,R,C,hη,hR,hC,V,hV,hSample⟩ := H W s b P (hs.trans (min_le_left _ _))
  obtain ⟨ε,hε,HKinetic⟩ :=
    packet7C3Pretrim_hasDerivAt_negNativeGrad_of_seedOrders K isCompact_Icc hpos
  obtain ⟨γ,A,hγ,hA,HMoment⟩ :=
    packet7C3Seed_quadraticDisplacementMoment_of_geometricCutoff K isCompact_Icc hpos
  obtain ⟨_,_,HCommon⟩ := packet7C3Seed_sameFamily_evaluatedVolume_of_geometricCutoff K isCompact_Icc hpos
  have hOrders := fun β : Fin 2 → Bool × Bool => hV 2 (by decide) β
  dsimp only at hOrders
  choose U B δ hB hδ hCut hVol using hOrders
  have hPos : 0 < min ε γ := lt_min hε hγ
  refine ⟨η, min R (min ε γ*d'/2), C, hη, lt_min hR (half_pos (mul_pos hPos hd')), hC, V, hV, ?_⟩
  intro i G
  obtain ⟨hWidth, hG⟩ := hSample i
  refine ⟨hWidth, ?_⟩
  intro g hg Q c w u B₀ z
  obtain ⟨hfinite,hI,hBound,hQuartic⟩ := hG g (hg.trans (min_le_left _ _))
  refine ⟨hfinite,hI,hBound,hQuartic,?_⟩
  have hDet : d' ≤ Q.discriminant := (HDet W s b P (hs.trans (min_le_right _ _)) i).1
  have hQ : 0 < Q.discriminant := hd'.trans_le hDet
  have hu : ‖u‖ < min ε γ := by
    rw [show ‖u‖ = ‖g‖ / Q.discriminant by rw [norm_div, Complex.norm_of_nonneg hQ.le],
      div_lt_iff₀ hQ]
    calc
      ‖g‖ ≤ min ε γ*d'/2 := hg.trans (min_le_right _ _)
      _ < min ε γ*d' := half_lt_self (mul_pos hPos hd')
      _ ≤ min ε γ*Q.discriminant := mul_le_mul_of_nonneg_left hDet hPos.le
  let ν f α := (packet7C3SeedPhysicalFactor G f : ℂ) •
    referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • B₀ f α (r+1)) (hfinite f α)
  have hMass β : (∑' r : ℕ, (u^(r+1) • V 2 (by decide) β w (r+1)).variation univ) ≠ ⊤ := by
    simpa only [B₀, dite_eq_left (by decide : 2 ≤ (2 : ℕ))] using hfinite 2 β
  have hν β : ν 2 β = (packet7C3SeedPhysicalFactor G 2 : ℂ) •
      referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • V 2 (by decide) β w (r+1)) (hMass β) := by
    simp only [ν, B₀, dite_eq_left (by decide : 2 ≤ (2 : ℕ))]
  have hPin β := (HCommon 2 (by decide) β (U β) (V 2 (by decide) β) (B β) (δ β)
    (hB β) (hδ β) (hCut β) (hVol β) w).2.1
  have hνFin β : IsFiniteMeasure (ν 2 β).variation := by
    rw [hν β, VectorMeasure.variation_smul]
    let finiteEvaluated := referencePlanar_endpointSeries_finite _ (hMass β)
    infer_instance
  have hνPin β : ∀ᵐ x ∂(ν 2 β).variation, x (.inl 0) = 0 := by
    rw [hν β, VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure
      (referenceTorus_sumCoefficients_ae (fun r => V 2 (by decide) β w (r+1)) (fun r => u^(r+1))
        (hMass β) (fun x => x (.inl 0) = 0) (hPin β)) _
  refine HKinetic G hWidth (fun β L r => U β w L r) (fun β r => V 2 (by decide) β w r) ?_ ?_
    γ A hγ hA ?_ g hu ν hMass hν
    (fun α => (kineticEndpointMarks_support G ν hνFin hνPin α).1)
    (fun α => (kineticEndpointMarks_support G ν hνFin hνPin α).2)
  · intro β L top r hL
    let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
    exact packet7C3Seed_orderCutoff_tendsto_of_geometric (U β w L) _
      (hδ β) (hB β) (hCut β w L top) r
  · intro β r
    exact ENNReal.tendsto_nhds_zero.mpr fun e he =>
      (hVol β r e he).mono fun L hL => hL w
  · intro β r
    exact (HMoment β (U β) (V 2 (by decide) β) (B β) (δ β) (hB β) (hδ β)
      (hCut β) (hVol β) w (r+1) (by omega)).2

end TiltedIsing.Impl.Reference
