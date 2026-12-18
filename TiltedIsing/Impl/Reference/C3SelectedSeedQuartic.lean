-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSelectedSampledSeed
public import TiltedIsing.Impl.Reference.C3SeedQuarticSelectedVolume
import Mathlib.Tactic

/-! # Initial quartic matching on the selected C.3 sampled seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On the selected member, the initial sampled seed has its ordinary
norm bound and the local quartic of the actual native UV restart.
The coupling disc is fixed before the member's weights and dressed
parameters, with the member's starting scale fixed (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3Selected_sampledOrdinarySeed_withQuartic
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
                packet7C3ComplexQuartic G 0 g := by
  have hSeed := packet7C3Selected_sampledOrdinarySeed support ρ hsupport hρ
  obtain ⟨S,d,D,hS,hd,hD,H⟩ := hSeed
  obtain ⟨S',d',_,hS',hd',_,HDet⟩ :=
    packet7C3Selected_restartGeometry support hsupport
  refine ⟨min S S', d, D, lt_min hS hS', hd, hD, ?_⟩
  intro W s b P hs K hpos
  obtain ⟨η,R,C,hη,hR,hC,V,hV,hSample⟩ := H W s b P (hs.trans (min_le_left _ _))
  obtain ⟨γ,hγ,HQuartic⟩ := packet7C3Pretrim_quartic_eq_native_of_seedVolume_on_compact K isCompact_Icc hpos
  have hOrders : ∀ β : Fin 4 → Bool × Bool,
      ∃ (U : K → {L : ℝ // 1 ≤ L} → ℕ → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (A δ : ℝ≥0∞), A ≠ ⊤ ∧ 0 < δ ∧
        (∀ (w : K) (L : {L : ℝ // 1 ≤ L}) top M,
          let hL := zero_lt_one.trans_le L.property
          letI _positiveL : Fact (0 < L.val) := ⟨hL⟩
          (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0))) ≤
              A * (3/4 : ℝ≥0∞)^M) ∧
        (∀ r ε, 0 < ε → ∀ᶠ L in (atTop : Filter {L : ℝ // 1 ≤ L}), ∀ w : K,
          VectorMeasure.etvDist (U w L r) (V 4 (by decide) β w r) ≤ ε) :=
    fun β => hV 4 (by decide) β
  choose U A δ hA hδ hCut hVolume using hOrders
  refine ⟨η, min R (γ*d'/2), C, hη, lt_min hR (half_pos (mul_pos hγ hd')), hC, V, hV, ?_⟩
  intro i G
  obtain ⟨hWidth, hG⟩ := hSample i
  refine ⟨hWidth, ?_⟩
  intro g hg Q c w u B z
  obtain ⟨hfinite,hI,hBound⟩ := hG g (hg.trans (min_le_left _ _))
  refine ⟨hfinite, hI, hBound, ?_⟩
  have hDet : d' ≤ Q.discriminant := (HDet W s b P (hs.trans (min_le_right _ _)) i).1
  have hQ : 0 < Q.discriminant := hd'.trans_le hDet
  have hu : ‖u‖ < γ := by
    rw [show ‖u‖ = ‖g‖ / Q.discriminant by rw [norm_div, Complex.norm_of_nonneg hQ.le],
      div_lt_iff₀ hQ]
    calc
      ‖g‖ ≤ γ*d'/2 := hg.trans (min_le_right _ _)
      _ < γ*d' := half_lt_self (mul_pos hγ hd')
      _ ≤ γ*Q.discriminant := mul_le_mul_of_nonneg_left hDet hγ.le
  let ν f α := (packet7C3SeedPhysicalFactor G f : ℂ) •
    referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • B f α (r+1)) (hfinite f α)
  have hMass β : (∑' r : ℕ, (u^(r+1) • V 4 (by decide) β w (r+1)).variation univ) ≠ ⊤ := by
    simpa only [B, dite_eq_left (by decide : 2 ≤ (4 : ℕ))] using hfinite 4 β
  exact HQuartic G hWidth U (V 4 (by decide)) A δ hA hδ hCut hVolume g hu ν hMass
    (fun β => by
      simp only [ν, B, dite_eq_left (by decide : 2 ≤ (4 : ℕ))]
      rfl)

end TiltedIsing.Impl.Reference
