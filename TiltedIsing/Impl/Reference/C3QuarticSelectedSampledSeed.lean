-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticCompactSampledSeed
public import TiltedIsing.Impl.Reference.C3QuarticRestartOrdinaryMass
public import TiltedIsing.Impl.Reference.C3QuarticRestartHolomorphy
import Mathlib.Tactic

/-! # The sampled ordinary seed at the selected initial normalization -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On the selected chart family, use the actual plane UV
kinetic ratio to normalize the sampled ordinary seed. The radius,
weight and norm bound are common to the member's weights and dressed
parameters. The same ordered coefficients carry the UV and volume
limits in the reference charts (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3Selected_sampledOrdinarySeed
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
            let z := Q.scalarRatio (GMT20Parameters.limitLocalValues c
              (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g))
            ∃ (hfinite : ∀ f α, (∑' r : ℕ, (u^(r+1) • B f α (r+1)).variation univ) ≠ ⊤),
              let ν f α := (packet7C3SeedPhysicalFactor G f : ℂ) •
                referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • B f α (r+1)) (hfinite f α)
              let A := packet7C3SampledOrdinarySeed G ν (1+z)
              A.IsIrrelevant ∧ A.normAt η ρ (s.val/2) ≤ ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨S,T,d,D,hS,hT,hd,hD,H⟩ := packet7C3Selected_restartGeometryAndPosition support hsupport
  refine ⟨S,d,D,hS,hd,hD,?_⟩
  intro W s b P hs K hpos
  obtain ⟨η,R,C,hη,hR,hC,V,hV,hSeed⟩ :=
    packet7C3SampledOrdinarySeed_on_compact K isCompact_Icc hpos (s.val/2) T d ρ
      (half_pos s.property) hT hd hρ
  obtain ⟨r,hr,hGuard⟩ :=
    packet7C3WardUVRestart_kinetic_analyticOnNhd_on_compact K isCompact_Icc hpos d hd
  refine ⟨η,min R (r/2),C,hη,lt_min hR (half_pos hr),hC,V,?_,?_⟩
  · intro f hf α j
    obtain ⟨U,A,δ,hA,hδ,hUV,hVolume,_⟩ := hV f hf α
    exact ⟨U,A,δ,hA,hδ,hUV,hVolume⟩
  · intro i G
    obtain ⟨hNorm,hDet,_,hWidth⟩ := H W s b P hs i
    refine ⟨hWidth,?_⟩
    intro g hg Q c w u B z
    have hscale : G.shell.dStar = movingNativeScale s :=
      congrArg movingNativeScale (show (P.O i.1 i.2).shell.dStar = s from (P.chart i.1 i.2).1)
    have hσ : infraredScale G.shell 0 = s.val/2 := by
      unfold infraredScale
      simpa only [pow_zero, div_one, movingNativeScale] using congrArg Subtype.val hscale
    have hz : ‖z‖ ≤ 1/2 := (hGuard G hWidth hDet).2 g
      (mem_ball_zero_iff.mpr ((hg.trans (min_le_right _ _)).trans_lt (half_lt_self hr)))
    have hζ : ‖(1 : ℂ) + z - 1‖ ≤ 1/2 := by
      rw [add_sub_cancel_left]
      exact hz
    exact hSeed G hσ hNorm hDet hWidth g (1+z) (hg.trans (min_le_left _ _)) hζ

end TiltedIsing.Impl.Reference
