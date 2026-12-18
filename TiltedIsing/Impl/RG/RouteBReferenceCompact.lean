-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRun
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneEndpoint
import TiltedIsing.Impl.RG.RouteBReferenceMeasure

/-! # Selection of the C.3 reference coefficient family on compact widths -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference

/-- One continuum UV coefficient family serves both endpoints of the
sampled run on the common coupling interval. The same coefficients
retain the UV-first cutoff estimate and the subsequent volume limit. -/
theorem packet8RouteBReferenceRun_on_compact_widths
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (a d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    ∃ R > 0, ∃ V : K → RouteBReferenceOrders,
      (∀ f m hf χ α,
        let j : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
        ∃ (U : K → {L : ℝ // 1 ≤ L} → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
          (C δ : ℝ≥0∞), C ≠ ⊤ ∧ 0 < δ ∧
          (∀ (w : K) (L : {L : ℝ // 1 ≤ L}) top M,
            let hL := zero_lt_one.trans_le L.property
            letI : Fact (0 < L.val) := ⟨hL⟩
            (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
              (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α j)) ≤
                C * (3/4 : ℝ≥0∞)^M) ∧
          (∀ r η, 0 < η → ∀ᶠ L in (atTop : Filter {L : ℝ // 1 ≤ L}), ∀ w : K,
            VectorMeasure.etvDist (U w L r) (V w f m hf χ α r) ≤ η) ∧
          ∀ w r, ∀ᵐ x ∂(V w f m hf χ α r).variation, x j = 0) ∧
      ∀ (A : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ),
        let G := physicalNativeShellChart A
        ∀ hw : packet7InitialRadius G / 2 ∈ K,
          d ≤ (packet7C3Parameters G).discriminant → ‖g‖ ≤ R →
          ∃ hfin, ∃ X : Item5PrescribedExpansion (physicalKernelChart A false),
            X = packet8RouteBReferenceRun A g c (V ⟨_, hw⟩) hfin := by
  obtain ⟨κ, hκ, b, hb, γ, hγ, C, _, V, hV, hMass⟩ :=
    nativeUVC3_planeEndpoint_on_compact K hK hpos a ha ⟨1, by norm_num⟩
  refine ⟨γ * d, mul_pos hγ hd, fun w f m hf χ α r => V f m hf χ α w r, hV, ?_⟩
  intro A g c G hw hDet hg
  let w : K := ⟨packet7InitialRadius G / 2, hw⟩
  have hposDet : 0 < (packet7C3Parameters G).discriminant := hd.trans_le hDet
  have hscaled : ‖(g : ℂ) / (packet7C3Parameters G).discriminant‖ ≤ γ := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hposDet.le]
    exact (div_le_iff₀ hposDet).mpr (hg.trans (mul_le_mul_of_nonneg_left hDet hγ.le))
  have hfin := routeBReferenceOrders_finite_of_jointMass
    (fun f m hf χ α r => V f m hf χ α w r) ha hb hκ.le (hMass w).1 _ hscaled
  exact ⟨hfin, packet8RouteBReferenceRun A g c _ hfin, rfl⟩

end TiltedIsing.Impl.RG.Packet3
