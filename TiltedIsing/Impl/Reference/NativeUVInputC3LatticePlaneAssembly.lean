-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneDegree
import Mathlib.Tactic

/-! # The compact-width plane limits on the physical sampler

The proof of Lemma 5.49 [`lem:gaussian-uv-input`]. Choose the degree reserves and the
spatial exponent before the chart, so the bound uses the same limiting
coefficient family at every selected member.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The compact-width plane endpoint retains its UV-first, then volume
limit and satisfies a joint all-degree lattice bound. The numerical
bound on the velocity matrix can be chosen before the chart. -/
theorem nativeUVC3_latticePlaneEndpoint_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (A a : ℝ) (hA : 1 ≤ A) (ha : 0 < a) :
    ∃ κ > 0, ∃ b > 0, ∃ γ > 0, ∃ C > 0,
      ∃ (V : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
        K → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ),
      (∀ f m hf χ α,
        let j : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
        ∃ (U : K → {L : ℝ // 1 ≤ L} → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
          (C₀ δ : ℝ≥0∞), C₀ ≠ ⊤ ∧ 0 < δ ∧
          (∀ (w : K) (L : {L : ℝ // 1 ≤ L}) top M,
            let hL := zero_lt_one.trans_le L.property
            letI : Fact (0 < L.val) := ⟨hL⟩
            (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
              (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α j))
                ≤ C₀ * (3/4 : ℝ≥0∞)^M) ∧
          (∀ r η, 0 < η → ∀ᶠ L in (atTop : Filter {L : ℝ // 1 ≤ L}), ∀ w : K,
            VectorMeasure.etvDist (U w L r) (V f m hf χ α w r) ≤ η) ∧
          ∀ w r, ∀ᵐ x ∂(V f m hf χ α w r).variation, x j = 0) ∧
      ∀ (G : AdaptedInfraredCutoffData) (hs : packet7InitialRadius G / 2 ∈ K),
        ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ A →
        let w : K := ⟨packet7InitialRadius G / 2,hs⟩
        let S (f m r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
          ∑ χ, ∑ α, packet7C3PlaneCoefficientRowMass G κ f m hf (V f m hf χ α w r)
          else 0
        (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f * b^m) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) * S f m r) ≤ ENNReal.ofReal C := by
  obtain ⟨B,hB,c,hc,H⟩ := packet7C3PlaneCoefficient_jointWeighted_le_of_canonicalBound
  let unit : NativeUVC3TopDilation := ⟨1,by norm_num⟩
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨κ',hκ',b,hb,γ,hγ,C,hC,V,hV,hMass⟩ :=
    nativeUVC3_planeEndpoint_on_compact K hK hpos (a*B) (mul_pos ha hB₀) unit
  let κ := min c (κ' / Real.sqrt A)
  have hκ : 0 < κ := lt_min hc (div_pos hκ' (Real.sqrt_pos.mpr hA₀))
  have hκA : Real.sqrt A * κ ≤ κ' := by
    rw [mul_comm]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hA₀)).mp (min_le_right _ _)
  refine ⟨κ,hκ,b/B,div_pos hb hB₀,γ,hγ,A^2*C,mul_pos (pow_pos hA₀ _) hC,V,hV,?_⟩
  intro G hs hnorm w S
  have hp (f m : ℕ) (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (r : ℕ) :
      ∀ᵐ x ∂(V f m hf χ α w r).variation, x (.inl ⟨0, by omega⟩) = 0 := by
    obtain ⟨_,_,_,_,_,_,_,hpin⟩ := hV f m hf χ α
    exact hpin w r
  have h := H G A κ κ' hA hnorm hκ.le (min_le_left _ _) hκ'.le hκA
    (fun f m hf χ α r => V f m hf χ α w r) hp a b γ C ha hb hγ (hMass w).1
  rwa [← ENNReal.ofReal_mul (sq_nonneg A)] at h

end TiltedIsing.Impl.Reference
