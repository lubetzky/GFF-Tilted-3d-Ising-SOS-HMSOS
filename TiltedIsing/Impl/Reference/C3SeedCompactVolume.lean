-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedRestartMeasures
import Mathlib.Tactic

/-! # Evaluated volume limits for the compact ordinary C.3 restart -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem ordinaryOrderMass_le
    (L κ γ C : ℝ) [Fact (0 < L)] (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    (U : (j : ℕ) → 2 ≤ j → (Fin j → Bool × Bool) → ℕ →
      VectorMeasure ((Fin j ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hMass : (∑' j : ℕ, ∑' k : ℕ, ENNReal.ofReal (γ^k) * (if hj : 2 ≤ j then
      letI _slots : Nonempty (Fin j ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
      nativeUVFamilyMass (referenceUV_torusSteinerWeight L κ)
        (fun (_ : Fin 0 → Bool) α => U j hj α k)
      else 0)) ≤ ENNReal.ofReal C)
    (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :
    (ENNReal.ofReal γ)^r * (U f hf β r).variation univ ≤ ENNReal.ofReal C := by
  classical
  let occupiedSlots : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
  let weight := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin 0) L κ
  let mass (j k : ℕ) := if hj : 2 ≤ j then
    letI _slots : Nonempty (Fin j ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
    nativeUVFamilyMass (referenceUV_torusSteinerWeight L κ)
      (fun (_ : Fin 0 → Bool) α => U j hj α k)
    else 0
  have hOne : (U f hf β r).variation univ ≤ mass f r := by
    rw [← lintegral_one]
    refine (lintegral_mono (referenceUV_torusSteinerWeight_one_le L κ hκ)).trans ?_
    simp only [mass, dite_eq_left hf, nativeUVFamilyMass]
    exact (Finset.single_le_sum
      (f := fun α => ∫⁻ x, weight x ∂(U f hf α r).variation)
      (fun _ _ => zero_le) (Finset.mem_univ β)).trans
      (Finset.single_le_sum
        (f := fun _ : Fin 0 → Bool => ∑ α, ∫⁻ x, weight x ∂(U f hf α r).variation)
        (fun _ _ => zero_le) (Finset.mem_univ Fin.elim0))
  rw [← ENNReal.ofReal_pow hγ]
  have hOrder : ENNReal.ofReal (γ^r) * mass f r ≤
      ∑' k : ℕ, ENNReal.ofReal (γ^k) * mass f k := ENNReal.le_tsum (f := fun k => ENNReal.ofReal (γ^k) * mass f k) r
  have hDegree : (∑' k : ℕ, ENNReal.ofReal (γ^k) * mass f k) ≤
      ∑' j : ℕ, ∑' k : ℕ, ENNReal.ofReal (γ^k) * mass j k := ENNReal.le_tsum (f := fun j => ∑' k : ℕ, ENNReal.ofReal (γ^k) * mass j k) f
  exact (mul_le_mul' le_rfl hOne).trans (hOrder.trans (hDegree.trans hMass))

/-- One compact-width paired UV and plane family has a geometric bound
for each period coefficient, with the coupling radius, coefficient
bound and upper dilation fixed before the width and degree. -/
theorem packet7C3OrdinaryPinnedUV_orderBounds_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (top : NativeUVC3TopDilation) :
    let Side := {L : ℝ // 1 ≤ L}
    let X (f : ℕ) := (Fin f ⊕ Fin 0) → ℝ × ℝ
    ∃ γ > 0, ∃ C : ℝ,
      ∃ (U : K → Side → (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VectorMeasure (X f) ℂ)
        (V : K → (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VectorMeasure (X f) ℂ),
        (∀ (w : K) (L : Side) f (hf : 2 ≤ f) β r,
          let hL := zero_lt_one.trans_le L.property
          letI _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U w L f hf β r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β
              (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) ∧
        (∀ (w : K) f (hf : 2 ≤ f) β r,
          Tendsto (fun L : Side => VectorMeasure.etvDist (U w L f hf β r) (V w f hf β r))
            atTop (𝓝 0)) ∧
        ∀ (w : K) (L : Side) f (hf : 2 ≤ f) β r,
          (ENNReal.ofReal γ)^r * (U w L f hf β r).variation univ ≤ ENNReal.ofReal C := by
  intro Side X
  obtain ⟨κ, γ, C, hκ, hγ, _, U, V, hCut, hVol, hMass⟩ :=
    packet7C3OrdinaryPinnedUV_measureFamily_on_compact K hK hpos 1 one_pos top
  refine ⟨γ, hγ, C, U, V, hCut, hVol, ?_⟩
  intro w L f hf β r
  let positivePeriod : Fact (0 < L.val) := ⟨zero_lt_one.trans_le L.property⟩
  have hBudget := (hMass w L).1
  simp only [one_pow, ENNReal.ofReal_one, one_mul] at hBudget
  exact ordinaryOrderMass_le L κ γ C hκ.le hγ.le (U w L) hBudget f hf β r

end TiltedIsing.Impl.Reference
