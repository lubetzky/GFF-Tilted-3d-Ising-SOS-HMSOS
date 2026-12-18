-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneEndpoint
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSpatialReserveFixedExponent
import all TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneEndpoint
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopNativeEndpoint
import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTracePinned
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import Mathlib.Tactic

/-! # A spatial reserve for the pinned C.3 plane endpoint -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- A common plane spatial exponent controls the pinned C.3 coefficients
for each positive fermion-degree weight. The witnesses retain the fixed-period
UV limit and the subsequent volume limit from the same signed coefficients. -/
theorem nativeUVC3_planeEndpoint_withSpatialReserve_on_compact_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (t : NativeUVC3TopDilation) (c : ℝ) (hc : 0 < c)
    (hshell : 2*c ≤ (nativeUVC3TorusShellEdgeMass_le 1 (by norm_num)).choose)
    (htf : 2*c ≤ (nativeUVC3TopShellEdgeMass_le false).choose)
    (htt : 2*c ≤ (nativeUVC3TopShellEdgeMass_le true).choose)
    (hbf : 2*c ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (hbt : 2*c ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose) :
    ∀ a : ℝ, 0 < a → ∃ b > 0, ∃ γ > 0, ∃ C > 0,
      ∃ (V : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
        K → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ),
        (∀ f m hf χ α,
          let j : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
          ∃ (U : K → {L : ℝ // 1 ≤ L} → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
            (A δ : ℝ≥0∞), A ≠ ⊤ ∧ 0 < δ ∧
            (∀ (w : K) (L : {L : ℝ // 1 ≤ L}) top M,
              let hL := zero_lt_one.trans_le L.property
              letI : Fact (0 < L.val) := ⟨hL⟩
              (∑' r, δ ^ r * VectorMeasure.etvDist (U w L r)
                (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α j))
                  ≤ A * (3/4 : ℝ≥0∞)^M) ∧
            (∀ r η, 0 < η → ∀ᶠ L in (atTop : Filter {L : ℝ // 1 ≤ L}), ∀ w : K,
              VectorMeasure.etvDist (U w L r) (V f m hf χ α w r) ≤ η) ∧
            ∀ w r, ∀ᵐ x ∂(V f m hf χ α w r).variation, x j = 0) ∧
        ∀ w : K,
          let A (f m r : ℕ) : ℝ≥0∞ :=
            if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight c)
              (fun χ α => V f m hf χ α w r)
            else 0
          (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
            ∑' r : ℕ, ENNReal.ofReal (γ^r) * A f m r) ≤ ENNReal.ofReal C ∧
          ∀ u : ℂ, ‖u‖ ≤ γ →
            (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
              ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A f m (r+1)) ≤
                ENNReal.ofReal (C/γ * ‖u‖) := by
  classical
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  have HE := nativeUVC3Top_nativeEndpoint_withSpatialReserve_on_compact_of_exponent K hK hpos (2*c) (by positivity) hshell htf htt hbf hbt
  obtain ⟨κ,hκ,δ,hδ,H⟩ := nativeUVC3Top_planeDiagonal_on_compact K hK hpos ε hε hsmall t
  have hH (f m : ℕ) (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) :=
    H f m hf χ α (.inl ⟨0, by omega⟩)
  dsimp only at hH
  choose U V A hA hU hV hDiag using hH
  let L (k : ℕ) : ℝ := referencePlanar_side k
  have hL (k : ℕ) : 0 < L k := referencePlanar_side_pos k
  let T (w : K) (k f m r : ℕ) : ℝ≥0∞ :=
    letI : Fact (0 < L k) := ⟨hL k⟩
    nativeUVC3TopEndpointMass (L k) w (hL k) (hpos w.property) t k (2*c) f m r
  intro a ha
  obtain ⟨b,hb,γ,hγ,C,hC,HE⟩ := HE a ha
  refine ⟨b,hb,γ,hγ,C,hC,V,?_,?_⟩
  · intro f m hf χ α j
    refine ⟨U f m hf χ α,A f m hf χ α,ENNReal.ofReal δ,hA f m hf χ α,
      ENNReal.ofReal_pos.mpr hδ,?_,hV f m hf χ α,?_⟩
    · intro w side top M hp
      letI : Fact (0 < side.val) := ⟨hp⟩
      refine (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl ?_).trans
        (hU f m hf χ α w side top M)
      rw [VectorMeasure.etvDist, ← lintegral_one]
      exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
    · intro w r
      let W (k : ℕ) :=
        letI : Fact (0 < L k) := ⟨hL k⟩
        nativeUVC3TopCoefficient (L k) w (hL k) (hpos w.property) t 0 k r χ α j
      refine nativeUVC3_pin_of_etvDist_tendsto j W _ ?_ (hDiag f m hf χ α w r)
      intro k
      letI : Fact (0 < L k) := ⟨hL k⟩
      by_cases h : 0 < r + m
      · letI : Nonempty (Fin (r+m)) := ⟨⟨0,h⟩⟩
        obtain ⟨_,_,_,_,_,_,hv⟩ := nativeUVTorusPotential_uniformBounds w.val 0
          (hpos w.property) le_rfl
        exact nativeUVC3TopCoefficient_pin_ae (L k) w (hL k) (hpos w.property)
          (hv (L k) (hL k) (by exact le_add_of_nonneg_left (Nat.cast_nonneg _))).continuous
          t 0 k χ α j
      · have hdeg : 4*r + 2*m < f := by omega
        have hW : W k = 0 :=
          nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt hdeg (L k) w (hL k)
            (hpos w.property) t 0 k χ α j
        change ∀ᵐ x ∂(W k).variation, x j = 0
        simp only [hW, VectorMeasure.variation_zero, ae_zero, Filter.eventually_bot]
  · intro w B
    have hdiagMass (f m r : ℕ) : B f m r ≤ liminf (fun k => T w k f m r) atTop := by
      by_cases hf : 2 ≤ f
      · let j : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
        letI : Nonempty (Fin f ⊕ Fin m) := ⟨j⟩
        let W (k : ℕ) χ α :=
          letI : Fact (0 < L k) := ⟨hL k⟩
          nativeUVC3TopCoefficient (L k) w (hL k) (hpos w.property) t 0 k r χ α j
        let D (k : ℕ) χ α :=
          letI : Fact (0 < L k) := ⟨hL k⟩
          ∫⁻ x, nativeUVWeight (2*c) (referenceUV_toSquareTorus (L k) ∘ x) ∂(W k χ α).variation
        have hD (k : ℕ) : T w k f m r = ∑ χ, ∑ α, D k χ α := by
          simp only [T, nativeUVC3TopEndpointMass, dite_eq_left hf, nativeUVFamilyMass, D, W, j]
        simp only [B, dite_eq_left hf, nativeUVFamilyMass]
        rw [show (fun k => T w k f m r) = fun k => ∑ χ, ∑ α, D k χ α from funext hD]
        calc
          _ ≤ ∑ χ, ∑ α, liminf (fun k => D k χ α) atTop := by
            refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => ?_
            simpa only [D, W, L, show 2 * c = 2*c by rfl] using
              nativeUVC3_planeSteinerMass_le_liminf c hc.le
                (fun k => W k χ α) (V f m hf χ α w r) (hDiag f m hf χ α w r)
          _ ≤ ∑ χ, liminf (fun k => ∑ α, D k χ α) atTop :=
            Finset.sum_le_sum fun χ _ => referencePlanar_fintypeSum_liminf_le _
          _ ≤ _ := referencePlanar_fintypeSum_liminf_le _
      · simp only [B, dite_eq_right hf, zero_le]
    have hT (k : ℕ) :
        (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) * T w k f m r) ≤ ENNReal.ofReal C := by
      letI : Fact (0 < L k) := ⟨hL k⟩
      exact (HE w w.property (L k) (hL k) (by exact le_add_of_nonneg_left (Nat.cast_nonneg _)) t k).1
    have hB := endpointMass_le_of_liminf hdiagMass hT
    exact ⟨hB, positive_orders_le hγ hB⟩

end TiltedIsing.Impl.Reference
