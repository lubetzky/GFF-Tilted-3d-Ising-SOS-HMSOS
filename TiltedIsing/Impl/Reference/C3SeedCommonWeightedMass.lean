-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneSpatialReserve
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import Mathlib.Tactic

/-! # Weighted mass on the supplied ordinary UV seed witnesses -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- A supplied ordinary plane coefficient family with the geometric
cutoff and subsequent volume bounds is the family with the joint
Steiner estimate. The spatial reserve is chosen before the requested
degree weight, and the coupling radius before the individual width
or labels, as in the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. -/
theorem packet7C3Seed_sameFamily_weightedMass_of_geometricLimits
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ κ > 0, ∀ a : ℝ, 0 < a →
      ∃ γ > 0, ∃ C > 0,
        ∀ (V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ f (hf : 2 ≤ f) α,
          let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
          ∃ (U : K → Ici (1 : ℝ) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (A δ : ℝ≥0∞), A ≠ ⊤ ∧ 0 < δ ∧
            (∀ (w : K) (L : Ici (1 : ℝ)) top M,
              let hL := zero_lt_one.trans_le L.property
              letI _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
              (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
                (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 α j)) ≤
                  A * (3/4 : ℝ≥0∞)^M) ∧
            (∀ r ε, 0 < ε → ∀ᶠ L in (atTop : Filter (Ici (1 : ℝ))), ∀ w : K,
              VectorMeasure.etvDist (U w L r) (V f hf α w r) ≤ ε)) →
        ∀ (w : K) (u : ℂ), ‖u‖ ≤ γ →
          let W f α r := if hf : 2 ≤ f then V f hf α w r else 0
          (∑' f, ENNReal.ofReal (a^f) * ∑' r : ℕ, ‖u^(r+1)‖ₑ *
            ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(W f α (r+1)).variation) ≤
              ENNReal.ofReal (C/γ * ‖u‖) := by
  classical
  let t : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨κ,hκ,H⟩ := nativeUVC3_planeEndpoint_withSpatialReserve_on_compact K hK hpos t
  refine ⟨κ,hκ,?_⟩
  intro a ha
  obtain ⟨b,_,γ,hγ,C,hC,P,hP,hMass⟩ := H a ha
  refine ⟨γ,hγ,C,hC,?_⟩
  intro V hV w u hu W
  have hEq (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) (r : ℕ) :
      V f hf α w r = P f 0 hf Fin.elim0 α w r := by
    let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
    let C₀ (L : Ici (1 : ℝ)) (M k : ℕ) :=
      let hL := zero_lt_one.trans_le L.property
      let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
      nativeUVC3TopCoefficient L w hL (hpos w.property) t 0 M k Fin.elim0 α j
    let periodNonempty : Nonempty (Ici (1 : ℝ)) := ⟨⟨1, le_rfl⟩⟩
    obtain ⟨U,A,δ,hA,hδ,hCut,hVolume⟩ := hV f hf α
    obtain ⟨T,B,ε,hB,hε,hTop,hPlane,_⟩ := hP f 0 hf Fin.elim0 α
    apply packet7C3Seed_plane_eq_of_iteratedCutoffLimits
      (atTop : Filter (Ici (1 : ℝ))) (fun L M => C₀ L M r)
      (fun L => U w L r) (fun L => T w L r)
    · exact fun L => packet7C3Seed_orderCutoff_tendsto_of_geometric
        (U w L) (C₀ L) hδ hA (hCut w L t) r
    · exact fun L => packet7C3Seed_orderCutoff_tendsto_of_geometric
        (T w L) (C₀ L) hε hB (hTop w L t) r
    · exact ENNReal.tendsto_nhds_zero.mpr fun e he => (hVolume r e he).mono fun _ h => h w
    · exact ENNReal.tendsto_nhds_zero.mpr fun e he => (hPlane r e he).mono fun _ h => h w
  let S (f m r : ℕ) := if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight κ)
    (fun χ α => P f m hf χ α w r) else 0
  have hRow (f r : ℕ) :
      (∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(W f α r).variation) = S f 0 r := by
    by_cases hf : 2 ≤ f
    · have hχ : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext χ
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim χ Fin.elim0
      simp only [W,S,dite_eq_left hf,hEq f hf,nativeUVFamilyMass,hχ,Finset.sum_singleton]
    · simp [W,S,hf]
  refine (ENNReal.tsum_le_tsum fun f => ?_).trans ((hMass w).2 u hu)
  have hTerm (r : ℕ) :
      ‖u^(r+1)‖ₑ = ENNReal.ofReal (‖u‖^(r+1)) := by rw [← ofReal_norm, norm_pow]
  simp only [hRow,hTerm]
  simpa only [pow_zero,mul_one] using (ENNReal.le_tsum (f := fun m =>
    ENNReal.ofReal (a^f*b^m) * ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * S f m (r+1)) 0)

end TiltedIsing.Impl.Reference
