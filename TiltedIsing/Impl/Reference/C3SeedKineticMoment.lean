-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import Mathlib.Tactic

/-! # Second displacement moments of the sampled quadratic seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

/-- The native displacement bound applies to the actual quadratic
measures used in the sampled seed. Both constructions remove the same
upper cutoff at each period and then use the same volume limit. -/
theorem packet7C3Seed_quadraticDisplacementMoment_of_geometricCutoff
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    let Side := {L : ℝ // 1 ≤ L}
    let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧
      ∀ (β : Fin 2 → Bool × Bool)
        (U : K → Side → ℕ → VectorMeasure X ℂ)
        (V : K → ℕ → VectorMeasure X ℂ) (A δ : ℝ≥0∞), A ≠ ⊤ → 0 < δ →
      (∀ (w : K) (L : Side) top M,
        let hL := zero_lt_one.trans_le L.property
        letI _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
        (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
          (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β
            (.inl 0))) ≤ A * (3/4 : ℝ≥0∞)^M) →
      (∀ r ε, 0 < ε → ∀ᶠ L in (atTop : Filter Side), ∀ w : K,
        VectorMeasure.etvDist (U w L r) (V w r) ≤ ε) →
      ∀ (w : K) r, 0 < r →
        IsFiniteMeasure (V w r).variation ∧
        (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂((V w r).map (fun (x : X) => x (.inl 1) - x (.inl 0))).variation)
          ≤ ENNReal.ofReal (C/γ^r) := by
  intro Side X
  obtain ⟨γ,hγ,C,hC,H⟩ := nativeUVC3Top_ordinaryDisplacementLimit_on_compact_allTop K hK hpos
  refine ⟨γ,C,hγ,hC,?_⟩
  intro β U V A δ hA hδ hCut hVol w r hr
  obtain ⟨T,P,hT,hP,hMass⟩ := H β
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let F (L : Side) (M r : ℕ) :=
    let hL := zero_lt_one.trans_le L.property
    let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
    nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)
  let sideNonempty : Nonempty (Ici (1 : ℝ)) := ⟨⟨1, le_rfl⟩⟩
  have hUV (L : Side) : Tendsto (fun M => VectorMeasure.etvDist (U w L r) (F L M r))
      atTop (𝓝 0) := by
    let positivePeriod : Fact (0 < L.val) := ⟨zero_lt_one.trans_le L.property⟩
    exact packet7C3Seed_orderCutoff_tendsto_of_geometric (U w L) (F L) hδ hA (hCut w L top) r
  have hV : Tendsto (fun L : Side => VectorMeasure.etvDist (U w L r) (V w r)) atTop (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun ε hε => (hVol r ε hε).mono fun _ hL => hL w
  have hP' : Tendsto (fun L : Side => VectorMeasure.etvDist (T w L r) (P w r)) atTop (𝓝 0) :=
    (hP w r).congr' (Eventually.of_forall fun _ => VectorMeasure.etvDist_comm _ _)
  have hEq : V w r = P w r :=
    packet7C3Seed_plane_eq_of_iteratedCutoffLimits (atTop : Filter (Ici (1 : ℝ)))
      (fun L M => F L M r) (fun L => U w L r) (fun L => T w L r) (V w r) (P w r)
      hUV (fun L => hT w L top r) hV hP'
  rw [hEq]
  exact (hMass w r hr).2

end TiltedIsing.Impl.Reference
