-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.LocalFieldBorel
public import TiltedIsing.Frozen.V2.Defs.LocalFieldCoord
public import Mathlib.MeasureTheory.Measure.Tight
import all TiltedIsing.Impl.V2.LocalFieldCoordinates
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Convergence of tight local field laws from their finite-dimensional marginals -/

open Filter MeasureTheory Set Topology

namespace TiltedIsing.V2

public section

/-- Tight local field laws with converging finite-dimensional marginals converge to a law
with those marginals. -/
theorem exists_tendstoInDistribution_of_tight_of_fidi {s : ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ+ → Ω → LocalField s χ)
    (hX : ∀ k, Measurable (X k))
    (hT : IsTightMeasureSet {((P : ProbabilityMeasure (LocalField s χ)) : Measure (LocalField s χ)) |
      P ∈ Set.range (fun k ↦ (⟨μ.map (X k), inferInstance⟩ :
        ProbabilityMeasure (LocalField s χ)))})
    (G : ∀ m : ℕ, (Fin m → ℕ × ((ℤ × ℤ) × Bool)) → Measure (EuclideanSpace ℝ (Fin m)))
    (hfidi : ∀ (m : ℕ) (ji : Fin m → ℕ × ((ℤ × ℤ) × Bool)),
      ∃ hG : IsProbabilityMeasure (G m ji),
        letI := hG
        TendstoInDistribution (fun k ω ↦ (WithLp.toLp 2 (fun a ↦ (X k ω).coord (ji a).1 (ji a).2) :
          EuclideanSpace ℝ (Fin m))) atTop id (fun _ ↦ μ) (G m ji)) :
    ∃ γ : ProbabilityMeasure (LocalField s χ),
      TendstoInDistribution X atTop id (fun _ ↦ μ) (γ : Measure (LocalField s χ)) ∧
      ∀ (m : ℕ) (ji : Fin m → ℕ × ((ℤ × ℤ) × Bool)),
        (γ : Measure (LocalField s χ)).map
          (fun z ↦ (WithLp.toLp 2 (fun a ↦ z.coord (ji a).1 (ji a).2) : EuclideanSpace ℝ (Fin m))) =
          G m ji := by
  let laws (k : ℕ+) : ProbabilityMeasure (LocalField s χ) := ⟨μ.map (X k), inferInstance⟩
  have hcompact : IsCompact (closure (range laws)) :=
    isCompact_closure_of_isTightMeasureSet hT
  have hmem : ∀ᶠ k in atTop, laws k ∈ closure (range laws) :=
    Eventually.of_forall fun k => subset_closure (mem_range_self k)
  have hmarginals (P : ProbabilityMeasure (LocalField s χ))
      (hP : MapClusterPt P atTop laws)
      (m : ℕ) (ji : Fin m → ℕ × ((ℤ × ℤ) × Bool)) :
      (P : Measure (LocalField s χ)).map
        (fun z => (WithLp.toLp 2 (fun a => z.coord (ji a).1 (ji a).2) :
          EuclideanSpace ℝ (Fin m))) = G m ji := by
    obtain ⟨hG, hfinite⟩ := hfidi m ji
    let f (z : LocalField s χ) : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun a => z.coord (ji a).1 (ji a).2)
    have hf : Continuous f :=
      (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (continuous_pi fun a => continuous_coord (ji a))
    let target : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) := ⟨G m ji, hG⟩
    have hlim :
        (⟨(G m ji).map id, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) =
          target := Subtype.ext Measure.map_id
    have hconv : Tendsto (fun k => (laws k).map f) atTop (𝓝 target) := by
      have hmap (k : ℕ+) :
          (laws k).map f = ⟨μ.map (f ∘ X k), inferInstance⟩ :=
        Subtype.ext (Measure.map_map hf.measurable (hX k))
      rw [← hlim]
      simp only [hmap]
      exact hfinite.tendsto
    have hprojected := hP.continuousAt_comp (ProbabilityMeasure.continuous_map hf).continuousAt
    have heq : P.map f = target :=
      eq_of_nhds_neBot (hprojected.clusterPt.mono hconv).neBot
    exact congrArg ProbabilityMeasure.toMeasure heq
  obtain ⟨γ, _, hγ⟩ := hcompact.exists_mapClusterPt (le_principal_iff.mpr (mem_map.2 hmem))
  have hconv : Tendsto laws atTop (𝓝 γ) :=
    hcompact.tendsto_nhds_of_unique_mapClusterPt hmem fun P _ hP =>
      LocalField.probabilityMeasure_ext P γ fun m ji =>
        (hmarginals P hP m ji).trans (hmarginals γ hγ m ji).symm
  refine ⟨γ, ⟨fun k => (hX k).aemeasurable, measurable_id.aemeasurable, ?_⟩, hmarginals γ hγ⟩
  have hid :
      (⟨(γ : Measure (LocalField s χ)).map id, inferInstance⟩ :
        ProbabilityMeasure (LocalField s χ)) = γ := Subtype.ext Measure.map_id
  rw [hid]
  exact hconv

end

end TiltedIsing.V2
