-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.Theorem1HmsosReduction
import TiltedIsing.Impl.Transfer.HmsosTheoremConditional
import all TiltedIsing.Impl.V2.LocalFieldCoordinates
import TiltedIsing.Impl.V2.LocalFieldRealization
import TiltedIsing.Impl.V2.PinnedModeFidi

/-! # Self-rooting of the local HMSOS field -/

public section

open Filter MeasureTheory
open TiltedIsing.Impl.Transfer

namespace TiltedIsing.V2

local notation "Height" => (ℤ × ℤ → ℤ)

/-- Subtracting the physical height at the origin preserves the pinned local field limit. -/
theorem localGffLimitSelfRoot : LocalGffLimitSelfRootStatement := by
  intro Q hint σ L hlim ψ hψ hψc hψ1 hψnonneg χ hχ s hs
  obtain ⟨X, γ, hX, hconv, hγ⟩ := hlim ψ hψ hψc hψ1 hψnonneg χ hχ s hs
  obtain ⟨Y, hY, hYm⟩ :=
    exists_localFieldRealization (Q.map hmsosPhysicalRootedHeight) hs hψ hψc hχ
  refine ⟨Y, γ, hY, ⟨fun k => (hYm k).aemeasurable, hconv.aemeasurable_limit, ?_⟩, hγ⟩
  apply hconv.tendsto.congr'
  filter_upwards with k
  apply LocalField.probabilityMeasure_ext
  intro m ji
  let f (z : LocalField s χ) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun a => z.coord (ji a).1 (ji a).2)
  have hf : Measurable f :=
    ((PiLp.continuous_toLp 2 (fun _ => ℝ)).comp
      (continuous_pi fun a => continuous_coord (ji a))).measurable
  change ((Q.map Prod.snd : Measure _).map (X k)).map f =
    ((Q.map hmsosPhysicalRootedHeight : Measure _).map (Y k)).map f
  have hXm := hconv.forall_aemeasurable k
  rw [AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hXm, Measure.map_map hf (hYm k)]
  simp only [ProbabilityMeasure.toMeasure_map]
  have hXm' : AEMeasurable (X k) ((Q : Measure (Height × Height)).map Prod.snd) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using hXm
  rw [AEMeasurable.map_map_of_aemeasurable (hf.comp_aemeasurable hXm') measurable_snd.aemeasurable,
    Measure.map_map (hf.comp (hYm k)) hmsosPhysicalRootedHeight_continuous.measurable]
  apply congrArg ((Q : Measure (Height × Height)).map)
  funext p
  apply WithLp.ofLp_injective 2
  funext a
  change (X k p.2).coord (ji a).1 (ji a).2 =
    (Y k (hmsosPhysicalRootedHeight p)).coord (ji a).1 (ji a).2
  rw [hX, hY]
  obtain ⟨ht, hc, hz⟩ := pinnedMode_test hψ hψc hψ1 hχ s (ji a).1 (ji a).2
  exact (hmsosTestPairing_selfRoot Q hint k _ ht.continuous hc hz p).symm

end TiltedIsing.V2

end
