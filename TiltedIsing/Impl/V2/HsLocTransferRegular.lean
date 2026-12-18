-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.HsLoc

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal SchwartzMap

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem memLp_restrict_compact_of_bound {F : Type*} [NormedAddCommGroup F]
    {g : Plane → F} {K : Set Plane} (hK : IsCompact K) {p : ℝ≥0∞}
    (hg : AEStronglyMeasurable g (volume.restrict K)) {C : ℝ}
    (hC : ∀ x ∈ K, ‖g x‖ ≤ C) : MemLp g p (volume.restrict K) := by
  let : IsFiniteMeasure ((volume : Measure Plane).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  apply MemLp.of_bound hg C
  filter_upwards [ae_restrict_mem (μ := volume) hK.measurableSet] with x hx
  exact hC x hx

public section

/-- A measurable field bounded on compact sets defines a regular local Sobolev distribution. -/
theorem exists_hsLoc_of_measurable_boundedOnCompacts (s : ℝ) (hs : 0 < s)
    (f : Plane → ℝ) (hf : Measurable f)
    (hb : ∀ K : Set Plane, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C) :
    ∃ v : HsLoc s, ∀ φ : PlaneTest, Integrable (fun x ↦ f x * φ x) ∧
      v.1 φ = ∫ x, f x * φ x := by
  have hloc : LocallyIntegrable f volume := locallyIntegrable_iff.mpr fun K hK => by
    obtain ⟨C, hC⟩ := hb K hK
    exact memLp_one_iff_integrable.mp
      (memLp_restrict_compact_of_bound hK hf.aestronglyMeasurable hC)
  let u : PlaneDistribution := Distribution.ofFun ⊤ f volume ⊤
  have hu (φ : PlaneTest) : u φ = ∫ x, f x * φ x := by
    simpa only [u, Opens.coe_top, smul_eq_mul, mul_comm] using
      (Distribution.ofFun_apply (φ := φ) (locallyIntegrableOn_univ.mpr hloc))
  refine ⟨⟨u, ?_⟩, fun φ => ⟨?_, hu φ⟩⟩
  · intro η
    let g (x : Plane) : ℂ := (η x * f x : ℝ)
    let K := tsupport η
    have hK : IsCompact K := η.hasCompactSupport
    obtain ⟨C, hC⟩ := hb K hK
    obtain ⟨D, hD⟩ := (hK.image η.continuous).isBounded.exists_norm_le
    have hg₀ (x : Plane) (hx : x ∉ K) : g x = 0 := by
      simp [g, image_eq_zero_of_notMem_tsupport hx]
    have hg : MemLp g 2 volume := by
      have hgm : Measurable g :=
        Complex.continuous_ofReal.measurable.comp (η.continuous.measurable.mul hf)
      have hgK : MemLp g 2 (volume.restrict K) := by
        apply memLp_restrict_compact_of_bound hK hgm.aestronglyMeasurable (C := max D 0 * max C 0)
        intro x hx
        rw [show ‖g x‖ = ‖η x‖ * ‖f x‖ by simp [g]]
        exact mul_le_mul ((hD _ ⟨x, hx, rfl⟩).trans (le_max_left _ _))
          ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      have hi := (memLp_indicator_iff_restrict (p := 2) hK.measurableSet.nullMeasurableSet).mpr hgK
      rwa [indicator_eq_self.mpr (support_subset_iff'.mpr hg₀)] at hi
    let G := hg.toLp g
    have hSob : TemperedDistribution.MemSobolev 0 2 (Lp.toTemperedDistribution G) :=
      TemperedDistribution.memSobolev_zero_iff.mpr ⟨G, rfl⟩
    refine ⟨(hSob.mono (neg_nonpos.mpr hs.le)).toBesselPotentialSpace, ?_⟩
    intro φ ηφ Φ hηφ hΦ
    rw [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
      Lp.toTemperedDistribution_apply, hu, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [show G x = g x from hx, hΦ x, hηφ x]
    push_cast [g, smul_eq_mul]
    ring
  · simpa only [smul_eq_mul, mul_comm] using
      hloc.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport

end

end TiltedIsing.V2
