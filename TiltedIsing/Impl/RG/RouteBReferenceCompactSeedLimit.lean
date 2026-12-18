-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSharedSeed
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness

/-! # The physical-period UV limit of a supplied compact-width coefficient -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract
open TiltedIsing.Impl.Reference

local notation "Side" => {L : ℝ // 1 ≤ L}

/-- The compact-width cutoff and volume estimates give the UV-first
coefficient limit at the physical period of the selected chart. The same
supplied plane coefficient works for each top dilation in the estimate. -/
theorem routeB_nativeUVOrder_viaUV_of_compactLimits
    (D : AdaptedInfraredCutoffData) {f m : ℕ} (χ : Fin m → Bool)
    (α : Fin f → Bool × Bool) (o : Slots f m)
    (U : Side → ℕ → VM f m) (V : ℕ → VM f m)
    (C δ : ℝ≥0∞) (hC : C ≠ ⊤) (hδ : 0 < δ) :
    let s := packet7InitialRadius D / 2
    (∀ (L : Side) top M,
      let hL := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      (∑' r, δ^r * VectorMeasure.etvDist (U L r)
        (nativeUVC3TopCoefficient L s hL (packet7C3PositionScale_pos D)
          top 0 M r χ α o)) ≤ C * (3/4 : ℝ≥0∞)^M) →
    (∀ r η, 0 < η → ∀ᶠ L : Side in atTop, VectorMeasure.etvDist (U L r) (V r) ≤ η) →
    ∀ top r E, ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < s * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (s*L) s hT (packet7C3PositionScale_pos D)
        top 0 M r χ α o E) (V r E) := by
  intro s hCut hVol top r E
  have hs : 0 < s := packet7C3PositionScale_pos D
  let T (L : ℝ) : Side := ⟨max 1 (s * L), le_max_left _ _⟩
  have hT : Tendsto T atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [eventually_ge_atTop (B.val / s)] with L hL
    exact Subtype.coe_le_coe.mp (((div_le_iff₀ hs).mp hL).trans_eq (mul_comm L s) |>.trans
      (le_max_right _ _))
  let F (L : ℝ) : ℕ → ℂ :=
    if hL : 0 < L then fun M =>
      let hSL := mul_pos hs hL
      letI : Fact (0 < s * L) := ⟨hSL⟩
      nativeUVC3TopCoefficient (s*L) s hSL hs top 0 M r χ α o E
    else fun _ => 0
  have hApply {I : Type} {l : Filter I} {W : I → VM f m} {A : VM f m}
      (h : Tendsto (fun i => VectorMeasure.etvDist (W i) A) l (𝓝 0)) :
      Tendsto (fun i => W i E) l (𝓝 (A E)) := by
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) (fun i => ?_)
    exact (VectorMeasure.enorm_measure_le_variation (W i - A) E).trans
      (measure_mono (Set.subset_univ E))
  have hFixed (L : ℝ) (hL : 1 ≤ s * L) : Tendsto (F L) atTop (𝓝 (U (T L) r E)) := by
    have hp : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hL) hs.le
    let B : Side := ⟨s*L,hL⟩
    have he : T L = B := Subtype.ext (max_eq_right hL)
    rw [he]
    let hB : 0 < B.val := zero_lt_one.trans_le (show 1 ≤ B.val from B.property)
    letI : Fact (0 < B.val) := ⟨hB⟩
    let W M j := nativeUVC3TopCoefficient B s hB hs top 0 M j χ α o
    have h := packet7C3Seed_orderCutoff_tendsto_of_geometric (U B) W hδ hC (hCut B top) r
    have h' : Tendsto (fun M => VectorMeasure.etvDist (W M r) (U B r)) atTop (𝓝 0) :=
      h.congr (fun M => VectorMeasure.etvDist_comm _ _)
    exact (hApply h').congr (fun M => by simp only [F, W, dite_eq_left hp]; rfl)
  have hSize (L : ℝ) : packet9TorusSize D L 0 = s * L := by
    unfold packet9TorusSize s packet7InitialRadius
    rw [packet9_infraredScale_zero]
    ring
  change (∀ L, 8 ≤ packet9TorusSize D L 0 → Tendsto (F L) atTop (𝓝 (limUnder atTop (F L)))) ∧
    Tendsto (fun L => limUnder atTop (F L)) atTop (𝓝 (V r E))
  refine ⟨fun L hL => ?_, ?_⟩
  · have h := hFixed L ((by norm_num : (1 : ℝ) ≤ 8).trans ((hSize L) ▸ hL))
    simpa only [h.limUnder_eq] using h
  · have hVariation : Tendsto (fun L : Side => VectorMeasure.etvDist (U L r) (V r)) atTop (𝓝 0) :=
      ENNReal.tendsto_nhds_zero.mpr (hVol r)
    have hLarge : ∀ᶠ L : ℝ in atTop, 1 ≤ s * L :=
      (eventually_ge_atTop (1/s)).mono fun L hL => ((div_le_iff₀ hs).mp hL).trans_eq (mul_comm L s)
    have hValue : Tendsto (fun L => U (T L) r E) atTop (𝓝 (V r E)) :=
      (hApply hVariation).comp hT
    exact hValue.congr' (hLarge.mono fun L hL => (hFixed L hL).limUnder_eq.symm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
