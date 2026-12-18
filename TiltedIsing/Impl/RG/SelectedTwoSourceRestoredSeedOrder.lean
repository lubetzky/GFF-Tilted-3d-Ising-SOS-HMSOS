-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedTwoSourceUVSeedOrder
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # The calibrated UV orders in the selected plane recursion -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem tendsto_apply_of_variation {I X : Type*} [MeasurableSpace X]
    {l : Filter I} {W : I → VectorMeasure X ℂ} {V : VectorMeasure X ℂ}
    (h : Tendsto (fun i => VectorMeasure.etvDist (W i) V) l (𝓝 0)) (E : Set X) :
    Tendsto (fun i => W i E) l (𝓝 (V E)) := by
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun i => ?_)
  exact (VectorMeasure.enorm_measure_le_variation (W i - V) E).trans
    (measure_mono (Set.subset_univ E))

/-- The actual two-source seed at each bare order has the ultraviolet-first
limit required by the selected plane recursion. Both density factors and
the source factorial are included before either limit. -/
theorem seedOrder_twoSource_viaUV (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Bool → ℂ) (t : NativeUVC3TopDilation)
    {f : ℕ} (hf : 2 ≤ f) (β : Fin f → SelectedPlaneLeg) (col : Fin 2 → Fin 3)
    (a : Slots f 2) (r : ℕ) :
    ∃ V : VM f 2, ∀ E,
      ViaUV D 0 (seedOrder D g c t β col a r E) (V E) := by
  classical
  let s := packet7InitialRadius D / 2
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hSize (L : ℝ) : packet9TorusSize D L 0 = s * L := by
    unfold packet9TorusSize s packet7InitialRadius
    rw [packet9_infraredScale_zero]
    ring
  have hLarge : ∀ᶠ L : ℝ in atTop, 1 ≤ s * L := by
    filter_upwards [eventually_ge_atTop (1 / s)] with L hL
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp hL
  have hVia (U : ℝ → VM f 2) (V : VM f 2)
      (hCut : ∀ L (hL : 0 < L), 1 ≤ s * L → ∀ E,
        Tendsto (seedOrder D g c t β col a r E L hL) atTop (𝓝 (U L E)))
      (hLimit : ∀ E, Tendsto (fun L => U L E) atTop (𝓝 (V E))) (E : Set (Pos f 2)) :
      ViaUV D 0 (seedOrder D g c t β col a r E) (V E) := by
    let F (L : ℝ) := if hL : 0 < L then seedOrder D g c t β col a r E L hL else fun _ => 0
    have hc (L : ℝ) (hSide : 1 ≤ s * L) : Tendsto (F L) atTop (𝓝 (U L E)) := by
      have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hSide) hs.le
      simpa only [F, dite_eq_left hL] using hCut L hL hSide E
    constructor
    · intro L hL
      have hSide : 1 ≤ s * L := by rw [← hSize]; exact (by norm_num : (1 : ℝ) ≤ 8).trans hL
      have h := hc L hSide
      change Tendsto (F L) atTop (𝓝 (limUnder atTop (F L)))
      rwa [h.limUnder_eq]
    · change Tendsto (fun L => limUnder atTop (F L)) atTop (𝓝 (V E))
      refine (hLimit E).congr' ?_
      filter_upwards [hLarge] with L hL
      exact (hc L hL).limUnder_eq.symm
  by_cases hj : ∀ l, (β l).2 = JetMultiIndex.zero
  · obtain ⟨U,V,hCut,hVol⟩ := packet8_twoSourceUVSeedOrder_iteratedVariation D g t hf
      (fun l => (β l).1) a (fun i => c (col i)) r
    refine ⟨V, hVia U V ?_ (tendsto_apply_of_variation hVol)⟩
    intro L hL hSide E
    convert tendsto_apply_of_variation (hCut L hSide) E using 1
    ext M
    simp only [seedOrder, ite_eq_left hj, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    norm_num [mul_assoc]
  · refine ⟨0, hVia (fun _ => 0) 0 ?_ (fun _ => tendsto_const_nhds)⟩
    intro L hL hSide E
    refine tendsto_const_nhds.congr fun M => ?_
    simp [seedOrder, hj]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
