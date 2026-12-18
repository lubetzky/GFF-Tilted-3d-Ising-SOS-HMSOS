-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarEnvelopes
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarWitness
import TiltedIsing.Impl.Sos.PlanarHistoryFatGeometry

/-! # Fat geometry of the intrinsic planar interface envelope -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal Topology
noncomputable section

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- Each pattern supporting the actual fat planar envelope has size at
-- least the doubled interface budget and is fat at the source radius,
-- with one geometry error tending to zero at large inverse temperature.
theorem interfaceRgPlanarFatEnvelopeLiftFirst_geometry {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
        ∀ (P : RGPlanarPattern),
          interfaceRgPlanarEnvelopeLiftFirst U false β β ⌈β ^ (1 / 10 : ℝ)⌉₊ (historyRadius β) P ≠ 0 →
          interfaceHistoryBudget β ≤ (rgPlanarPatternSize P : ℝ) ∧
            IsFatSupportPattern ⟨ε β, hε⟩ ⟨historyRadius β / 2, hr⟩ P.1 := by
  let C := interfaceWitnessConstantOf U
  let ε (β : ℝ) := (1 + C) * mixedTorusGeometryError 1 β
  have hC : 0 ≤ C := interfaceWitnessConstantOf_nonneg U
  have radius : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  refine ⟨ε, by simpa only [ε, mul_zero] using
    (mixedTorusGeometryError_tendsto 1).const_mul (1 + C), ?_⟩
  filter_upwards [interfaceRgPlanarFatEnvelopeLiftFirst_periodicWitness U,
    radius.eventually_ge_atTop 2, eventually_gt_atTop (0 : ℝ)] with β hw hR hβ
  let R := historyRadius β
  let δ := C * (historyThinThreshold β + historyLength β / interfaceHistoryBudget β)
  have hRp : 0 < R := by linarith
  have hL : 0 ≤ historyLength β := by unfold historyLength; positivity
  have hd : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ.le _
  have hB : 0 < historyBudget β := by
    unfold historyBudget
    exact_mod_cast Nat.ceil_pos.mpr (Real.sqrt_pos.2 hβ)
  have hδ : 0 ≤ δ := mul_nonneg hC
    (add_nonneg hd (div_nonneg hL (interfaceHistoryBudget_nonneg β)))
  have hδ' : δ ≤ C * (historyThinThreshold β + historyLength β / historyBudget β) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_left hL hB (historyBudget_le_interfaceHistoryBudget β))) hC
  have hε : 0 < ε β := by
    dsimp [ε, mixedTorusGeometryError]
    exact mul_pos (by linarith) (add_pos_of_pos_of_nonneg (div_pos (by norm_num) hRp)
      (mul_nonneg (by norm_num) (add_nonneg hd (div_nonneg (mul_nonneg zero_le_one hL) hB.le))))
  have herr : 70 / R + 32 * δ ≤ ε β := by
    dsimp only [ε, mixedTorusGeometryError]
    rw [one_mul]
    dsimp only [R]
    nlinarith [mul_nonneg hC (div_nonneg (by norm_num : (0 : ℝ) ≤ 70) hRp.le),
      add_nonneg hd (div_nonneg hL hB.le)]
  have hrp : 0 < R / 2 := by linarith
  refine ⟨hε, hrp, fun P hfat => ?_⟩
  let T := hmsosRgPlanarEdges P
  have hφ : ∃ φ : PlanarFootprintReference, (T : Set _) ⊆ φ.tiling := by
    by_contra hn
    exact hfat (dite_eq_right hn)
  let F : SosPlanarHistoryPattern := ⟨T, hφ, hmsosRgPlanarEdges_connected P⟩
  obtain ⟨r, hr, hregion⟩ := sosPlanarPattern_region_bound F
  obtain ⟨N, hN⟩ := hw P hfat
  let n : ℕ+ := ⟨max N ⌈6 * (r + R / 2)⌉₊ + 1, by omega⟩
  have hn₀ : N ≤ (n : ℕ) := (le_max_left _ _).trans (Nat.le_succ _)
  have hwidth : 6 * (r + R / 2) < (n : ℝ) := (Nat.le_ceil _).trans_lt (by
    exact_mod_cast (show ⌈6 * (r + R / 2)⌉₊ < (n : ℕ) from
      lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _)))
  let E := periodicTilePattern n n n (T.image (projectPeriodicTile n n n))
  obtain ⟨hm, hs, _⟩ := hN n hn₀
  change E ∈ interfaceSixClassFamily U β n n n at hm
  obtain ⟨hsize, root, p, hp⟩ := hm
  have hfatT : IsFatTorusPattern n n n (E : Set _) ⟨ε β, hε⟩ ⟨R / 2, hrp⟩ := by
    rw [← hp]
    exact (p.isFatTorus hR hδ).mono_error herr
  have hs' : E.card = rgPlanarPatternSize P := hs
  refine ⟨?_, P.2.1, ?_⟩
  · rwa [← hs']
  · have hMeas : MeasurableSet (coveredRegion (T : Set _)) := by
      apply IsCompact.measurableSet
      apply Finset.isCompact_biUnion
      intro e _
      exact (isCompact_triangleRegion e.1).union (isCompact_triangleRegion e.2)
    unfold IsFatPattern
    rw [← hmsosRgPlanarEdges_coe P]
    apply sosPlanarFatness_of_projection (n := n) (Θ₁ := n) (Θ₂ := n) _ hMeas
      ⟨ε β, hε⟩ ⟨R / 2, hrp⟩ r hr hregion hwidth
    rw [sosPlanarPattern_region_projects F n n n]
    unfold IsFatTorusPattern at hfatT
    convert hfatT using 4 <;> ext q <;> simp only [E, F, T, Finset.mem_image]

end
end TiltedIsing.Impl.RG
