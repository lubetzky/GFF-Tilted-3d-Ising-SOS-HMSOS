-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVPlanarImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBareVacuumOrder
import Mathlib.Tactic

/-! # Exhaustion of the planar UV coefficient at the prescribed sources -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer
open scoped Classical Topology

/-- Site windows exhaust the bare principal source coefficient on the
same cutoff, with no period limit or source-image sum. The window uses
exactly the support criterion in the labelled finite-window readout. -/
theorem physicalT3_nativeUV_principalPlanarOrders_tendsto_of_bareMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (j : Fin 2) :
    let I k := VacuumPositivePlanarCutoffHistory T e k
    let bare (z : Σ k, I k) :=
      physicalVacuumBarePlanarCutoffRow D β ξ w S O e z.2.1 z.2.2.1 z.2.2.2 j
    let original : Set (Σ k, I k) := {z | z.2.2.1.val.2 = 0}
    Summable (fun z => ‖bare z‖) →
    Tendsto (fun W : Finset HexVertex => ∑' k, ∑' u : {u : I k //
        u.2.1.val.2 = 0 ∧ ∀ v, u.2.1.val.1 v ∈ vacuumPlanarWindowInputs W}, bare ⟨k,u.val⟩)
      atTop (𝓝 (∑' z : original, bare z.val)) := by
  intro I bare original hAbs
  let fits (W : Finset HexVertex) : Set (Σ k, I k) :=
    {z | z ∈ original ∧ ∀ v, z.2.2.1.val.1 v ∈ vacuumPlanarWindowInputs W}
  let window (W : Finset HexVertex) := (fits W).indicator bare
  have hnorm (W : Finset HexVertex) (z : Σ k, I k) : ‖window W z‖ ≤ ‖bare z‖ := by
    by_cases h : z ∈ fits W <;> simp [window, h]
  have ht : Tendsto (fun W => ∑' z, window W z) atTop
      (𝓝 (∑' z, original.indicator bare z)) := by
    apply tendsto_tsum_of_dominated_convergence hAbs
    · intro z
      refine tendsto_const_nhds.congr' ?_
      let U := Finset.univ.biUnion (fun v => (z.2.2.1.val.1 v).support)
      filter_upwards [eventually_ge_atTop U] with W hW
      have hU (v) : (z.2.2.1.val.1 v).support ⊆ W := by
        intro p hp
        exact hW (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hp⟩)
      have he : z ∈ fits W ↔ z ∈ original :=
        ⟨fun h => h.1, fun h => ⟨h, fun v => (mem_vacuumPlanarWindowInputs W _).mpr (hU v)⟩⟩
      by_cases hz : z ∈ original <;> simp [window, he, hz]
    · exact Eventually.of_forall hnorm
  rw [← tsum_subtype original bare] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro W
  have hs := hAbs.of_nonneg_of_le (fun z => norm_nonneg (window W z)) (hnorm W)
  dsimp only
  rw [hs.of_norm.tsum_sigma]
  apply tsum_congr
  intro k
  let F : Set (I k) := {u | u.2.1.val.2 = 0 ∧ ∀ v, u.2.1.val.1 v ∈ vacuumPlanarWindowInputs W}
  change (∑' u, window W ⟨k,u⟩) = ∑' u : F, bare ⟨k,u.val⟩
  rw [tsum_subtype F (fun u => bare ⟨k,u⟩)]
  exact tsum_congr fun u => by
    have he : (⟨k,u⟩ : Σ k, I k) ∈ fits W ↔ u ∈ F := Iff.rfl
    by_cases hu : u ∈ F <;> simp [window, Set.indicator, he, hu]

end TiltedIsing.Impl.RG.Packet3
