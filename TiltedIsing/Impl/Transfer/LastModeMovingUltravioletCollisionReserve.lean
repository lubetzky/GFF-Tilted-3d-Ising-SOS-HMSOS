-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFootprintWinding
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedLift
public import TiltedIsing.Impl.RG.FirstTreesPatchEndpoints
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletForestRate
import TiltedIsing.Impl.RG.FirstBalanceExternal
import Mathlib.Tactic

/-! # Collision reserve at the actual selected ultraviolet columns -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- When the lifted vacuum footprint collides after period projection, its
actual selected line lengths and input sizes pay the winding reserve. The
black column is centred at the white vertex of its patch, or at the black
vertex for an identity column (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_collidingLift_le_of_selectedLines
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori)
    {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (Z : Fin (m + 1) → rgPeriodLattice T.basis) (a : ℝ) (ha : 0 ≤ a) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    ∀ (rows columns : Fin S.toList.length → Σ i, Fin (n i)),
    (∀ j, s((rows j).1, (columns j).1) = s((S.toList.get j).1.1, (S.toList.get j).1.2)) →
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let lifted := witnessFirstStepPlanarVacuumCells
      ⟨m, fun i => firstBulkInputTranslation (Z i).val (p i)⟩
    ¬ Set.InjOn q (lifted : Set HexCoord) →
    let black j := firstBalanceBlackCentre (patch (columns j).1) (columns j).2 -
      torusFirstStepModeCoordinates (Z (columns j).1).val
    let white j := torusFirstStepModeCoordinates (-(patch (rows j).1).white (rows j).2) -
      torusFirstStepModeCoordinates (Z (rows j).1).val
    Real.exp (a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) ≤
      (∏ i, Real.exp (2 * a * (rgPlanarPatternSize (p i).1 : ℝ))) *
        ∏ j, Real.exp (2 * a * Real.sqrt ‖jetShellSite (black j - white j)‖) := by
  intro n patch rows columns hends q lifted hcollision black white
  obtain ⟨uLift, huLift, vLift, hvLift, he, hne⟩ :
      ∃ u ∈ lifted, ∃ v ∈ lifted, q u = q v ∧ u ≠ v := by
    by_contra h
    apply hcollision
    intro u hu v hv he
    by_contra hne
    exact h ⟨u, hu, v, hv, he, hne⟩
  have hL := lastMode_movingVacuumCells_independentTranslation p (fun i => (Z i).val)
  change lifted = _ at hL
  rw [hL] at huLift hvLift
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp huLift
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hvLift
  obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨u, hpu, rfl⟩ := Finset.mem_image.mp hu₀
  obtain ⟨v, hpv, rfl⟩ := Finset.mem_image.mp hv₀
  let mode := torusFirstStepModeCoordinates
  let port (i : Fin (m + 1)) (v : HexVertex) := jetShellSite (mode (-v.1) - mode (Z i).val)
  let ports (i : Fin (m + 1)) := {x | ∃ v ∈ rgPlanarPatternSupportFinset (p i).1, x = port i v}
  have hport (k : Fin (m + 1)) (t : HexVertex) (ht : t ∈ firstTreePatchSupport (patch k)) :
      jetShellSite (t.1 - mode (Z k).val) ∈ ports k := by
    rw [firstTreeCanonicalInputData_support L M (p k)] at ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨v, hv, rfl⟩
  have hblack (k) : jetShellSite (black k) ∈ ports (columns k).1 := by
    have h := hport (columns k).1 _ (firstTreePatchBlackPosition_mem (patch (columns k).1) (columns k).2)
    by_cases ht : (patch (columns k).1).patch (columns k).2 = none <;>
      simpa only [black, firstTreePatchBlackPosition, firstBalanceBlackCentre, ht, ite_true,
        ite_false, firstTreePatchWhitePosition, mode] using h
  have hwhite (k) : jetShellSite (white k) ∈ ports (rows k).1 :=
    hport (rows k).1 _ (firstTreePatchWhitePosition_mem (patch (rows k).1) (rows k).2)
  obtain ⟨child, parent, hc, hp, hprod⟩ :=
    lastMode_movingForest_rootedPorts S hS (fun k => (rows k).1) (fun k => (columns k).1) hends
      i (fun k => jetShellSite (black k)) (fun k => jetShellSite (white k)) ports hblack hwhite
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (m + 1)) => e.1.1) (fun e => e.1.2) S
  have hG : G.IsTree := wickSpanningTrees_isTree hS
  have hw := lastMode_movingVacuum_footprintWinding_le A hT G hG.connected i (fun k => (p k).1)
    Z (port i u) child parent a ha ⟨u, hpu, rfl⟩ hc hp i j u v hpu hpv he hne
  rw [hprod] at hw
  have hsub (k) : jetShellSite (black k) - jetShellSite (white k) =
      jetShellSite (black k - white k) := by
    apply Complex.ext <;> simp [jetShellSite]
  simpa only [hsub] using hw

end TiltedIsing.Impl.Transfer
