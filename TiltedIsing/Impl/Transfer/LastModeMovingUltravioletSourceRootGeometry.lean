-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCollisionReserve
public import TiltedIsing.Impl.RG.FirstIntegrationExternalSummation
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletWinding
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletForestRate
import TiltedIsing.Impl.RG.FirstBalanceExternal
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletWeightedTreeLift
import Mathlib.Tactic

/-! # Short lifts relative to a prescribed physical source mark -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical BigOperators

/-- A lift pinned at a physical source cell either embeds jointly with the
physical source cells or pays the winding factor from the actual selected
BBF line lengths and input sizes. The source cells enter through a diameter
cutoff at the physical root (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_sourceChart_injOn_or_winding
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ A.tori)
    {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (Z : Fin (m + 1) → rgPeriodLattice T.basis) (a : ℝ) (ha : 0 ≤ a)
    (root : Fin (m + 1)) (v₀ : HexVertex)
    (hv₀ : v₀ ∈ rgPlanarPatternSupportFinset (p root).1)
    (marks : Finset HexCoord)
    (hmarks : ∀ x ∈ marks, ‖jetShellSite (x - (v₀.1 + (Z root).val))‖ <
      (T.scale : ℝ) / (24 * A.shapeConstant)) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    ∀ (rows columns : Fin S.toList.length → Σ i, Fin (n i)),
    (∀ j, s((rows j).1, (columns j).1) = s((S.toList.get j).1.1, (S.toList.get j).1.2)) →
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let lifted := witnessFirstStepPlanarVacuumCells
      ⟨m, fun i => firstBulkInputTranslation (Z i).val (p i)⟩
    let black j := firstBalanceBlackCentre (patch (columns j).1) (columns j).2 -
      torusFirstStepModeCoordinates (Z (columns j).1).val
    let white j := torusFirstStepModeCoordinates (-(patch (rows j).1).white (rows j).2) -
      torusFirstStepModeCoordinates (Z (rows j).1).val
    Set.InjOn q ((lifted ∪ marks : Finset HexCoord) : Set HexCoord) ∨
      Real.exp (a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) ≤
        (∏ i, Real.exp (2 * a * (rgPlanarPatternSize (p i).1 : ℝ))) *
          ∏ j, firstIntegrationSpatialWeight (2 * a) (black j - white j) := by
  intro n patch rows columns hends q lifted black white
  let R := torusFirstStepModeCoordinates
  let port (i : Fin (m + 1)) (v : HexVertex) := jetShellSite (R (-v.1) - R (Z i).val)
  let ports (i : Fin (m + 1)) := {x | ∃ v ∈ rgPlanarPatternSupportFinset (p i).1, x = port i v}
  have hport (i : Fin (m + 1)) (v : HexVertex) :
      port i v = jetShellSite (R (-(v.1 + (Z i).val))) := by
    dsimp only [port]
    rw [neg_add, map_add, map_neg R (Z i).val, sub_eq_add_neg]
  have hpatch (k : Fin (m + 1)) (t : HexVertex) (ht : t ∈ firstTreePatchSupport (patch k)) :
      jetShellSite (t.1 - R (Z k).val) ∈ ports k := by
    rw [firstTreeCanonicalInputData_support L M (p k)] at ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨v, hv, rfl⟩
  have hblack (k) : jetShellSite (black k) ∈ ports (columns k).1 := by
    have h := hpatch (columns k).1 _ (firstTreePatchBlackPosition_mem (patch (columns k).1) (columns k).2)
    by_cases ht : (patch (columns k).1).patch (columns k).2 = none <;>
      simpa only [black, firstTreePatchBlackPosition, firstBalanceBlackCentre, ht, ite_true,
        ite_false, firstTreePatchWhitePosition, R] using h
  have hwhite (k) : jetShellSite (white k) ∈ ports (rows k).1 :=
    hpatch (rows k).1 _ (firstTreePatchWhitePosition_mem (patch (rows k).1) (rows k).2)
  obtain ⟨child, parent, hc, hp, hprod⟩ :=
    lastMode_movingForest_rootedPorts S hS (fun k => (rows k).1) (fun k => (columns k).1) hends
      root (fun k => jetShellSite (black k)) (fun k => jetShellSite (white k)) ports hblack hwhite
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (m + 1)) => e.1.1) (fun e => e.1.2) S
  have hG : G.IsTree := wickSpanningTrees_isTree hS
  let b (i : Fin (m + 1)) : ℝ := rgPlanarPatternSize (p i).1
  let path := (∑ i, b i) + ∑ i, Real.sqrt ‖child i - parent i‖
  let radius := Real.sqrt ((T.scale : ℝ) / (24 * A.shapeConstant))
  have hnorm (x y : HexCoord) :
      ‖jetShellSite (R (-x)) - jetShellSite (R (-y))‖ = ‖jetShellSite (x - y)‖ := by
    simp only [R, jetShellSite, Complex.norm_def, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Int.cast_sub, Int.cast_neg]
    congr 1
    ring
  have hhop (i : Fin (m + 1)) (c d : ℂ) (hc : c ∈ ports i) (hd : d ∈ ports i) :
      Real.sqrt ‖c - d‖ ≤ b i := by
    obtain ⟨v, hv, rfl⟩ := hc
    obtain ⟨w, hw, rfl⟩ := hd
    exact lastMode_liftedPatternPort_sqrtDist_le_size (p i).1 hv hw (R (Z i).val)
  by_cases hr : radius ≤ path
  · right
    have hrad : Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)) = 2 * radius := by
      rw [show (T.scale : ℝ) / (6 * A.shapeConstant) =
        4 * ((T.scale : ℝ) / (24 * A.shapeConstant)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num [radius]
    have hweight (k : Fin S.toList.length) :
        firstIntegrationSpatialWeight (2 * a) (black k - white k) =
          Real.exp (2 * a * Real.sqrt ‖jetShellSite (black k) - jetShellSite (white k)‖) := by
      have he : jetShellSite (black k) - jetShellSite (white k) = jetShellSite (black k - white k) := by
        apply Complex.ext <;> simp [jetShellSite]
      rw [he]
      unfold firstIntegrationSpatialWeight momentumNorm
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [jetShellSite, pow_two]
    simp_rw [hweight]
    rw [← hprod a, hrad, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simpa only [path, b, Finset.mul_sum, mul_add, mul_assoc, mul_comm a 2, mul_left_comm] using
      mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha)
  · left
    have hx (x : HexCoord) (hx : x ∈ lifted ∪ marks) :
        Real.sqrt ‖jetShellSite (R (-x)) - port root v₀‖ < radius := by
      rcases Finset.mem_union.mp hx with hl | hm
      · rw [show lifted = _ from lastMode_movingVacuumCells_independentTranslation p
            (fun i => (Z i).val)] at hl
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hl
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        rw [← hport]
        exact (lastMode_liftedPort_rootPath_le G hG.connected root ports (port root v₀)
          ⟨v₀, hv₀, rfl⟩ child parent hc hp b (fun _ => Nat.cast_nonneg _) hhop i (port i v)
          ⟨v, hv, rfl⟩).trans_lt (lt_of_not_ge hr)
      · rw [hport, hnorm]
        exact Real.sqrt_lt_sqrt (norm_nonneg _) (hmarks x hm)
    intro x hx' y hy' he
    by_contra hne
    have hper := torusFirstStep_period_jetShellSite_lower A hT (x - y)
      (QuotientAddGroup.eq_iff_sub_mem.mp he) (sub_ne_zero.mpr hne)
    have htri := lastMode_sqrtNorm_sub_le (jetShellSite (R (-x))) (port root v₀) (jetShellSite (R (-y)))
    rw [hnorm, norm_sub_rev (port root v₀)] at htri
    have hrad : Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)) = 2 * radius := by
      rw [show (T.scale : ℝ) / (6 * A.shapeConstant) =
        4 * ((T.scale : ℝ) / (24 * A.shapeConstant)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num [radius]
    have hlower := (Real.sqrt_le_sqrt hper).trans htri
    rw [hrad] at hlower
    linarith [hx x hx', hx y hy']

end TiltedIsing.Impl.Transfer
