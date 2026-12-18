-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
public import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementSum
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedTopOrderedSymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementSum
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import Mathlib.Tactic

/-! # Ordered packet evaluation of each shell-zero branching placement -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

/-- The physical site of an original bare occurrence at a relative placement. -/
@[expose] def printedPreparedBarePlacedSite {s : ℕ}
    (children : Fin (s + 1) → BareEndpoint) (t : Fin s → Position)
    (b : PlaneSlot (fun i => (children i).degree)) : Position :=
  Fin.cases 0 t b.1 + (children b.1).sites b.2

/-- The signed fast coefficient before the retained packets are inserted.
Both the original fast list and its occurrence owners stay in the connected
Pfaffian of (6.58)–(6.59). -/
@[expose] noncomputable def printedPreparedBareBranchFastWeight {s d : ℕ}
    (children : Fin (s + 1) → BareEndpoint) (t : Fin s → Position)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree)) : ℂ :=
  let A : PlaneWickDatum (s + 1) d := ⟨fun i => (children i).degree, R, fun _ => (0, 0)⟩
  let fast := planeInternalSlots A
  if fast.isEmpty then 0 else
    planeExternalSign A * planeGroupedConnectedPfaffian (dressedLine 0 0)
      Sigma.fst fast (bareFieldAt ∘ printedPreparedBarePlacedSite children t)

/-- At a fixed relative placement, summing the ordered retained packet
product over the physical anchor gives the full printed branch test.
The sum over retained permutations cancels the external factorial in the
symbol. The branch insertion factor survives once. -/
theorem printedPreparedBareBranchFast_hasSum_ordered (D : InfraredShellData)
    (a : ℝ) {s : ℕ} (children : Fin (s + 1) → BareEndpoint)
    (t : Fin s → Position) (d : ℕ) (q : Probe 1 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let x := printedPreparedBarePlacedSite children t
    let H (R : Fin N ↪ PlaneSlot (fun i => (children i).degree)) (u : Position) :=
      ∏ i, chartConstantSiteVector (x (R i) + u) (q.color i) *
        packetAt (q.packet i) (x (R i) + u - chartCellSite (q.color i) 0)
    let c := ((s + 1).factorial : ℂ)⁻¹ * ∏ i, (children i).activity a
    HasSum (fun u : Position => c * ∑ R, printedPreparedBareBranchFastWeight children t R * H R u)
      (∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        (topPlacementFastSymbol a children t d γ)) := by
  intro N x H c
  let I := Fin N ↪ PlaneSlot (fun i => (children i).degree)
  let A (R : I) := printedPreparedBareBranchFastWeight children t R
  let F (R : I) (i : Fin N) := bareFieldAt (x (R i))
  let B (R : I) (γ : Fin N → Fin 4) (p : Fin N → Momentum) :=
    ∏ i, fieldSymbol (γ i) (p i) (F R i)
  have hp (γ : Fin N → Fin 4) :
      torusPairing (preparedParentChargeProbe q γ) (topPlacementFastSymbol a children t d γ) =
        c * ∑ R : I, A R * torusPairing (preparedParentChargeProbe q γ) (B R γ) := by
    have hSymbol : topPlacementFastSymbol a children t d γ =
        fun p => c * ∑ R : I, A R * B R γ p := by
      funext p
      unfold topPlacementFastSymbol
      change (((s + 1).factorial : ℂ)⁻¹ * ((N.factorial : ℂ)⁻¹) *
        (∏ i, (children i).activity a)) * (∑ R : I, topSelectionSymbol
          (fun v => bareFieldAt (x v)) R γ p) = _
      rw [sum_topSelections_eq_ordered x γ p]
      have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
      have hc : (((s + 1).factorial : ℂ)⁻¹ * (N.factorial : ℂ)⁻¹ *
          (∏ i, (children i).activity a)) * (N.factorial : ℂ) = c := by
        dsimp [c]
        field_simp
      rw [← mul_assoc, hc]
      refine congrArg (c * ·) (Finset.sum_congr rfl fun R _ => ?_)
      unfold orderedTopSelection A printedPreparedBareBranchFastWeight
      dsimp only
      split_ifs <;> first | rfl | simp only [zero_mul]
    rw [hSymbol]
    change torusPairing (preparedParentChargeProbe q γ)
      (fun p => c * ∑ R : I, A R * B R γ p) = _
    have hB (R : I) : Continuous (B R γ) :=
      continuous_finsetProd _ fun i _ => (continuous_fieldSymbol _ _).comp (continuous_apply i)
    rw [torusPairing_const_mul, torusPairing_finset_sum _ _ _
      (fun R _ => (hB R).const_mul (A R))]
    refine congrArg (c * ·) (Finset.sum_congr rfl fun R _ => ?_)
    exact torusPairing_const_mul (n := 2 * d + 1)
      (preparedParentChargeProbe q γ) (A R) (B R γ)
  have hs (R : I) (γ : Fin N → Fin 4) :=
    preparedParent_orderedAnchorTest_hasSum (n := 2 * d + 1) (preparedParentChargeProbe q γ) (F R)
  have h (γ : Fin N → Fin 4) := (hasSum_sum (s := Finset.univ)
    (fun R _ => (hs R γ).mul_left (A R))).mul_left c
  simp_rw [hp]
  refine (hasSum_sum (s := Finset.univ) (fun γ _ => h γ)).congr_fun fun u => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (c * ·) (Finset.sum_congr rfl fun R _ => ?_)
  rw [← Finset.mul_sum]
  change A R * H R u = A R * ∑ γ : Fin N → Fin 4,
    preparedParentOrderedAnchorTest (preparedParentChargeProbe q γ) (F R) u
  rw [preparedParent_orderedAnchor_chargeSum D le_rfl]
  exact congrArg (A R * ·) (Finset.prod_congr rfl fun i _ =>
    (printedPreparedBareField_chargePacket D le_rfl q i (x (R i)) u).symm)

/-- The nested anchor evaluation sums over all relative placements
of a fixed printed branch. Tree-by-tree placement summability supplies
the outer convergence on the actual products of packets. -/
theorem printedPreparedBareBranchFast_hasSum_placements (D : InfraredShellData)
    (a : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
    (d : ℕ) (q : Probe 1 (2 * (d + 1))) :
    let τ : ShellTree 0 := ⟨k + 1, children⟩
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    let N := 2 * (d + 1)
    let c := ((k + 2).factorial : ℂ)⁻¹ * ∏ i, (children i).activity a
    HasSum
      (fun t : Fin (k + 1) → Position => ∑' u : Position,
        c * ∑ R : Fin N ↪ PlaneSlot (fun i => (children i).degree),
          printedPreparedBareBranchFastWeight children t R *
            ∏ i, chartConstantSiteVector (printedPreparedBarePlacedSite children t (R i) + u)
                (q.color i) *
              packetAt (q.packet i)
                (printedPreparedBarePlacedSite children t (R i) + u - chartCellSite (q.color i) 0))
      (∑ γ : Fin N → Fin 4, ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol (τ.words a 0 past 0 p) d γ)) := by
  intro τ past N c
  have hsum (γ : Fin N → Fin 4) :
      HasSum (fun t : Fin (k + 1) → Position =>
        torusPairing (preparedParentChargeProbe q γ) (topPlacementFastSymbol a children t d γ))
        (∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol (τ.words a 0 past 0 p) d γ)) := by
    let E := topPlacementEquiv children
    have H := (treePlacement_summable_at a 0 past (fun _ => by norm_num [past])
      (fun i => dressingDefined_zero i.val) d τ (preparedParentChargeProbe q γ)).1
    change Summable (fun p : τ.Positions 0 => ‖torusPairing (preparedParentChargeProbe q γ)
      (TreeWords.symbol (τ.words a 0 past 0 p) d γ)‖) at H
    have he := E.symm.hasSum_iff.mpr H.of_norm.hasSum
    refine he.congr_fun fun t => ?_
    congr 1
    funext p
    change topPlacementFastSymbol a children t d γ p =
      TreeWords.symbol (τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 (E.symm t)) d γ p
    rw [top_words_eq_append, ite_eq_right (Nat.succ_ne_zero k), List.nil_append,
      contractFastWords_symbol_top]
    change topPlacementFastSymbol a children t d γ p =
      topPlacementFastSymbol a children (E (E.symm t)) d γ p
    rw [Equiv.apply_symm_apply]
  refine (hasSum_sum (s := Finset.univ) (fun γ _ => hsum γ)).congr_fun fun t => ?_
  exact (printedPreparedBareBranchFast_hasSum_ordered D a children t d q).tsum_eq

end TiltedIsing.Impl.Reference.GMT17Printed
