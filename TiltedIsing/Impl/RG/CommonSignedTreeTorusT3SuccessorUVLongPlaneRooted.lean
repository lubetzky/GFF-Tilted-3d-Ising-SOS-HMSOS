-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlanePressure
import Mathlib.Tactic

/-! # The independent plane pinned-root mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

/-- Plane primitive histories after collecting the outgoing coordinate
assignments. The dimension-one assignment is held constant solely to
retain the original balanced choice and contraction history. -/
abbrev PlaneUnaryQuarticHistoryAt (P : TorusFirstTreesPlanarInput) :=
  let words := vacuumBarePlanarWords (fun _ : Fin 1 => P)
  let colour j := !(firstTreeInputSlotLabel words j).2
  {h : PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P) 1 //
    firstTreeRoleCount (firstTreeChoiceRole colour h.1.val) .external = 4 ∧
      ∀ i, h.2.2.2 i = 0}

/-- The plane fibre is determined by its balanced choice. Its count
spends no reserve on the outgoing position window. -/
theorem planeUnaryQuarticHistoryAt_card_le (P : TorusFirstTreesPlanarInput) :
    Fintype.card (PlaneUnaryQuarticHistoryAt P) ≤ (2 * P.edges.card).choose 4 := by
  let words := vacuumBarePlanarWords (fun _ : Fin 1 => P)
  let colour j := !(firstTreeInputSlotLabel words j).2
  let e (h : PlaneUnaryQuarticHistoryAt P) :
      {s : TorusFirstStepBBFChoice colour //
        firstTreeRoleCount (firstTreeChoiceRole colour s.val) .external = 4} :=
    ⟨h.val.1, h.property.1⟩
  have hslots : Fintype.card (FirstTreeInputSlot words) = 2 * P.edges.card := by
    change Fintype.card (Σ i : Fin 1, Fin (words i).length) = _
    rw [Fintype.card_sigma]
    simp [Fintype.card_fin, Fin.sum_univ_one, words, vacuumBarePlanarWords, List.length_flatMap, Nat.mul_comm]
  rw [← hslots]
  refine (Fintype.card_le_of_injective e ?_).trans (physicalT3_uvFourSlotChoice_card_le colour)
  rintro ⟨⟨c, t, k, u⟩, hu⟩ ⟨⟨c', t', k', u'⟩, hu'⟩ he
  have hc : c = c' := congrArg Subtype.val he
  subst c'
  have htEmpty (s : {S // S ∈ wickSpanningTrees (V := Fin 1)}) : s.val = ∅ :=
    Finset.card_eq_zero.mp (by simpa using wickSpanningTrees_card s.property)
  have ht : t = t' := Subtype.ext ((htEmpty t).trans (htEmpty t').symm)
  subst t'
  have hlen : t.val.toList.length = 0 := by rw [Finset.length_toList, htEmpty t, Finset.card_empty]
  have hk : k = k' := by
    apply Subtype.ext
    let m := firstTreeRoleCount (firstTreeChoiceRole colour c.val) .fastBlack
    change (k.val : ContractionHistory m t.val.toList.length) = k'.val
    let noMarks : Subsingleton (ContractionHistory m t.val.toList.length) := by
      rw [hlen]
      exact inferInstanceAs (Subsingleton Unit)
    exact Subsingleton.elim _ _
  subst k'
  have hU : u = u' := funext fun i => (hu.2 i).trans (hu'.2 i).symm
  subst u'
  rfl

/-- The rooted plane bound pays the quartic history count and the
internal connecting length with the same size reserve. The plane
profile is summed once over the original pinning sites. -/
theorem uvUnaryPlane_rootProfile_le_of_siteCap
    {s sMax c δ K : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (hc : 0 ≤ c)
    (hδ : 0 < δ) (hK : 0 ≤ K)
    (mass : ∀ P, PlaneUnaryQuarticHistoryAt P → ℝ≥0∞)
    (activity : TorusFirstTreesPlanarInput → ℝ≥0∞) (B : ℝ≥0∞)
    (hm : ∀ P h, mass P h ≤ ENNReal.ofReal K * activity P)
    (g : Pt → ℝ≥0∞) (pin : HexCoord)
    (root : ∀ P, PlaneUnaryQuarticHistoryAt P → HexVertex)
    (hroot : ∀ P h, root P h ∈ P.support)
    (hB : ∀ z : HexVertex, (∑' P : TorusFirstTreesPlanarInput, if z ∈ P.support then
      ENNReal.ofReal (Real.exp ((2*δ) * (P.edges.card : ℝ))) * activity P else 0) ≤ B) :
    (∑' h : Σ P, PlaneUnaryQuarticHistoryAt P,
      (ENNReal.ofReal (Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength h.1))) * mass h.1 h.2) *
        g (torusFirstStepModeCoordinates ((root h.1 h.2).1 - pin))) ≤
      (ENNReal.ofReal (K * (384 / δ^4 * Real.exp (c^2 * sMax / (2*δ)))) * B) *
        (2 * ∑' z, g z) := by
  let C := 384 / δ^4 * Real.exp (c^2 * sMax / (2*δ))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let weight (P : TorusFirstTreesPlanarInput) (h : PlaneUnaryQuarticHistoryAt P) :=
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength P))) * mass P h
  let cost (P : TorusFirstTreesPlanarInput) :=
    ENNReal.ofReal (Real.exp ((2*δ) * (P.edges.card : ℝ))) * activity P
  have hfibre (P : TorusFirstTreesPlanarInput) :
      (∑' h, weight P h) ≤ ENNReal.ofReal (K*C) * cost P := by
    let a := Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength P))
    have hcoef : (Fintype.card (PlaneUnaryQuarticHistoryAt P) : ℝ) * a ≤
        C * Real.exp ((2*δ) * (P.edges.card : ℝ)) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast planeUnaryQuarticHistoryAt_card_le P)
        (Real.exp_nonneg _)).trans
        (physicalT3_uvQuartic_count_mul_length_le_of_sizeReserve P hs hMax hc hδ)
    calc
      _ ≤ ∑' _ : PlaneUnaryQuarticHistoryAt P, ENNReal.ofReal a * (ENNReal.ofReal K * activity P) :=
        ENNReal.tsum_le_tsum fun h => mul_le_mul_of_nonneg_left (hm P h) bot_le
      _ = ENNReal.ofReal ((Fintype.card (PlaneUnaryQuarticHistoryAt P) : ℝ) * a) *
          (ENNReal.ofReal K * activity P) := by
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef) bot_le).trans_eq ?_
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hK]
        unfold cost
        ac_rfl
  let profile (x : HexVertex) := g (torusFirstStepModeCoordinates (x.1 - pin))
  have hsite (z : HexVertex) :
      (∑' P, if z ∈ P.support then ENNReal.ofReal (K*C) * cost P else 0) ≤ ENNReal.ofReal (K*C) * B := by
    calc
      _ = ENNReal.ofReal (K*C) * ∑' P : TorusFirstTreesPlanarInput, if z ∈ P.support then cost P else 0 := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro P
        split_ifs <;> simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB z) bot_le
  have hfibre' (P : TorusFirstTreesPlanarInput) :
      (∑' h : {h : Σ P, PlaneUnaryQuarticHistoryAt P // h.1 = P}, weight h.val.1 h.val.2) ≤
        ENNReal.ofReal (K*C) * cost P := by
    let e : PlaneUnaryQuarticHistoryAt P ≃ {h : Σ P, PlaneUnaryQuarticHistoryAt P // h.1 = P} :=
      { toFun := fun h => ⟨⟨P,h⟩,rfl⟩
        invFun := fun h => h.property ▸ h.val.2
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨⟨p,h⟩,rfl⟩; rfl }
    rw [← e.tsum_eq]
    exact hfibre P
  have h := physicalT3_uvRootProfile_le_of_inputActivity
    (fun h : Σ P, PlaneUnaryQuarticHistoryAt P => h.1)
    (fun h => root h.1 h.2) TorusFirstTreesPlanarInput.support
    (fun h => weight h.1 h.2) (fun P => ENNReal.ofReal (K*C) * cost P) profile
    (ENNReal.ofReal (K*C) * B) (fun h => hroot h.1 h.2) hfibre' hsite
  refine h.trans_eq ?_
  congr 1
  change (∑' x : HexCoord × Bool, g (torusFirstStepModeCoordinates (x.1 - pin))) = _
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype (L := SummationFilter.unconditional Bool), Finset.sum_const,
    Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, ← ENNReal.tsum_mul_left]
  exact ((Equiv.subRight pin).trans torusFirstStepModeCoordinates.toEquiv).tsum_eq (fun z => 2 * g z)

end TiltedIsing.Impl.RG.Packet3
