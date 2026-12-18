-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularRoles
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryTransport
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTuplePatch
import Mathlib.Tactic

/-! # Absolute finite BBF mass under the regular occurrence transport -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem vacuumPlanar_fullChoice_externalCount {n : ℕ} (c : Fin n → Bool)
    (P : Finset (Fin n)) (hP : P = Finset.univ) :
    firstTreeRoleCount (firstTreeChoiceRole c P) .external = 0 := by
  classical
  rw [hP]
  unfold firstTreeRoleCount
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun i => ?_⟩
  have h := i.property
  cases hc : c i.val <;> simp [firstTreeChoiceRole,hc] at h

/-- A complete change of the two colour blocks bounds the norm of the
BBF sum before grouping any planar history. Both enumerations contain
the corresponding selected slots and the actual residual cofactor. -/
theorem vacuumPlanar_bbfCoordinateMass_le_of_colourBlocks
    {V : Type*} [Fintype V] [LinearOrder V] {n m : ℕ}
    (a : GaussianOccurrenceFamily V n) (a' : GaussianOccurrenceFamily V m)
    (c : Fin n → Bool) (c' : Fin m → Bool)
    (C : Matrix (Fin n) (Fin n) ℂ) (C' : Matrix (Fin m) (Fin m) ℂ)
    (i : TorusFirstStepBBFCoordinateIndex (d := 0) a c)
    (P : TorusFirstStepBBFChoice c') (hP : P.val = Finset.univ) :
    let r := firstTreeChoiceRole c i.1.val
    let r' := firstTreeChoiceRole c' P.val
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum r i.1.property)
    let f' := firstTreeOccurrenceRelabel a' (firstTreeBalancedRoleEnum r' P.property)
    let G := C.submatrix (firstTreeRoleBlackSlot r i.1.property) (firstTreeRoleWhiteSlot r i.1.property)
    let G' := C'.submatrix (firstTreeRoleBlackSlot r' P.property) (firstTreeRoleWhiteSlot r' P.property)
    ∀ (B W : Fin (firstTreeRoleCount r .fastBlack) ≃ Fin (firstTreeRoleCount r' .fastBlack)),
      f.blackVertex = f'.blackVertex ∘ B →
      f.whiteVertex = f'.whiteVertex ∘ W →
      G = G'.submatrix B W →
      (∑' h : TorusFirstStepBBFCoordinateIndex (d := 0) a c,
        ‖torusFirstStepBBFCoordinateEntry C a c id id (fun _ => 0) ∅ h‖) ≤
      ∑' h : TorusFirstStepBBFCoordinateIndex (d := 0) a' c',
        ‖torusFirstStepBBFCoordinateEntry C' a' c' id id (fun _ => 0) ∅ h‖ := by
  classical
  intro r r' f f' G G' B W hb hw hg
  let row (S : Finset (ForestPair V)) (h : ContractionHistory
      (firstTreeRoleCount r' .fastBlack) S.toList.length) :=
    ‖contractionCovarianceProduct G' h‖ * ‖outerResidualIntegral S f'.blackVertex f'.whiteVertex h G'‖
  have hEmb (S : Finset (ForestPair V)) :=
    vacuumPlanar_historyEmbedding_of_colourEquivs S B W f'.blackVertex f'.whiteVertex G'
  let S := i.2.1
  have h₀ : i.2.2.1.val ∈
      compatibleContractionHistories S.val.toList (f'.blackVertex ∘ B) (f'.whiteVertex ∘ W) := by
    rw [← hb,← hw]
    exact i.2.2.1.property
  obtain ⟨E,_⟩ := hEmb S.val
  let e (j : Fin (firstTreeRoleCount r' .external)) : Fin (2*0) :=
    Fin.elim0 (Fin.cast (vacuumPlanar_fullChoice_externalCount c' P.val hP) j)
  let i' : TorusFirstStepBBFCoordinateIndex (d := 0) a' c' := ⟨P,S,E ⟨i.2.2.1.val,h₀⟩,e⟩
  rw [vacuumPlanar_sum_coordinates_eq_history_sum C a c i,
    vacuumPlanar_sum_coordinates_eq_history_sum C' a' c' i']
  change (∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
    ‖contractionCovarianceProduct G h‖ * ‖outerResidualIntegral S f.blackVertex f.whiteVertex h G‖) ≤
      ∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories S.toList f'.blackVertex f'.whiteVertex,
        row S h
  rw [hb,hw,hg]
  apply Finset.sum_le_sum
  intro T _
  let X := compatibleContractionHistories T.toList (f'.blackVertex ∘ B) (f'.whiteVertex ∘ W)
  let Y := compatibleContractionHistories T.toList f'.blackVertex f'.whiteVertex
  obtain ⟨E,hE⟩ := hEmb T
  let lhs (h : ContractionHistory (firstTreeRoleCount r .fastBlack) T.toList.length) :=
    ‖contractionCovarianceProduct (G'.submatrix B W) h‖ *
      ‖outerResidualIntegral T (f'.blackVertex ∘ B) (f'.whiteVertex ∘ W) h (G'.submatrix B W)‖
  change (∑ h ∈ X, lhs h) ≤ ∑ h ∈ Y, row T h
  rw [← Finset.sum_coe_sort X lhs, ← Finset.sum_coe_sort Y (row T)]
  have hle : (∑' h : X, lhs h.val) ≤ ∑' h : Y, row T h.val := by
    calc
      _ = ∑' h : X, row T (E h).val := by
        apply tsum_congr
        intro h
        unfold lhs row
        rw [(hE h).1, (hE h).2]
      _ ≤ _ := tsum_comp_le_tsum_of_inj (f := fun h : Y => row T h.val) Summable.of_finite
        (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) E.injective
  simpa only [tsum_fintype] using hle

end TiltedIsing.Impl.RG.Packet3

