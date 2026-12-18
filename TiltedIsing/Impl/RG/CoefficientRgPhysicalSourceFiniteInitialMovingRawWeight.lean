-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredCarry
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRootedGeometry
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAreaWeight

/-! # Transport of the source-rooted mass to the raw one-source weight -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- On initial zero-jet fields the raw remainder weight is paid by the
source-rooted spatial mass and the first distance moment. The degree
factor retains the exact ordered factorial (Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_sourceRootedRawWeight_le
    (E : TorusFirstTreesPlanarSourceEdge) {S : Finset FieldOccurrence}
    (k : ℕ) (α : Fin (2*k+2) → Fin 4) (v : Fin (2*k+2) → FieldOccurrence) (hv : ∀ j, v j ∈ S)
    {s κ b ρ : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hb : κ * Real.sqrt s ≤ b) :
    let u := (firstTreePlanarOccurrence E.val.1).2
    let x (j : Fin (2*k+2)) := (v j).2 - u
    let i : SourceRGRawSourceIndex := ⟨k, (fun j => (α j, JetMultiIndex.zero)), x⟩
    let L := anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S)
    sourceRGRawAnchoredRemainderWeight 0 κ ρ s i ≤
      (ρ^(2*k+2) / ((2*k+2).factorial : ℝ)) * ((1 + 2*L^2) * Real.exp (b*L)) := by
  intro u x i L
  let z := torusFirstTreesBulkOccurrence E.val.1
  have hz : z ∈ torusFirstTreesSourceOccurrenceSupport E ∪ S :=
    Finset.mem_union_left _ (by simp [z, torusFirstTreesSourceOccurrenceSupport])
  have hzcoord : z.2 = u := torusFirstTrees_bulkOccurrence_coordinate_eq_planar _
  have hArea := sourceAnchoredAreaWeight_le_of_occurrenceSupport v z hz
    (fun j => Finset.mem_union_right _ (hv j)) hκ hs.le hb
  have ht : Fin.cons z.2 (fun j => (v j).2) =
      fun j => (Fin.cons 0 x : Fin (2*k+2+1) → ℤ × ℤ) j + z.2 := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    · simp [x, ← hzcoord]
  unfold sourceAnchoredAreaWeight at hArea
  rw [ht, jetPositionWeight, jetPositionDiameter_translate] at hArea
  have hW : jetPositionWeight κ s (Fin.cons 0 x) ≤ Real.exp (b*L) :=
    (mul_le_mul_iff_right₀ (inv_pos.mpr (sq_pos_of_pos hs))).mp (by
      unfold jetPositionWeight
      simpa only [mul_comm ((s^2)⁻¹)] using hArea)
  have hj : jetWordOrder i.2.1 = 0 := by simp [i, jetWordOrder, JetMultiIndex.zero, JetMultiIndex.order]
  have hS : s^k ≤ 1 := pow_le_one₀ hs.le hs₁
  have hLoc : (if k = 0 then s * ∑ l, ‖rgIntegerDisplacement (x l)‖ else 1) ≤ 1+2*L^2 := by
    split_ifs with hk
    · subst k
      have hd : (∑ l, ‖rgIntegerDisplacement (x l)‖) ≤ 2 * L^2 :=
        torusFirstTrees_sourceRootedBilinearMoment_le E v hv
      calc
        _ ≤ ∑ l, ‖rgIntegerDisplacement (x l)‖ :=
          mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) hs₁
        _ ≤ _ := hd.trans (by linarith)
    · nlinarith [sq_nonneg L]
  have hLoc₀ : 0 ≤ (if k = 0 then s * ∑ l, ‖rgIntegerDisplacement (x l)‖ else 1) := by
    split_ifs <;> positivity
  have hweight0 : jetPositionWeight 0 s x = 1 := by simp [jetPositionWeight]
  unfold sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight sourceRGRawSourceWeight
  rw [hj, hweight0]
  change (ρ^(2*k+2) / ((2*k+2).factorial : ℝ)) * s^(k+0) * 1 *
    (if k+0 = 0 then s * ∑ l, ‖rgIntegerDisplacement (x l)‖ else 1) *
    jetPositionWeight κ s (Fin.cons 0 x) ≤ _
  simp only [Nat.add_zero, mul_one]
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_assoc]
  apply mul_le_mul _ hW (Real.exp_nonneg _) (by positivity)
  exact (mul_le_of_le_one_left hLoc₀ hS).trans hLoc

end TiltedIsing.Impl.RG
