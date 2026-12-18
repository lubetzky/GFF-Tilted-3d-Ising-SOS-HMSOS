-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSlope
public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # Finite restored presentations from signed ordinary word sums -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann
open TwoRun TwoRun.PlaneContract

/-- A signed ordinary word sum on full exterior coordinates yields a finite
staged presentation at no greater cost. The retained exterior dimension
bounds the degrees needed in the presentation. -/
theorem stagedOrdinaryNuExt_le_of_fullWordSums
    (w : Window) (H κ : ℝ) (j : ℕ) (a : PreparedCoords w)
    (U : ∀ p : SelectedScalarInputWord, VM p.1.val 0)
    (hFinite : ∀ p, IsFiniteMeasure (U p).variation)
    (hRead : ∀ u, HasSum (fun p =>
      (basis _).coord u (finiteWindowTransferWord w (Prod.fst ∘ p.2)
        (selectedPlaneDirections ∘ p.2) Fin.elim0 (U p))) (a u)) :
    let s := stagedScale j
    let T := packet7InitialRadius w.D / 2 * w.L
    letI : Fact (0 < s * T) :=
      ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
    stagedOrdinaryNuExt w H κ j a ≤
      ∑' p : SelectedScalarInputWord,
        ordinaryJetMass T κ H s s (selectedPlaneDirections ∘ p.2) (U p) := by
  classical
  intro s T
  letI : Fact (0 < s * T) :=
    ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
  let N := 4 * irDim (packet7InitialRadius w.D) w.L
  let words (n : ℕ) : Finset SelectedScalarInputWord :=
    if h : Even n ∧ 0 < n then
      Finset.univ.image (fun d : Fin n → SelectedPlaneLeg => ⟨⟨n, h⟩, d⟩)
    else ∅
  let keys := (Finset.range (N + 1)).biUnion words
  have hKey (p : SelectedScalarInputWord) (hp : p.1.val ≤ N) : p ∈ keys := by
    obtain ⟨⟨n, hn⟩, d⟩ := p
    refine Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hp), ?_⟩
    rw [show words n = _ from dite_eq_left hn]
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
  let t (p : SelectedScalarInputWord) : StagedTerm w :=
    { f := p.1.val
      two_le := by
        have hPos := p.1.property.2
        obtain ⟨k, hk⟩ := p.1.property.1
        omega
      even_f := p.1.property.1
      β := Prod.fst ∘ p.2
      dirs := selectedPlaneDirections ∘ p.2
      kernel := U p
      coeff := 1
      dirs_len := fun i => selectedPlaneDirections_length_le_two (p.2 i)
      finite_variation := hFinite p }
  have hValue (u) (p : SelectedScalarInputWord) :
      (t p).ordinaryValue u = (basis _).coord u (finiteWindowTransferWord w (Prod.fst ∘ p.2)
        (selectedPlaneDirections ∘ p.2) Fin.elim0 (U p)) := by
    simp only [t, StagedTerm.ordinaryValue, one_mul]
  have hPresent : stagedOrdinaryListValue (keys.toList.map t) = a := by
    funext u
    rw [stagedOrdinaryListValue, List.map_map, Finset.sum_map_toList, Finset.sum_apply]
    let test (p : SelectedScalarInputWord) := (t p).ordinaryValue u
    have hOff (p : SelectedScalarInputWord) (hp : p ∉ keys) : test p = 0 := by
      rw [show test p = _ from hValue u p]
      apply finiteWindowTransferWord_coord_eq_zero_of_card_ne
      intro hcard
      exact hp (hKey p (hcard ▸ (u.card_le_univ.trans_eq (Fintype.card_fin N))))
    have hSum : HasSum test (∑ p ∈ keys, test p) := hasSum_sum_of_ne_finset_zero hOff
    exact hSum.unique (by simpa only [test, hValue] using hRead u)
  have hWeight (p : SelectedScalarInputWord) :
      ‖(t p).coeff‖ₑ * stagedOrdinaryMass w H κ j (t p).dirs (t p).kernel =
        ordinaryJetMass T κ H s s (selectedPlaneDirections ∘ p.2) (U p) := by
    change ‖(1 : ℂ)‖ₑ * stagedOrdinaryMass w H κ j (selectedPlaneDirections ∘ p.2) (U p) = _
    rw [enorm_one, one_mul]
    exact stagedOrdinaryMass_eq_ordinaryJetMass w H κ j _ _
  refine (stagedOrdinaryNuExt_le w H κ j _ hPresent).trans ?_
  rw [List.map_map, Finset.sum_map_toList]
  exact (Finset.sum_congr rfl (fun p _ => hWeight p)).trans_le (ENNReal.sum_le_tsum keys)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
