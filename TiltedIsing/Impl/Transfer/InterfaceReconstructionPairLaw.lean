-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePhysicalReconstructionCore
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferCoupling
import Mathlib.Tactic

/-! # The common-lift pair as a factor of the physical history -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge

private theorem graphConfiguration_of_heightRepresentation (σ : Cube → Bool)
    (a : HexCoord → ℤ) (ha : ∀ z k, σ (z.1, z.2, k) = decide (k < a z)) :
    IsGraphConfiguration σ := by
  intro z k
  have he := congrArg charge (funext (ha z))
  rw [charge_graphColumn] at he
  change charge (fiber 2 σ (z.1, z.2, 0)) = a z at he
  rw [charge_column_eq_columnHeight] at he
  rw [he]
  exact ha z k

/-- A common vertical and horizontal translation preserves each graph column. -/
theorem graphConfiguration_interfaceTransport_iff (v : HexCoord) (a : ℤ)
    (σ : Cube → Bool) :
    IsGraphConfiguration (interfaceHistoryRerootField a (interfaceHistoryTranslateField v σ)) ↔
      IsGraphConfiguration σ := by
  constructor
  · intro hg
    refine graphConfiguration_of_heightRepresentation σ (fun z =>
      TiltedIsing.columnHeight (interfaceHistoryRerootField a
        (interfaceHistoryTranslateField v σ)) (z - v) + a) ?_
    intro z k
    have h := hg (z - v) (k - a)
    have hz : z - v + v = z := sub_add_cancel _ _
    change σ (((z - v) + v).1, ((z - v) + v).2, k - a + a) = _ at h
    rw [hz, sub_add_cancel] at h
    simpa only [sub_lt_iff_lt_add] using h
  · intro hg
    refine graphConfiguration_of_heightRepresentation _ (fun z =>
      TiltedIsing.columnHeight σ (z + v) - a) ?_
    intro z k
    change σ ((z + v).1, (z + v).2, k + a) = _
    simpa only [lt_sub_iff_add_lt] using hg (z + v) (k + a)

/-- The reference and final heights read in the common physical lift. -/
noncomputable def interfaceHistoryHeightPair (h : InterfacePhysicalHistory) :
    (HexCoord → ℤ) × (HexCoord → ℤ) :=
  (interfacePhysicalHistoryHeight 2 h, interfacePhysicalHistoryHeight 0 h)

theorem measurable_interfaceHistoryHeightPair : Measurable interfaceHistoryHeightPair :=
  (measurable_interfacePhysicalHistoryHeight 2).prodMk
    (measurable_interfacePhysicalHistoryHeight 0)

private theorem interfaceGraphHeightPair_shift (v : HexCoord) (h : InterfacePhysicalHistory)
    (hg : InterfacePhysicalLowerGraphs h) :
    interfaceHistoryHeightPair (interfacePhysicalHistoryShift v h) =
      hmsosPhysicalPairShift v (interfaceHistoryHeightPair h) := by
  have column (σ : Cube → Bool) (hs : IsGraphConfiguration σ) (z : HexCoord) :
      TiltedIsing.columnHeight (interfaceHistoryRerootField (TiltedIsing.columnHeight h.reference v)
        (interfaceHistoryTranslateField v σ)) z =
      TiltedIsing.columnHeight σ (z + v) - TiltedIsing.columnHeight h.reference v := by
    rw [← charge_column_eq_columnHeight]
    change charge (fun k : ℤ => interfaceHistoryRerootField (TiltedIsing.columnHeight h.reference v)
      (interfaceHistoryTranslateField v σ) (z.1, z.2, k)) = _
    rw [show (fun k : ℤ => interfaceHistoryRerootField (TiltedIsing.columnHeight h.reference v)
        (interfaceHistoryTranslateField v σ) (z.1, z.2, k)) =
        (fun k : ℤ => decide (k < TiltedIsing.columnHeight σ (z + v) -
          TiltedIsing.columnHeight h.reference v)) from funext (fun k => by
      change σ ((z + v).1, (z + v).2, k + TiltedIsing.columnHeight h.reference v) = _
      simpa only [lt_sub_iff_add_lt] using
        hs (z + v) (k + TiltedIsing.columnHeight h.reference v))]
    exact charge_graphColumn _
  exact Prod.ext (funext (column _ hg.2.2)) (funext (column _ hg.1))

/--
Statement (Lemma 6.15 [`lem:physical-reconstruction`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
For a stationary ergodic physical history law supported on lower graphs,
its pushforward by the common-lift `(φ,S)` height pair is invariant
under all common rerootings, and its invariant events have probability
zero or one.
-/
theorem interfacePhysicalHeightPair_of_graphHistory
    (μ : ProbabilityMeasure InterfacePhysicalHistory)
    (hμ : InterfacePhysicalHistoryStationaryErgodic μ)
    (hGraphs : ∀ᵐ h ∂(μ : Measure _), InterfacePhysicalLowerGraphs h) :
    let Q := (μ : Measure _).map interfaceHistoryHeightPair
    (∀ v, MeasurePreserving (hmsosPhysicalPairShift v) Q Q) ∧
      (∀ E, MeasurableSet E → (∀ v, hmsosPhysicalPairShift v ⁻¹' E = E) →
        Q E = 0 ∨ Q Eᶜ = 0) := by
  classical
  let F := interfaceHistoryHeightPair
  let G : Set InterfacePhysicalHistory := {h | InterfacePhysicalLowerGraphs h}
  let F' := fun h => if h ∈ G then F h else 0
  have hm : Measurable F' := measurable_interfaceHistoryHeightPair.ite
    measurableSet_interfacePhysicalLowerGraphs measurable_const
  have ha : F' =ᵐ[(μ : Measure _)] F := hGraphs.mono fun _ hh => if_pos hh
  have hcov (v : HexCoord) :
      hmsosPhysicalPairShift v ∘ F' = F' ∘ interfacePhysicalHistoryShift v := by
    funext h
    have hg : interfacePhysicalHistoryShift v h ∈ G ↔ h ∈ G := by
      change IsGraphConfiguration (interfaceHistoryRerootField _ (interfaceHistoryTranslateField v h.sorting)) ∧
        IsGraphConfiguration (interfaceHistoryRerootField _ (interfaceHistoryTranslateField v h.middle)) ∧
        IsGraphConfiguration (interfaceHistoryRerootField _ (interfaceHistoryTranslateField v h.reference)) ↔
        IsGraphConfiguration h.sorting ∧ IsGraphConfiguration h.middle ∧ IsGraphConfiguration h.reference
      simp only [graphConfiguration_interfaceTransport_iff]
    by_cases hh : h ∈ G
    · simpa only [Function.comp_apply, F', if_pos hh, if_pos (hg.mpr hh)] using
        (interfaceGraphHeightPair_shift v h hh).symm
    · simp only [Function.comp_apply, F', if_neg hh, if_neg (mt hg.mp hh)]
      apply Prod.ext <;> funext z <;> simp [hmsosPhysicalPairShift]
  dsimp only
  change (∀ v, MeasurePreserving (hmsosPhysicalPairShift v) ((μ : Measure _).map F)
    ((μ : Measure _).map F)) ∧ _
  rw [← Measure.map_congr ha]
  constructor
  · intro v
    have hs := (hmsosPhysicalPairShift_continuous v).measurable
    refine ⟨hs, ?_⟩
    rw [Measure.map_map hs hm, hcov v, ← Measure.map_map hm (hμ.1 v).measurable, (hμ.1 v).map_eq]
  · intro E hE hInv
    rw [Measure.map_apply hm hE, Measure.map_apply hm hE.compl, Set.preimage_compl]
    have hInv' (v : HexCoord) : interfacePhysicalHistoryShift v ⁻¹' (F' ⁻¹' E) = F' ⁻¹' E := by
      change (F' ∘ interfacePhysicalHistoryShift v) ⁻¹' E = _
      rw [← hcov v, Set.preimage_comp, hInv v]
    rcases hμ.2 _ (hm hE) hInv' with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [measure_compl (hm hE) (by simp), h]; simp)

end TiltedIsing.Impl.Transfer
end
