-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementSpinLimit
public import TiltedIsing.Impl.Transfer.InterfaceSortingAfterReconstruction

/-! # The two lower graph fields on the physical limit

The tight displacement tests of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] first give graph
columns at the reference-rooted origin. Physical stationarity
transfers this assertion to all columns, simultaneously.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Tetris
open scoped ENNReal

/-- Graph columns at the origin, together with physical stationarity,
give full graph configurations for the sorting and middle fields. -/
theorem interfaceSortingLowerGraphs_of_stationary_origin
    (μ : Measure InterfacePhysicalHistory)
    (hstat : ∀ v, MeasurePreserving (interfacePhysicalHistoryShift v) μ μ)
    (hOrigin : ∀ᵐ h ∂μ, ∃ S H : ℤ,
      (∀ k : ℤ, h.sorting (0, 0, k) = decide (k < S)) ∧
        (∀ k : ℤ, h.middle (0, 0, k) = decide (k < H))) :
    ∀ᵐ h ∂μ, IsGraphConfiguration h.sorting ∧ IsGraphConfiguration h.middle := by
  have hall : ∀ᵐ h ∂μ, ∀ v, ∃ S H : ℤ,
      (∀ k : ℤ, (interfacePhysicalHistoryShift v h).sorting (0, 0, k) = decide (k < S)) ∧
        (∀ k : ℤ, (interfacePhysicalHistoryShift v h).middle (0, 0, k) = decide (k < H)) :=
    ae_all_iff.mpr fun v => (hstat v).quasiMeasurePreserving.ae hOrigin
  filter_upwards [hall] with h hv
  have htranslate (σ : Cube → Bool) (v : ℤ × ℤ) (a k : ℤ)
      (ha : ∀ z : ℤ, σ (v.1, v.2, z + k) = decide (z < a)) :
      ∀ z : ℤ, σ (v.1, v.2, z) = decide (z < a + k) := by
    intro z
    have hz := ha (z - k)
    rw [sub_add_cancel] at hz
    rw [hz]
    simp only [sub_lt_iff_lt_add]
  have hheight (σ : Cube → Bool) (v : ℤ × ℤ) (a : ℤ)
      (ha : ∀ z : ℤ, σ (v.1, v.2, z) = decide (z < a)) :
      TiltedIsing.columnHeight σ v = a := by
    rw [← charge_column_eq_columnHeight]
    have he : (fun z : ℤ => σ (v.1, v.2, z)) = fun z => decide (z < a) := funext ha
    change charge (fun z : ℤ => σ (v.1, v.2, z)) = a
    rw [he, charge_graphColumn]
  constructor
  · intro v z
    obtain ⟨S, H, hS, _⟩ := hv v
    let k := TiltedIsing.columnHeight h.reference v
    have hs : ∀ i : ℤ, h.sorting (v.1, v.2, i + k) = decide (i < S) := by
      simpa [k, interfacePhysicalHistoryShift, interfaceHistoryRerootField,
        interfaceHistoryTranslateField] using hS
    have hcol := htranslate h.sorting v S k hs
    rw [hheight h.sorting v (S + k) hcol]
    exact hcol z
  · intro v z
    obtain ⟨S, H, _, hH⟩ := hv v
    let k := TiltedIsing.columnHeight h.reference v
    have hs : ∀ i : ℤ, h.middle (v.1, v.2, i + k) = decide (i < H) := by
      simpa [k, interfacePhysicalHistoryShift, interfaceHistoryRerootField,
        interfaceHistoryTranslateField] using hH
    have hcol := htranslate h.middle v H k hs
    rw [hheight h.middle v (H + k) hcol]
    exact hcol z

/-- The lower graph fields of the sorting inputs follow from the tight
finite-volume displacement bound and physical stationarity of the limit. -/
theorem interfaceSortingLowerGraphs_of_tight_displacements
    (Q : ℕ+ → Measure InterfacePhysicalHistory) (μ : Measure InterfacePhysicalHistory)
    (hloc : InterfacePhysicalHistoryConvergesLocally Q μ)
    (hGraph : ∀ᶠ n : ℕ+ in atTop, ∀ᵐ h ∂(Q n), InterfacePhysicalLowerGraphs h)
    (hRoot : ∀ᶠ n : ℕ+ in atTop, ∀ᵐ h ∂(Q n), interfacePhysicalHistoryHeight 2 h 0 = 0)
    (b : ℕ → ℝ≥0∞) (hb : Tendsto b atTop (𝓝 0))
    (htail : ∀ r : ℕ, 1 ≤ r →
      ∀ᶠ n : ℕ+ in atTop, Q n (interfacePhysicalDisplacementEvent r) ≤ b r)
    (hstat : ∀ v, MeasurePreserving (interfacePhysicalHistoryShift v) μ μ) :
    ∀ᵐ h ∂μ, IsGraphConfiguration h.sorting ∧ IsGraphConfiguration h.middle :=
  interfaceSortingLowerGraphs_of_stationary_origin μ hstat
    (interfaceOriginLowerGraphs_of_tight_displacements Q μ hloc hGraph hRoot b hb htail)

end TiltedIsing.Impl.Transfer
end
