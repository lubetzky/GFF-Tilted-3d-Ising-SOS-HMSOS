-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMicroscopicShift
public import TiltedIsing.Impl.Transfer.PhysicalPalmSlopeUnconditional
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionConditioning
public import TiltedIsing.Frozen.Defs.TestPairing

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# The Palm reference-height law

The physical reference height and horizontal-face conditioning in
§6.1 [`sec:quantitative-coordinate-change`].  This module records the
conditional law on the frozen integer-height-field carrier and the exact conditioning
identity used when passing finite-vector field observables to Palm conditioning.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- The measurable extension of the Palm reference-height field used to form its pushforward
law. It equals `physicalPalmReferenceHeight` on the entire conditioning carrier; the zero value
outside that carrier is invisible to the restricted measure (§6.1 [`sec:quantitative-coordinate-change`]).
-/
noncomputable def coordinateChangePalmReferenceHeightField
    (M : PlaneHoneycombMatching) : ℤ × ℤ → ℤ := by
  classical
  exact fun z => if M ∈ physicalPalmSection then physicalPalmReferenceHeight M z else 0

private theorem coordinateChangePalmReferenceHeightField_measurable_coordinate
    (z : ℤ × ℤ) :
    Measurable (fun M : PlaneHoneycombMatching =>
      coordinateChangePalmReferenceHeightField M z) := by
  classical
  let S : Set PlaneHoneycombMatching := physicalPalmSection
  have hS : MeasurableSet S := physicalPalmSection_measurable
  have hgraph : Measurable (fun x : {M : PlaneHoneycombMatching // M ∈ S} =>
      coordinateChangePalmReferenceHeightField x.val z) := by
    have hcol := measurable_columnHeight_on_graph_section S
      (fun _ hx => hx.1) (z + (1, 1))
    have heq : (fun x : {M : PlaneHoneycombMatching // M ∈ S} =>
        coordinateChangePalmReferenceHeightField x.val z) =
        fun x => TiltedIsing.columnHeight (matchingSurface x.val) (z + (1, 1)) - 1 := by
      funext x
      simp [coordinateChangePalmReferenceHeightField, physicalPalmReferenceHeight,
        x.property]
    rw [heq]
    exact hcol.sub measurable_const
  have hnotgraph : Measurable (fun x : {M : PlaneHoneycombMatching // M ∈ Sᶜ} =>
      coordinateChangePalmReferenceHeightField x.val z) := by
    have heq : (fun x : {M : PlaneHoneycombMatching // M ∈ Sᶜ} =>
        coordinateChangePalmReferenceHeightField x.val z) = fun _ => (0 : ℤ) := by
      funext x
      have hx : x.val ∉ physicalPalmSection := x.property
      simp [coordinateChangePalmReferenceHeightField, hx]
    rw [heq]
    exact measurable_const
  apply Measurable.of_union_range_cover
    (MeasurableEmbedding.subtype_coe hS)
    (MeasurableEmbedding.subtype_coe hS.compl)
  · intro M hM
    by_cases h : M ∈ S
    · exact Or.inl ⟨⟨M, h⟩, rfl⟩
    · exact Or.inr ⟨⟨M, h⟩, rfl⟩
  · exact hgraph
  · exact hnotgraph

/-- The map into the frozen integer-height-field carrier is measurable coordinatewise.
-/
theorem coordinateChangePalmReferenceHeightField_measurable :
    Measurable coordinateChangePalmReferenceHeightField := by
  apply measurable_pi_iff.mpr
  intro z
  exact coordinateChangePalmReferenceHeightField_measurable_coordinate z

/-- The normalized Palm restriction of the diagonal matching law. This is the source conditional
law before applying either a diagonal finite-vector field observable or the physical reference
height map. -/
noncomputable def coordinateChangePalmMatchingMeasure
    (L : StationaryErgodicLozengeLaw) : Measure PlaneHoneycombMatching :=
  (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ •
    L.measure.restrict physicalPalmSection

/-- Exact conditioning identity for any measurable finite-vector observable of the diagonal
matching. In particular, a finite vector of diagonal field pairings can be used as `Φ`. -/
theorem coordinateChangePalmMatchingFiniteVectorLaw_apply
    (L : StationaryErgodicLozengeLaw) {V : Type*} [MeasurableSpace V]
    (Φ : PlaneHoneycombMatching → V) (hΦ : Measurable Φ)
    (B : Set V) (hB : MeasurableSet B) :
    Measure.map Φ (coordinateChangePalmMatchingMeasure L) B =
      (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ *
        L.measure (physicalPalmSection ∩ Φ ⁻¹' B) := by
  rw [coordinateChangePalmMatchingMeasure,
    Measure.map_smul _ hΦ.aemeasurable, Measure.smul_apply,
    Measure.map_apply hΦ hB,
    Measure.restrict_apply (hΦ hB)]
  simp only [Set.inter_comm, smul_eq_mul]

/-- Source root-event version of the finite-vector conditioning identity. The proper-lift section
and the event `M.val (blackVertex 0) = 2` agree almost surely. -/
theorem coordinateChangePalmMatchingFiniteVectorLaw_eq_conditioned
    (L : StationaryErgodicLozengeLaw) {V : Type*} [MeasurableSpace V]
    (Φ : PlaneHoneycombMatching → V) (hΦ : Measurable Φ)
    (B : Set V) (hB : MeasurableSet B) :
    Measure.map Φ (coordinateChangePalmMatchingMeasure L) B =
      (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ *
        L.measure ({M | M.val (blackVertex 0) = 2} ∩ Φ ⁻¹' B) := by
  have hae := physicalPalmSection_eq_rootEvent_ae L boundedBirkhoffInput_holds
  let Q : Set PlaneHoneycombMatching := Φ ⁻¹' B
  have hsets : physicalPalmSection ∩ Q =ᵐ[L.measure]
      {M | M.val (blackVertex 0) = 2} ∩ Q := by
    filter_upwards [hae] with M hM
    simpa [hM]
  have hmeasure := measure_congr hsets
  calc
    Measure.map Φ (coordinateChangePalmMatchingMeasure L) B =
        (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ *
          L.measure (physicalPalmSection ∩ Q) := by
            simpa [Q] using coordinateChangePalmMatchingFiniteVectorLaw_apply L Φ hΦ B hB
    _ = (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ *
          L.measure ({M | M.val (blackVertex 0) = 2} ∩ Φ ⁻¹' B) := by
            rw [hmeasure]

/-- On the physical Palm carrier, the extension is the actual rooted physical reference height.
-/
theorem coordinateChangePalmReferenceHeightField_eq_reference
    (M : PlaneHoneycombMatching) (hM : M ∈ physicalPalmSection) :
    coordinateChangePalmReferenceHeightField M = physicalPalmReferenceHeight M := by
  classical
  funext z
  simp [coordinateChangePalmReferenceHeightField, hM]

/-- The conditional Palm law of the rooted physical reference-height field, pushed forward to
the exact carrier consumed by frozen `TiltedIsing.testPairing`.
§6.1 [`sec:quantitative-coordinate-change`].
-/
noncomputable def coordinateChangePalmReferenceHeightMeasure
    (L : StationaryErgodicLozengeLaw) : Measure (ℤ × ℤ → ℤ) :=
  (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ •
    Measure.map coordinateChangePalmReferenceHeightField
      (L.measure.restrict physicalPalmSection)

/-- The map-law identity: an event of reference-height fields has Palm probability equal to the
diagonal matching probability of its preimage intersected with the root section, divided by
`ρ₃`. This is the conditional-law identity before applying finite-vector observables.
-/
theorem coordinateChangePalmReferenceHeightMeasure_apply
    (L : StationaryErgodicLozengeLaw)
    (B : Set (ℤ × ℤ → ℤ)) (hB : MeasurableSet B) :
    coordinateChangePalmReferenceHeightMeasure L B =
      (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ *
        L.measure (physicalPalmSection ∩
          coordinateChangePalmReferenceHeightField ⁻¹' B) := by
  rw [coordinateChangePalmReferenceHeightMeasure, Measure.smul_apply,
    Measure.map_apply coordinateChangePalmReferenceHeightField_measurable hB,
    Measure.restrict_apply
      (coordinateChangePalmReferenceHeightField_measurable hB)]
  simp only [Set.inter_comm, smul_eq_mul]

/-- The same conditioning identity for any measurable finite-vector observable of the reference
field. It connects the unconditional mapped field law and its Palm-conditioned mapped law without
assuming convergence of the fields.
-/
theorem coordinateChangePalmFiniteVectorLaw_apply
    (L : StationaryErgodicLozengeLaw) {V : Type*} [MeasurableSpace V]
    (Φ : (ℤ × ℤ → ℤ) → V) (hΦ : Measurable Φ) (B : Set V)
    (hB : MeasurableSet B) :
    Measure.map Φ (coordinateChangePalmReferenceHeightMeasure L) B =
      (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ *
        L.measure (physicalPalmSection ∩
          (Φ ∘ coordinateChangePalmReferenceHeightField) ⁻¹' B) := by
  rw [Measure.map_apply hΦ hB]
  rw [coordinateChangePalmReferenceHeightMeasure_apply L
    (Φ ⁻¹' B) (hΦ hB)]
  congr 1

/-- Source conditioning identity for finite-vector observables of the rooted reference field.
The normalized Palm law is exactly the pushforward of the diagonal law restricted to `A₃(o)`;
the section/event replacement is justified by the internal proper-lift theorem.
-/
theorem coordinateChangePalmFiniteVectorLaw_eq_conditioned
    (L : StationaryErgodicLozengeLaw) {V : Type*} [MeasurableSpace V]
    (Φ : (ℤ × ℤ → ℤ) → V) (hΦ : Measurable Φ) (B : Set V)
    (hB : MeasurableSet B) :
    Measure.map Φ (coordinateChangePalmReferenceHeightMeasure L) B =
      (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ *
        L.measure ({M | M.val (blackVertex 0) = 2} ∩
          (Φ ∘ coordinateChangePalmReferenceHeightField) ⁻¹' B) := by
  have hae := physicalPalmSection_eq_rootEvent_ae L boundedBirkhoffInput_holds
  let Q : Set PlaneHoneycombMatching :=
    (Φ ∘ coordinateChangePalmReferenceHeightField) ⁻¹' B
  have hsets : physicalPalmSection ∩ Q =ᵐ[L.measure]
      {M | M.val (blackVertex 0) = 2} ∩ Q := by
    filter_upwards [hae] with M hM
    simpa [hM]
  have hmeasure := measure_congr hsets
  calc
    Measure.map Φ (coordinateChangePalmReferenceHeightMeasure L) B =
        (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ *
          L.measure (physicalPalmSection ∩ Q) := by
            simpa [Q, Function.comp_def] using
              coordinateChangePalmFiniteVectorLaw_apply L Φ hΦ B hB
    _ = (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ *
          L.measure ({M | M.val (blackVertex 0) = 2} ∩
            (Φ ∘ coordinateChangePalmReferenceHeightField) ⁻¹' B) := by
            rw [hmeasure]

/-- Integral of a test over one physical lattice cell in the frozen pairing convention. -/
noncomputable def coordinateChangePhysicalHeightCellTestIntegral (k : ℕ+)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℤ × ℤ) : ℝ :=
  ∫ u in {u : EuclideanSpace ℝ (Fin 2) |
      (x.1 : ℝ) / ((k : ℕ) : ℝ) ≤ u 0 ∧
      u 0 < ((x.1 : ℝ) + 1) / ((k : ℕ) : ℝ) ∧
      (x.2 : ℝ) / ((k : ℕ) : ℝ) ≤ u 1 ∧
      u 1 < ((x.2 : ℝ) + 1) / ((k : ℕ) : ℝ)}, f u

/-- Cellwise form of the frozen centered pairing for the mapped Palm reference-height law.
The hypothesis is the sitewise affine mean profile; the theorem is the exact linearity step
that converts `testPairing` into the centered physical height on each cell. The later replacement
of this profile by the root slope identity requires Palm re-root stationarity.
-/
theorem coordinateChangePalm_testPairing_cellwise_of_meanProfile
    (L : StationaryErgodicLozengeLaw) (k : ℕ+)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℤ × ℤ → ℤ)
    (θ : Fin 2 → ℝ)
    (hmean : ∀ x : ℤ × ℤ,
      (∫ g, (g x : ℝ) ∂coordinateChangePalmReferenceHeightMeasure L) =
        -(θ 0 * (x.1 : ℝ) + θ 1 * (x.2 : ℝ))) :
    TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k f h =
      ∑' x : ℤ × ℤ,
        ((h x : ℝ) + θ 0 * (x.1 : ℝ) + θ 1 * (x.2 : ℝ)) *
          coordinateChangePhysicalHeightCellTestIntegral k f x := by
  unfold TiltedIsing.testPairing coordinateChangePhysicalHeightCellTestIntegral
  apply tsum_congr
  intro x
  rw [hmean x]
  ring

/-! ### HELPER Statement — Palm finite-vector conditioning

`coordinateChangePalmReferenceHeightMeasure` is the pushforward of the normalized restriction
to the proper physical Palm section under the rooted reference-height field. The field is
measurable and agrees with `physicalPalmReferenceHeight` on the full carrier.

`coordinateChangePalmFiniteVectorLaw_apply` states the exact conditioning identity for any
measurable finite-vector observation. `coordinateChangePalmFiniteVectorLaw_eq_conditioned`
replaces the proper-lift section by the source event `{M | M.val (blackVertex 0) = 2}` almost
surely, using `boundedBirkhoffInput_holds`.

`coordinateChangePalmMatchingMeasure` is the corresponding normalized restriction on the
matching space, before mapping any observable. Its two finite-vector law declarations apply to
the diagonal field observables.

`coordinateChangePalm_testPairing_cellwise_of_meanProfile` identifies frozen `testPairing`
with the cellwise centered physical height if every site has the prescribed mean. It is a
`_of_meanProfile` helper, not the corresponding step of the proof of Proposition 6.6 [`prop:physical-height-transfer`]: the mean profile must still be obtained
from Palm re-root stationarity and the unconditional root slope identity.
-/

end TiltedIsing.Impl.Transfer

end
