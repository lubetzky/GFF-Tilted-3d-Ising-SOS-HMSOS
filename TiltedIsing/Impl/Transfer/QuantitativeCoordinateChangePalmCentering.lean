-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmRerootLaw
public import TiltedIsing.Impl.Transfer.PhysicalPalmSlopeUnconditional

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic

/-!
# Mean profile of the Palm reference height

Reroot invariance and the physical Palm slope identity determine the mean of the rooted height
at every physical lattice site. This is the centering bridge used in the proof of Proposition 6.6 [`prop:physical-height-transfer`],
§6.1 [`sec:quantitative-coordinate-change`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge

private abbrev CoordinateChangePalmSubtype := CoordinateChangePalmMatching

private theorem coordinateChangeIntegrableLatticeField_of_steps
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → HexCoord → ℝ)
    (hzero : Integrable (fun x => F x (0, 0)) μ)
    (heast : ∀ z, Integrable (fun x => F x (z + (1, 0)) - F x z) μ)
    (hnorth : ∀ z, Integrable (fun x => F x (z + (0, 1)) - F x z) μ)
    (z : HexCoord) : Integrable (fun x => F x z) μ := by
  have hrow (n : ℤ) : Integrable (fun x => F x (n, 0)) μ := by
    induction n using Int.induction_on with
    | zero => simpa using hzero
    | succ n hn =>
        have hstep := heast (n, 0)
        have hfun : (fun x => F x (n + 1, 0)) =
            fun x => F x (n, 0) + (F x (n + 1, 0) - F x (n, 0)) := by
          funext x
          ring
        rw [hfun]
        exact hn.add hstep
    | pred n hn =>
        have hstep := heast (-n - 1, 0)
        have hstep' : Integrable (fun x => F x (-n, 0) - F x (-n - 1, 0)) μ := by
          simpa using hstep
        have hfun : (fun x => F x (-n - 1, 0)) =
            fun x => F x (-n, 0) - (F x (-n, 0) - F x (-n - 1, 0)) := by
          funext x
          ring
        rw [hfun]
        exact hn.sub hstep'
  rcases z with ⟨z₁, z₂⟩
  have hcolumn (n : ℤ) : Integrable (fun x => F x (z₁, n)) μ := by
    induction n using Int.induction_on with
    | zero => simpa using hrow z₁
    | succ n hn =>
        have hstep := hnorth (z₁, n)
        have hstep' : Integrable (fun x => F x (z₁, n + 1) - F x (z₁, n)) μ := by
          simpa using hstep
        have hfun : (fun x => F x (z₁, n + 1)) =
            fun x => F x (z₁, n) + (F x (z₁, n + 1) - F x (z₁, n)) := by
          funext x
          ring
        rw [hfun]
        exact hn.add hstep'
    | pred n hn =>
        have hstep := hnorth (z₁, -n - 1)
        have hstep' : Integrable (fun x => F x (z₁, -n) - F x (z₁, -n - 1)) μ := by
          simpa using hstep
        have hfun : (fun x => F x (z₁, -n - 1)) =
            fun x => F x (z₁, -n) - (F x (z₁, -n) - F x (z₁, -n - 1)) := by
          funext x
          ring
        rw [hfun]
        exact hn.sub hstep'
  exact hcolumn z₂

private noncomputable def coordinateChangePalmHeightValue
    (x : CoordinateChangePalmSubtype) (z : HexCoord) : ℝ :=
  (physicalPalmReferenceHeight x.val z : ℝ)

private theorem coordinateChangePalmSlopeIncrement_eq_heightStep
    (x : CoordinateChangePalmSubtype) (i : Fin 2) :
    physicalPalmSlopeIncrement x.val i =
      coordinateChangePalmHeightValue x (physicalSlopeBaseStep i) -
        coordinateChangePalmHeightValue x (0, 0) := by
  have hzero := physicalPalmReferenceHeight_zero x.val x.property.1 x.property.2
  have hmono := physicalSlopeHeight_antitone x.val x.property.1 i (1, 1)
  have hrootheight :
      TiltedIsing.columnHeight (matchingSurface x.val) (1, 1) = 1 := by
    have hanchor := physicalHorizontalAnchor_root x.val x.property.1 x.property.2
    dsimp [physicalHorizontalAnchor] at hanchor
    have hfirst := congrArg Prod.fst hanchor
    change 1 - TiltedIsing.columnHeight (matchingSurface x.val) (1, 1) = 0 at hfirst
    omega
  have hbase : (1, 1) + physicalSlopeBaseStep i =
      physicalSlopeBaseStep i + (1, 1) := by ext <;> simp [add_comm]
  rw [hbase] at hmono
  have hnonneg : 0 ≤ physicalPalmReferenceHeight x.val (0, 0) -
      physicalPalmReferenceHeight x.val (physicalSlopeBaseStep i) := by
    rw [hzero]
    change 0 ≤ 0 -
      (TiltedIsing.columnHeight (matchingSurface x.val)
        (physicalSlopeBaseStep i + (1, 1)) - 1)
    rw [hrootheight] at hmono
    omega
  have hcast : (physicalSlopeRootDropNat x.val i : ℤ) =
      physicalPalmReferenceHeight x.val (0, 0) -
        physicalPalmReferenceHeight x.val (physicalSlopeBaseStep i) := by
    simp [physicalSlopeRootDropNat, Int.toNat_of_nonneg hnonneg]
  have hcastReal : (physicalSlopeRootDropNat x.val i : ℝ) =
      ((physicalPalmReferenceHeight x.val (0, 0) -
        physicalPalmReferenceHeight x.val (physicalSlopeBaseStep i) : ℤ) : ℝ) := by
    exact_mod_cast hcast
  rw [physicalPalmSlopeIncrement_eq_negRootDrop x.val x.property i, hcastReal]
  simp [coordinateChangePalmHeightValue, hzero]

private theorem coordinateChangePalmSlope_rootIntegrable
    (L : StationaryErgodicLozengeLaw) (i : Fin 2) :
    Integrable (fun x : CoordinateChangePalmSubtype =>
      coordinateChangePalmHeightValue x (physicalSlopeBaseStep i) -
        coordinateChangePalmHeightValue x (0, 0))
      (coordinateChangePalmSubtypeMeasure L) := by
  have hambient := (physical_reconstruction_transport_slopes_unconditional L i).1
  have hsubtype : Integrable (fun x : CoordinateChangePalmSubtype =>
      physicalPalmSlopeIncrement x.val i) (coordinateChangePalmSubtypeMeasure L) := by
    have hiff := integrableOn_iff_comap_subtypeVal
      (μ := L.measure) (s := physicalPalmSection)
      (f := fun M => physicalPalmSlopeIncrement M i) physicalPalmSection_measurable
    exact hiff.mp hambient
  apply hsubtype.congr
  filter_upwards with x
  exact coordinateChangePalmSlopeIncrement_eq_heightStep x i

private theorem coordinateChangePalmHeightStep_integrable
    (L : StationaryErgodicLozengeLaw) (i : Fin 2) (v : HexCoord) :
    Integrable (fun x : CoordinateChangePalmSubtype =>
      coordinateChangePalmHeightValue x (v + physicalSlopeBaseStep i) -
        coordinateChangePalmHeightValue x v)
      (coordinateChangePalmSubtypeMeasure L) := by
  have hroot := coordinateChangePalmSlope_rootIntegrable L i
  have hcomp : Integrable
      ((fun x : CoordinateChangePalmSubtype =>
        coordinateChangePalmHeightValue x (physicalSlopeBaseStep i) -
          coordinateChangePalmHeightValue x (0, 0)) ∘ physicalPalmRerootAction v)
      (coordinateChangePalmSubtypeMeasure L) :=
    (coordinateChangePalmReroot_measurePreserving L v).integrable_comp_emb
      (physicalPalmRerootAction v).measurableEmbedding |>.mpr hroot
  have hpoint : (fun x : CoordinateChangePalmSubtype =>
      coordinateChangePalmHeightValue x (v + physicalSlopeBaseStep i) -
        coordinateChangePalmHeightValue x v) =
      (fun x => (fun y : CoordinateChangePalmSubtype =>
        coordinateChangePalmHeightValue y (physicalSlopeBaseStep i) -
          coordinateChangePalmHeightValue y (0, 0))
          (physicalPalmRerootAction v x)) := by
    funext x
    simp only [Function.comp_apply, coordinateChangePalmHeightValue,
      physicalPalmRerootAction_apply_val]
    rw [physicalPalmReferenceHeight_reroot_cocycle x.val v
      (physicalSlopeBaseStep i) x.property]
    rw [physicalPalmReferenceHeight_reroot_cocycle x.val v (0, 0) x.property]
    have hcomm : physicalSlopeBaseStep i + v = v + physicalSlopeBaseStep i := by
      ext <;> simp [add_comm]
    rw [hcomm]
    have hzero : (0, 0) + v = v := by ext <;> simp
    rw [hzero]
    push_cast
    ring
  exact hcomp.congr (Filter.Eventually.of_forall fun x => (congrFun hpoint x).symm)

private theorem coordinateChangePalmHeightValue_integrable
    (L : StationaryErgodicLozengeLaw) (z : HexCoord) :
    Integrable (fun x : CoordinateChangePalmSubtype =>
      coordinateChangePalmHeightValue x z) (coordinateChangePalmSubtypeMeasure L) := by
  let μ := coordinateChangePalmSubtypeMeasure L
  have hzero : Integrable (fun x : CoordinateChangePalmSubtype =>
      coordinateChangePalmHeightValue x (0, 0)) μ := by
    have hfun : (fun x : CoordinateChangePalmSubtype =>
        coordinateChangePalmHeightValue x (0, 0)) = fun _ => 0 := by
      funext x
      change (physicalPalmReferenceHeight x.val (0, 0) : ℝ) = 0
      exact_mod_cast physicalPalmReferenceHeight_zero x.val x.property.1 x.property.2
    rw [hfun]
    simpa using (integrable_zero (μ := μ) :
      Integrable (0 : CoordinateChangePalmSubtype → ℝ) μ)
  have heast (w : HexCoord) : Integrable (fun x : CoordinateChangePalmSubtype =>
      coordinateChangePalmHeightValue x (w + (1, 0)) -
        coordinateChangePalmHeightValue x w) μ := by
    have h := coordinateChangePalmHeightStep_integrable L 0 w
    simpa [physicalSlopeBaseStep_zero, μ] using h
  have hnorth (w : HexCoord) : Integrable (fun x : CoordinateChangePalmSubtype =>
      coordinateChangePalmHeightValue x (w + (0, 1)) -
        coordinateChangePalmHeightValue x w) μ := by
    have h := coordinateChangePalmHeightStep_integrable L 1 w
    simpa [physicalSlopeBaseStep_one, μ] using h
  exact coordinateChangeIntegrableLatticeField_of_steps μ
    coordinateChangePalmHeightValue hzero heast hnorth z

/-- The raw Palm reference-height mean is additive under the physical lattice group action. -/
private theorem coordinateChangePalmReferenceHeightRawMean_add
    (L : StationaryErgodicLozengeLaw) (z v : HexCoord) :
    (∫ x, coordinateChangePalmHeightValue x (z + v)
        ∂coordinateChangePalmSubtypeMeasure L) =
      (∫ x, coordinateChangePalmHeightValue x z
        ∂coordinateChangePalmSubtypeMeasure L) +
      (∫ x, coordinateChangePalmHeightValue x v
        ∂coordinateChangePalmSubtypeMeasure L) := by
  have hmp := coordinateChangePalmReroot_measurePreserving L v
  have hz := coordinateChangePalmHeightValue_integrable L z
  have hv := coordinateChangePalmHeightValue_integrable L v
  have hzv := coordinateChangePalmHeightValue_integrable L (z + v)
  have hcompose := hmp.integral_comp'
    (fun x => coordinateChangePalmHeightValue x z)
  have hcocycle (x : CoordinateChangePalmSubtype) :
      coordinateChangePalmHeightValue (physicalPalmRerootAction v x) z =
        coordinateChangePalmHeightValue x (z + v) -
          coordinateChangePalmHeightValue x v := by
    change (physicalPalmReferenceHeight
        (physicalRerootMatching x.val v) z : ℝ) =
      (physicalPalmReferenceHeight x.val (z + v) : ℝ) -
        (physicalPalmReferenceHeight x.val v : ℝ)
    exact_mod_cast (physicalPalmReferenceHeight_reroot_cocycle x.val v z x.property)
  have hdiff :
      (∫ x, coordinateChangePalmHeightValue x z
        ∂coordinateChangePalmSubtypeMeasure L) =
      (∫ x, coordinateChangePalmHeightValue x (z + v)
        ∂coordinateChangePalmSubtypeMeasure L) -
      (∫ x, coordinateChangePalmHeightValue x v
        ∂coordinateChangePalmSubtypeMeasure L) := by
    calc
      (∫ x, coordinateChangePalmHeightValue x z
          ∂coordinateChangePalmSubtypeMeasure L) =
          ∫ x, coordinateChangePalmHeightValue (physicalPalmRerootAction v x) z
            ∂coordinateChangePalmSubtypeMeasure L := hcompose.symm
      _ = ∫ x, (coordinateChangePalmHeightValue x (z + v) -
          coordinateChangePalmHeightValue x v) ∂coordinateChangePalmSubtypeMeasure L := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hcocycle
      _ = (∫ x, coordinateChangePalmHeightValue x (z + v)
          ∂coordinateChangePalmSubtypeMeasure L) -
        ∫ x, coordinateChangePalmHeightValue x v ∂coordinateChangePalmSubtypeMeasure L :=
          integral_sub hzv hv
  linarith

private theorem coordinateChangePalmReferenceHeightRawMean_unit
    (L : StationaryErgodicLozengeLaw) (i : Fin 2) :
    (∫ x, coordinateChangePalmHeightValue x (physicalSlopeBaseStep i)
      ∂coordinateChangePalmSubtypeMeasure L) =
      -lozengeOrientationDensity L (physicalSlopeNormal i) := by
  have hzeroAt (x : CoordinateChangePalmSubtype) :
      coordinateChangePalmHeightValue x (0, 0) = 0 := by
    change (physicalPalmReferenceHeight x.val (0, 0) : ℝ) = 0
    exact_mod_cast physicalPalmReferenceHeight_zero x.val x.property.1 x.property.2
  have hsectionIntegral :
      (∫ x, coordinateChangePalmHeightValue x (physicalSlopeBaseStep i) -
        coordinateChangePalmHeightValue x (0, 0)
        ∂coordinateChangePalmSubtypeMeasure L) =
      ∫ M in physicalPalmSection, physicalPalmSlopeIncrement M i ∂L.measure := by
    calc
      _ = ∫ x, physicalPalmSlopeIncrement x.val i
          ∂coordinateChangePalmSubtypeMeasure L := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x =>
              (coordinateChangePalmSlopeIncrement_eq_heightStep x i).symm
      _ = ∫ M in physicalPalmSection, physicalPalmSlopeIncrement M i ∂L.measure :=
        integral_subtype_comap physicalPalmSection_measurable
          (fun M => physicalPalmSlopeIncrement M i)
  have hmean :
      (∫ x, coordinateChangePalmHeightValue x (physicalSlopeBaseStep i)
        ∂coordinateChangePalmSubtypeMeasure L) =
        ∫ x, coordinateChangePalmHeightValue x (physicalSlopeBaseStep i) -
          coordinateChangePalmHeightValue x (0, 0)
          ∂coordinateChangePalmSubtypeMeasure L := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change coordinateChangePalmHeightValue x (physicalSlopeBaseStep i) =
        coordinateChangePalmHeightValue x (physicalSlopeBaseStep i) -
          coordinateChangePalmHeightValue x (0, 0)
      rw [hzeroAt x]
      ring
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  have hsection := physicalPalmSection_measure_eq_orientationDensity L
    boundedBirkhoffInput_holds
  have hslope := (physical_reconstruction_transport_slopes_unconditional L i).2
  rw [physicalPalmExpectedSlope, hsection] at hslope
  have hslope' :
      (∫ x, coordinateChangePalmHeightValue x (physicalSlopeBaseStep i) -
        coordinateChangePalmHeightValue x (0, 0)
        ∂coordinateChangePalmSubtypeMeasure L) / lozengeOrientationDensity L 2 =
      -(lozengeOrientationDensity L (physicalSlopeNormal i) /
        lozengeOrientationDensity L 2) := by
    calc
      _ = (∫ M in physicalPalmSection, physicalPalmSlopeIncrement M i ∂L.measure) /
          lozengeOrientationDensity L 2 := congrArg
            (fun y : ℝ => y / lozengeOrientationDensity L 2) hsectionIntegral
      _ = -(lozengeOrientationDensity L (physicalSlopeNormal i) /
          lozengeOrientationDensity L 2) := hslope
  have hslope'' :
      (∫ x, coordinateChangePalmHeightValue x (physicalSlopeBaseStep i)
        ∂coordinateChangePalmSubtypeMeasure L) / lozengeOrientationDensity L 2 =
      -(lozengeOrientationDensity L (physicalSlopeNormal i) /
        lozengeOrientationDensity L 2) := by
    rw [hmean]
    exact hslope'
  calc
    (∫ x, coordinateChangePalmHeightValue x (physicalSlopeBaseStep i)
        ∂coordinateChangePalmSubtypeMeasure L) =
        ((∫ x, coordinateChangePalmHeightValue x (physicalSlopeBaseStep i)
            ∂coordinateChangePalmSubtypeMeasure L) / lozengeOrientationDensity L 2) *
          lozengeOrientationDensity L 2 := by field_simp [hρ.ne']
    _ = (-(lozengeOrientationDensity L (physicalSlopeNormal i) /
          lozengeOrientationDensity L 2)) * lozengeOrientationDensity L 2 :=
        congrArg (fun y : ℝ => y * lozengeOrientationDensity L 2) hslope''
    _ = -lozengeOrientationDensity L (physicalSlopeNormal i) := by
        field_simp [hρ.ne']

private theorem coordinateChangePalmReferenceHeightRawMean_linear
    (L : StationaryErgodicLozengeLaw) (z : HexCoord) :
    (∫ x, coordinateChangePalmHeightValue x z
      ∂coordinateChangePalmSubtypeMeasure L) =
      -(lozengeOrientationDensity L 0 * (z.1 : ℝ) +
        lozengeOrientationDensity L 1 * (z.2 : ℝ)) := by
  let m : HexCoord → ℝ := fun w =>
    ∫ x, coordinateChangePalmHeightValue x w ∂coordinateChangePalmSubtypeMeasure L
  have hadd (w q : HexCoord) : m (w + q) = m w + m q := by
    simpa [m] using coordinateChangePalmReferenceHeightRawMean_add L w q
  have hzero : m (0, 0) = 0 := by
    dsimp [m]
    calc
      _ = ∫ _ : CoordinateChangePalmMatching, (0 : ℝ)
          ∂coordinateChangePalmSubtypeMeasure L := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by
              change coordinateChangePalmHeightValue x (0, 0) = 0
              change (physicalPalmReferenceHeight x.val (0, 0) : ℝ) = 0
              exact_mod_cast physicalPalmReferenceHeight_zero x.val x.property.1 x.property.2
      _ = 0 := by
        simpa using (integral_zero
          (μ := coordinateChangePalmSubtypeMeasure L) :
            ∫ _ : CoordinateChangePalmMatching, (0 : ℝ) = 0)
  have hunit0 : m (1, 0) = -lozengeOrientationDensity L 0 := by
    simpa [m, physicalSlopeBaseStep_zero, physicalSlopeNormal_zero] using
      coordinateChangePalmReferenceHeightRawMean_unit L (0 : Fin 2)
  have hunit1 : m (0, 1) = -lozengeOrientationDensity L 1 := by
    simpa [m, physicalSlopeBaseStep_one, physicalSlopeNormal_one] using
      coordinateChangePalmReferenceHeightRawMean_unit L (1 : Fin 2)
  have hfirst (n : ℤ) : m (n, 0) = (n : ℝ) * m (1, 0) := by
    induction n using Int.induction_on with
    | zero => simpa using hzero
    | succ n hn =>
        have hrec : m (n + 1, 0) = m (n, 0) + m (1, 0) := by
          have h := hadd (n, 0) (1, 0)
          simpa using h
        rw [hrec, hn]
        push_cast
        ring
    | pred n hn =>
        have hrec : m (-n, 0) = m (-n - 1, 0) + m (1, 0) := by
          have h := hadd (-n - 1, 0) (1, 0)
          simpa using h
        have hprev : m (-n - 1, 0) = m (-n, 0) - m (1, 0) := by linarith
        rw [hprev, hn]
        push_cast
        ring
  have hsecond (n : ℤ) : m (0, n) = (n : ℝ) * m (0, 1) := by
    induction n using Int.induction_on with
    | zero => simpa using hzero
    | succ n hn =>
        have hrec : m (0, n + 1) = m (0, n) + m (0, 1) := by
          have h := hadd (0, n) (0, 1)
          simpa using h
        rw [hrec, hn]
        push_cast
        ring
    | pred n hn =>
        have hrec : m (0, -n) = m (0, -n - 1) + m (0, 1) := by
          have h := hadd (0, -n - 1) (0, 1)
          simpa using h
        have hprev : m (0, -n - 1) = m (0, -n) - m (0, 1) := by linarith
        rw [hprev, hn]
        push_cast
        ring
  rcases z with ⟨z₁, z₂⟩
  have hsplit : (z₁, z₂) = (z₁, 0) + (0, z₂) := by ext <;> simp
  change m (z₁, z₂) = -(lozengeOrientationDensity L 0 * (z₁ : ℝ) +
    lozengeOrientationDensity L 1 * (z₂ : ℝ))
  calc
    m (z₁, z₂) = m ((z₁, 0) + (0, z₂)) := by rw [← hsplit]
    _ = m (z₁, 0) + m (0, z₂) := hadd (z₁, 0) (0, z₂)
    _ = -(lozengeOrientationDensity L 0 * (z₁ : ℝ) +
        lozengeOrientationDensity L 1 * (z₂ : ℝ)) := by
          rw [hfirst, hsecond, hunit0, hunit1]
          push_cast
          ring

/-- The Palm reference-height law has sitewise mean `-θ·x`, with the physical slopes fixed by
the unconditional root Palm slope identity and the Palm reroot cocycle. -/
theorem coordinateChangePalmReferenceHeight_sitewiseMeanProfile
    (L : StationaryErgodicLozengeLaw) (z : HexCoord) :
    (∫ h, (h z : ℝ) ∂coordinateChangePalmReferenceHeightMeasure L) =
      -((lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2) * (z.1 : ℝ) +
        (lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2) * (z.2 : ℝ)) := by
  let ψ : (ℤ × ℤ → ℤ) → ℝ := fun h => (h z : ℝ)
  have hψ : Measurable ψ := by
    dsimp [ψ]
    exact (measurable_of_countable fun n : ℤ => (n : ℝ)).comp
      (measurable_pi_apply z)
  have hfieldMeas : Measurable (fun x : CoordinateChangePalmSubtype =>
      coordinateChangePalmReferenceHeightField x.val) :=
    coordinateChangePalmReferenceHeightField_measurable.comp measurable_subtype_coe
  have hintegral :
      (∫ h, ψ h ∂coordinateChangePalmReferenceHeightMeasure L) =
        ∫ x : CoordinateChangePalmSubtype,
          coordinateChangePalmHeightValue x z
            ∂coordinateChangePalmNormalizedSubtypeMeasure L := by
    rw [coordinateChangePalmReferenceHeightMeasure_eq_subtypeMap]
    calc
      _ = ∫ x : CoordinateChangePalmSubtype,
          ψ (coordinateChangePalmReferenceHeightField x.val)
          ∂coordinateChangePalmNormalizedSubtypeMeasure L :=
        MeasureTheory.integral_map
          hfieldMeas.aemeasurable
          hψ.aestronglyMeasurable
      _ = ∫ x : CoordinateChangePalmSubtype,
          coordinateChangePalmHeightValue x z
          ∂coordinateChangePalmNormalizedSubtypeMeasure L := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          simp [ψ, coordinateChangePalmReferenceHeightField,
            coordinateChangePalmHeightValue, x.property.1]
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  have hscale : ((ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹).toReal =
      (lozengeOrientationDensity L 2)⁻¹ := by
    simp [ENNReal.toReal_inv, ENNReal.toReal_ofReal hρ.le]
  calc
    (∫ h, (h z : ℝ) ∂coordinateChangePalmReferenceHeightMeasure L) =
        ∫ x : CoordinateChangePalmSubtype,
          coordinateChangePalmHeightValue x z
          ∂coordinateChangePalmNormalizedSubtypeMeasure L := by
            simpa [ψ] using hintegral
    _ = -((lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2) *
          (z.1 : ℝ) +
        (lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2) *
          (z.2 : ℝ)) := by
          rw [coordinateChangePalmNormalizedSubtypeMeasure,
            integral_smul_measure, smul_eq_mul, hscale,
            coordinateChangePalmReferenceHeightRawMean_linear]
          field_simp [hρ.ne']

/-! ### Statement — sitewise Palm mean profile

`coordinateChangePalmReferenceHeight_sitewiseMeanProfile` states, verbatim:

```lean
theorem coordinateChangePalmReferenceHeight_sitewiseMeanProfile
    (L : StationaryErgodicLozengeLaw) (z : HexCoord) :
    (∫ h, (h z : ℝ) ∂coordinateChangePalmReferenceHeightMeasure L) =
      -((lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2) * (z.1 : ℝ) +
        (lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2) * (z.2 : ℝ))
```

- The physical Palm law and site are `L` and `z`.
- The expectation is under the mapped Palm reference-height law.
- Its two coefficients are the physical root mean slopes `-ρᵢ/ρ₃`; additivity across sites
  follows from the exact Palm reroot law and the reference-height cocycle.
- The unconditional source slope theorem supplies integrability and the unit-site means.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
