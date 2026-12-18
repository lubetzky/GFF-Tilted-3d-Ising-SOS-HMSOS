-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeErgodicAction
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmDecorrelation
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Tactic

/-!
# Bounded-Lipschitz finite-vector Palm conditioning

This is the finite-vector observable step of the proof of Proposition 6.6 [`prop:physical-height-transfer`],
§6.1 [`sec:quantitative-coordinate-change`]. A vector of diagonal test fields is represented in
`L²` with the finite Pi codomain. A bounded Lipschitz function of that vector is an `L²`
observable; its lattice-shift differences inherit the Lipschitz constant. The source-specific
microscopic estimate supplies the vector shift limits coordinatewise.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open scoped ContDiff ENNReal NNReal

/-- The finite-vector `L²` field obtained from a finite family of scalar `L²` test fields. -/
noncomputable def coordinateChangeFiniteVectorL2
    (L : StationaryErgodicLozengeLaw) (m : ℕ)
    (X : Fin m → Lp ℝ 2 L.measure) : Lp (Fin m → ℝ) 2 L.measure := by
  letI : IsProbabilityMeasure L.measure := L.probability
  exact (MemLp.of_eval fun i => Lp.memLp (X i)).toLp (fun M i => X i M)

/-- The `L²` embedding of one scalar coordinate into the finite product. -/
noncomputable def coordinateChangeFiniteVectorSingle
    (L : StationaryErgodicLozengeLaw) {m : ℕ} (i : Fin m)
    (X : Lp ℝ 2 L.measure) : Lp (Fin m → ℝ) 2 L.measure := by
  let h0 : (Pi.single i (0 : ℝ) : Fin m → ℝ) = 0 := by
    ext j
    simp
  exact (Isometry.single i).lipschitzWith.compLp h0 X

private theorem coordinateChangeFiniteVectorL2_coe
    (L : StationaryErgodicLozengeLaw) (m : ℕ)
    (X : Fin m → Lp ℝ 2 L.measure) :
    (coordinateChangeFiniteVectorL2 L m X : Dimers.PlaneHoneycombMatching → Fin m → ℝ) =ᵐ[L.measure]
      fun M i => X i M := by
  exact (MemLp.of_eval fun i => Lp.memLp (X i)).coeFn_toLp

private theorem coordinateChangeFiniteVectorSingle_coe
    (L : StationaryErgodicLozengeLaw) {m : ℕ} (i : Fin m)
    (X : Lp ℝ 2 L.measure) :
    (coordinateChangeFiniteVectorSingle L i X : Dimers.PlaneHoneycombMatching → Fin m → ℝ) =ᵐ[L.measure]
      fun M => Pi.single i (X M) := by
  let h0 : (Pi.single i (0 : ℝ) : Fin m → ℝ) = 0 := by
    ext j
    simp
  exact (Isometry.single i).lipschitzWith.coeFn_compLp h0 X

/-- The finite-vector `L²` norm is at most the sum of its scalar coordinate norms. -/
theorem coordinateChangeFiniteVectorL2_norm_le_sum
    (L : StationaryErgodicLozengeLaw) (m : ℕ)
    (X : Fin m → Lp ℝ 2 L.measure) :
    ‖coordinateChangeFiniteVectorL2 L m X‖ ≤ ∑ i, ‖X i‖ := by
  classical
  have hdecomp : coordinateChangeFiniteVectorL2 L m X =
      ∑ i, coordinateChangeFiniteVectorSingle L i (X i) := by
    apply Lp.ext
    filter_upwards [coordinateChangeFiniteVectorL2_coe L m X,
      ae_all_iff.mpr fun i => coordinateChangeFiniteVectorSingle_coe L i (X i),
      Lp.coeFn_fun_finsetSum Finset.univ
        (fun i => coordinateChangeFiniteVectorSingle L i (X i))]
      with M hvec hsingle hsum
    calc
      (coordinateChangeFiniteVectorL2 L m X) M = fun i => X i M := hvec
      _ = ∑ i, Pi.single i (X i M) := by ext j; simp
      _ = ∑ i, coordinateChangeFiniteVectorSingle L i (X i) M :=
        Finset.sum_congr rfl fun i hi => (hsingle i).symm
      _ = (∑ i, coordinateChangeFiniteVectorSingle L i (X i)) M := hsum.symm
  rw [hdecomp]
  calc
    ‖∑ i, coordinateChangeFiniteVectorSingle L i (X i)‖ ≤
        ∑ i, ‖coordinateChangeFiniteVectorSingle L i (X i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖X i‖ := Finset.sum_le_sum fun i hi => by
      have h0 : (Pi.single i (0 : ℝ) : Fin m → ℝ) = 0 := by
        ext j
        simp
      have h := (Isometry.single i).lipschitzWith.norm_compLp_le h0 (X i)
      simpa [coordinateChangeFiniteVectorSingle, h0] using h

/-- Recenter a bounded Lipschitz function so that it vanishes at the origin and can be applied
to an `Lp` vector by `compLp`. -/
noncomputable def coordinateChangeFiniteVectorCenteredFunction
    {m : ℕ} (Ψ : (Fin m → ℝ) → ℝ) : (Fin m → ℝ) → ℝ :=
  fun x => Ψ x - Ψ 0

theorem coordinateChangeFiniteVectorCenteredFunction_lipschitz
    {m : ℕ} {C : ℝ≥0} (Ψ : (Fin m → ℝ) → ℝ)
    (hΨ : LipschitzWith C Ψ) :
    LipschitzWith C (coordinateChangeFiniteVectorCenteredFunction Ψ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |(Ψ x - Ψ 0) - (Ψ y - Ψ 0)| ≤ (C : ℝ) * dist x y
  have h := hΨ.dist_le_mul x y
  have hsub : (Ψ x - Ψ 0) - (Ψ y - Ψ 0) = Ψ x - Ψ y := by ring
  rw [hsub]
  simpa only [Real.dist_eq] using h

@[simp] theorem coordinateChangeFiniteVectorCenteredFunction_zero
    {m : ℕ} (Ψ : (Fin m → ℝ) → ℝ) :
    coordinateChangeFiniteVectorCenteredFunction Ψ 0 = 0 := by
  simp [coordinateChangeFiniteVectorCenteredFunction]

/-- The centered bounded-Lipschitz transform of one finite-vector field. -/
noncomputable def coordinateChangeFiniteVectorObservable
    (L : StationaryErgodicLozengeLaw) {m : ℕ} (C : ℝ≥0) (Ψ : (Fin m → ℝ) → ℝ)
    (hΨ : LipschitzWith C Ψ) (X : Lp (Fin m → ℝ) 2 L.measure) :
    Lp ℝ 2 L.measure :=
  (coordinateChangeFiniteVectorCenteredFunction_lipschitz Ψ hΨ).compLp
    (coordinateChangeFiniteVectorCenteredFunction_zero Ψ) X

/-- A pointwise bounded Lipschitz function gives the corresponding uniform `L²` bound on a
probability space after centering at zero. -/
theorem coordinateChangeFiniteVectorObservable_norm_le_of_bounded
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure] {m : ℕ}
    (C : ℝ≥0) (Ψ : (Fin m → ℝ) → ℝ) (hΨ : LipschitzWith C Ψ)
    (B : ℝ) (hB : 0 ≤ B) (hΨbound : ∀ x, |Ψ x| ≤ B)
    (X : Lp (Fin m → ℝ) 2 L.measure) :
    ‖coordinateChangeFiniteVectorObservable L C Ψ hΨ X‖ ≤ 2 * B := by
  let φ := coordinateChangeFiniteVectorCenteredFunction Ψ
  have hcoe := (coordinateChangeFiniteVectorCenteredFunction_lipschitz Ψ hΨ).coeFn_compLp
    (coordinateChangeFiniteVectorCenteredFunction_zero Ψ) X
  have hbound : ∀ᵐ M ∂L.measure,
      ‖coordinateChangeFiniteVectorObservable L C Ψ hΨ X M‖ ≤ 2 * B := by
    filter_upwards [hcoe] with M hM
    change ‖((coordinateChangeFiniteVectorCenteredFunction_lipschitz Ψ hΨ).compLp
      (coordinateChangeFiniteVectorCenteredFunction_zero Ψ) X) M‖ ≤ 2 * B
    rw [hM, Real.norm_eq_abs]
    dsimp [φ, coordinateChangeFiniteVectorCenteredFunction]
    calc
      |Ψ (X M) - Ψ 0| ≤ |Ψ (X M)| + |Ψ 0| := abs_sub _ _
      _ ≤ B + B := add_le_add (hΨbound (X M)) (hΨbound 0)
      _ = 2 * B := by ring
  have hmass : measureUnivNNReal L.measure = 1 := by
    apply NNReal.coe_injective
    simp [measureUnivNNReal, L.probability.measure_univ]
  have hnorm := Lp.norm_le_of_ae_bound (show 0 ≤ 2 * B by positivity) hbound
  simpa [hmass] using hnorm

/-- Translation on a finite-vector `L²` field, componentwise on the matching law. -/
noncomputable def coordinateChangeFiniteVectorShift
    (L : StationaryErgodicLozengeLaw) (z : HexCoord)
    {m : ℕ} (X : Lp (Fin m → ℝ) 2 L.measure) : Lp (Fin m → ℝ) 2 L.measure :=
  Lp.compMeasurePreserving (liftShift z)
    (coordinateChangeLiftShift_measurePreserving L z) X

/-- The finite-vector shift is the vector of the scalar shifts. -/
theorem coordinateChangeFiniteVectorShift_apply_components
    (L : StationaryErgodicLozengeLaw) (z : HexCoord) {m : ℕ}
    (X : Fin m → Lp ℝ 2 L.measure) :
    coordinateChangeFiniteVectorShift L z (coordinateChangeFiniteVectorL2 L m X) =
      coordinateChangeFiniteVectorL2 L m (fun i =>
        Lp.compMeasurePreserving (liftShift z)
          (coordinateChangeLiftShift_measurePreserving L z) (X i)) := by
  let hMP := coordinateChangeLiftShift_measurePreserving L z
  have hleft := Lp.coeFn_compMeasurePreserving
    (coordinateChangeFiniteVectorL2 L m X) hMP
  have hvec := coordinateChangeFiniteVectorL2_coe L m X
  have hcompose := hMP.quasiMeasurePreserving.ae_eq_comp hvec
  have hright := coordinateChangeFiniteVectorL2_coe L m (fun i =>
    Lp.compMeasurePreserving (liftShift z) hMP (X i))
  have hcoords : ∀ᵐ M ∂L.measure, ∀ i,
      (Lp.compMeasurePreserving (liftShift z) hMP (X i)) M = X i (liftShift z M) := by
    rw [ae_all_iff]
    intro i
    exact Lp.coeFn_compMeasurePreserving (X i) hMP
  apply Lp.ext
  filter_upwards [hleft, hcompose, hright, hcoords] with M hl hc hr hcoord
  calc
    (coordinateChangeFiniteVectorShift L z (coordinateChangeFiniteVectorL2 L m X)) M =
        (coordinateChangeFiniteVectorL2 L m X) (liftShift z M) := hl
    _ = fun i => X i (liftShift z M) := hc
    _ = fun i => Lp.compMeasurePreserving (liftShift z) hMP (X i) M := by
      ext i
      exact (hcoord i).symm
    _ = (coordinateChangeFiniteVectorL2 L m
          (fun i => Lp.compMeasurePreserving (liftShift z) hMP (X i))) M := hr.symm

/-- Finite-vector formation commutes with subtraction. -/
theorem coordinateChangeFiniteVectorL2_sub
    (L : StationaryErgodicLozengeLaw) (m : ℕ)
    (X Y : Fin m → Lp ℝ 2 L.measure) :
    coordinateChangeFiniteVectorL2 L m (fun i => X i - Y i) =
      coordinateChangeFiniteVectorL2 L m X - coordinateChangeFiniteVectorL2 L m Y := by
  apply Lp.ext
  have hcoordSub : ∀ᵐ M ∂L.measure, ∀ i : Fin m,
      (X i - Y i) M = X i M - Y i M := by
    rw [ae_all_iff]
    intro i
    exact Lp.coeFn_sub (X i) (Y i)
  filter_upwards [Lp.coeFn_sub (coordinateChangeFiniteVectorL2 L m X)
      (coordinateChangeFiniteVectorL2 L m Y),
    coordinateChangeFiniteVectorL2_coe L m (fun i => X i - Y i),
    coordinateChangeFiniteVectorL2_coe L m X,
    coordinateChangeFiniteVectorL2_coe L m Y, hcoordSub]
    with M hsub hdiff hX hY hcoordSubM
  funext i
  calc
    (coordinateChangeFiniteVectorL2 L m (fun i => X i - Y i)) M i =
        (fun j => (X j - Y j) M) i := congrFun hdiff i
    _ = X i M - Y i M := hcoordSubM i
    _ = (coordinateChangeFiniteVectorL2 L m X M -
          coordinateChangeFiniteVectorL2 L m Y M) i := by
        rw [hX, hY]
        rfl
    _ = (coordinateChangeFiniteVectorL2 L m X -
          coordinateChangeFiniteVectorL2 L m Y) M i := (congrFun hsub i).symm

/-- A finite-vector translation error is bounded by the sum of its scalar-coordinate errors. -/
theorem coordinateChangeFiniteVectorShift_norm_le_sum
    (L : StationaryErgodicLozengeLaw) (z : HexCoord) {m : ℕ}
    (X : Fin m → Lp ℝ 2 L.measure) :
    ‖coordinateChangeFiniteVectorShift L z (coordinateChangeFiniteVectorL2 L m X) -
      coordinateChangeFiniteVectorL2 L m X‖ ≤
        ∑ i, ‖Lp.compMeasurePreserving (liftShift z)
          (coordinateChangeLiftShift_measurePreserving L z) (X i) - X i‖ := by
  rw [coordinateChangeFiniteVectorShift_apply_components,
    ← coordinateChangeFiniteVectorL2_sub]
  exact coordinateChangeFiniteVectorL2_norm_le_sum L m (fun i =>
    Lp.compMeasurePreserving (liftShift z)
      (coordinateChangeLiftShift_measurePreserving L z) (X i) - X i)

/-- If every scalar coordinate has vanishing microscopic translation error, then the joint
finite-vector field does too. -/
theorem coordinateChangeFiniteVectorShift_tendsto_zero_of_components
    (L : StationaryErgodicLozengeLaw) (z : HexCoord) {m : ℕ}
    (X : ℕ → Fin m → Lp ℝ 2 L.measure)
    (hcoord : ∀ i, Tendsto
      (fun n => ‖Lp.compMeasurePreserving (liftShift z)
        (coordinateChangeLiftShift_measurePreserving L z) (X n i) - X n i‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => ‖coordinateChangeFiniteVectorShift L z
      (coordinateChangeFiniteVectorL2 L m (X n)) -
        coordinateChangeFiniteVectorL2 L m (X n)‖) atTop (𝓝 0) := by
  have hsum : Tendsto
      (fun n => ∑ i, ‖Lp.compMeasurePreserving (liftShift z)
        (coordinateChangeLiftShift_measurePreserving L z) (X n i) - X n i‖)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin m))
      (fun i hi => hcoord i)
  exact squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _)
    (Filter.Eventually.of_forall fun n =>
      coordinateChangeFiniteVectorShift_norm_le_sum L z (X n)) hsum

/-- Lipschitz composition commutes with the stationary diagonal shift. -/
theorem coordinateChangeFiniteVectorObservable_shift_commute
    (L : StationaryErgodicLozengeLaw) (z : HexCoord)
    {m : ℕ} (C : ℝ≥0) (Ψ : (Fin m → ℝ) → ℝ)
    (hΨ : LipschitzWith C Ψ) (X : Lp (Fin m → ℝ) 2 L.measure) :
    Lp.compMeasurePreserving (liftShift z)
        (coordinateChangeLiftShift_measurePreserving L z)
        (coordinateChangeFiniteVectorObservable L C Ψ hΨ X) =
      coordinateChangeFiniteVectorObservable L C Ψ hΨ
        (coordinateChangeFiniteVectorShift L z X) := by
  let ψ₀ := coordinateChangeFiniteVectorCenteredFunction Ψ
  let hψ₀ := coordinateChangeFiniteVectorCenteredFunction_lipschitz Ψ hΨ
  have h0 : ψ₀ 0 = 0 := coordinateChangeFiniteVectorCenteredFunction_zero Ψ
  let hMP := coordinateChangeLiftShift_measurePreserving L z
  have houter := Lp.coeFn_compMeasurePreserving
    (hψ₀.compLp h0 X) hMP
  have hinner := hψ₀.coeFn_compLp h0 X
  have hinnerPre : (hψ₀.compLp h0 X) ∘ liftShift z =ᵐ[L.measure]
      (ψ₀ ∘ X) ∘ liftShift z := hMP.quasiMeasurePreserving.ae_eq_comp hinner
  have hX := Lp.coeFn_compMeasurePreserving X hMP
  have hresult := hψ₀.coeFn_compLp h0 (Lp.compMeasurePreserving (liftShift z) hMP X)
  apply Lp.ext
  filter_upwards [houter, hinnerPre, hX, hresult] with M ho hi hx hr
  calc
    (Lp.compMeasurePreserving (liftShift z) hMP (hψ₀.compLp h0 X)) M =
        (hψ₀.compLp h0 X) (liftShift z M) := ho
    _ = ψ₀ (X (liftShift z M)) := hi
    _ = ψ₀ ((Lp.compMeasurePreserving (liftShift z) hMP X) M) := by
      rw [hx]
      rfl
    _ = (hψ₀.compLp h0 (Lp.compMeasurePreserving (liftShift z) hMP X)) M := hr.symm

/-- The shift difference of a bounded-Lipschitz finite-vector observable is bounded by the
Lipschitz constant times the finite-vector shift difference. -/
theorem coordinateChangeFiniteVectorObservable_shift_bound
    (L : StationaryErgodicLozengeLaw) (z : HexCoord)
    {m : ℕ} (C : ℝ≥0) (Ψ : (Fin m → ℝ) → ℝ)
    (hΨ : LipschitzWith C Ψ) (X : Lp (Fin m → ℝ) 2 L.measure) :
    ‖Lp.compMeasurePreserving (liftShift z)
        (coordinateChangeLiftShift_measurePreserving L z)
        (coordinateChangeFiniteVectorObservable L C Ψ hΨ X) -
      coordinateChangeFiniteVectorObservable L C Ψ hΨ X‖ ≤
        (C : ℝ) * ‖coordinateChangeFiniteVectorShift L z X - X‖ := by
  have hcomm := coordinateChangeFiniteVectorObservable_shift_commute L z C Ψ hΨ X
  rw [hcomm]
  exact (coordinateChangeFiniteVectorCenteredFunction_lipschitz Ψ hΨ).norm_compLp_sub_le
    (coordinateChangeFiniteVectorCenteredFunction_zero Ψ)
    (coordinateChangeFiniteVectorShift L z X) X

/-- Bounded-Lipschitz testing of a finite vector preserves the limiting mean under horizontal
face Palm conditioning, once the finite-vector microscopic shifts vanish. This is the concrete
 decorrelation statement; `coordinateChange_microscopic_height_shift` provides the
coordinatewise inputs for vectors of source test fields. -/
theorem coordinateChangePalmFiniteVectorConditionalMean_tendsto
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure] (m : ℕ)
    (X : ℕ → Lp (Fin m → ℝ) 2 L.measure)
    (C : ℝ≥0) (Ψ : (Fin m → ℝ) → ℝ) (hΨ : LipschitzWith C Ψ)
    (B : ℝ) (hB : 0 ≤ B)
    (hbounded : ∀ n, ‖coordinateChangeFiniteVectorObservable L C Ψ hΨ (X n)‖ ≤ B)
    (hshift₁ : Tendsto
      (fun n => ‖coordinateChangeFiniteVectorShift L (1, 0) (X n) - X n‖)
      atTop (𝓝 0))
    (hshift₂ : Tendsto
      (fun n => ‖coordinateChangeFiniteVectorShift L (0, 1) (X n) - X n‖)
      atTop (𝓝 0)) :
    Tendsto
      (fun n => coordinateChangePalmRootConditionalMean L
          (coordinateChangeFiniteVectorObservable L C Ψ hΨ (X n)) -
        ergodicCorrectionFieldMean
          (coordinateChangeFiniteVectorObservable L C Ψ hΨ (X n)))
      atTop (𝓝 0) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let A := stationaryLozengeErgodicCorrectionAction L
  let Y := fun n => coordinateChangeFiniteVectorObservable L C Ψ hΨ (X n)
  have hshift (z : HexCoord) (hz : z = (1, 0) ∨ z = (0, 1)) :
      Tendsto (fun n => ‖A.koopmanSystem.shift z (Y n) - Y n‖) atTop (𝓝 0) := by
    rcases hz with rfl | rfl
    · have hbound : ∀ n,
        ‖A.koopmanSystem.shift (1, 0) (Y n) - Y n‖ ≤
          (C : ℝ) * ‖coordinateChangeFiniteVectorShift L (1, 0) (X n) - X n‖ := by
        intro n
        change ‖Lp.compMeasurePreserving (liftShift (1, 0))
          (coordinateChangeLiftShift_measurePreserving L (1, 0)) (Y n) - Y n‖ ≤ _
        exact coordinateChangeFiniteVectorObservable_shift_bound L (1, 0) C Ψ hΨ (X n)
      have hmul := hshift₁.const_mul (C : ℝ)
      exact squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _)
        (Filter.Eventually.of_forall hbound) (by simpa [mul_comm] using hmul)
    · have hbound : ∀ n,
        ‖A.koopmanSystem.shift (0, 1) (Y n) - Y n‖ ≤
          (C : ℝ) * ‖coordinateChangeFiniteVectorShift L (0, 1) (X n) - X n‖ := by
        intro n
        change ‖Lp.compMeasurePreserving (liftShift (0, 1))
          (coordinateChangeLiftShift_measurePreserving L (0, 1)) (Y n) - Y n‖ ≤ _
        exact coordinateChangeFiniteVectorObservable_shift_bound L (0, 1) C Ψ hΨ (X n)
      have hmul := hshift₂.const_mul (C : ℝ)
      exact squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _)
        (Filter.Eventually.of_forall hbound) (by simpa [mul_comm] using hmul)
  apply coordinateChangePalm_rootEvent_conditionalMean_tendsto
    L (stationaryLozengeErgodicCorrectionAction L) Y B hB hbounded
  · exact hshift (1, 0) (Or.inl rfl)
  · exact hshift (0, 1) (Or.inr rfl)

/-- The scalar microscopic-shift estimate implies the joint finite-vector shift estimate for any
finite family of compactly supported Lipschitz, mean-zero tests. The proof uses only each test's
Lipschitz constant, not a smooth approximation. -/
theorem coordinateChangeFiniteVectorMicroscopicShift_tendsto
    (L : StationaryErgodicLozengeLaw) (hvar : HmsosDiagonalHeightSecondMoment L)
    (m : ℕ) (F : Fin m → DiagonalPoint → ℝ)
    (D : Fin m → ℝ≥0) (hF : ∀ i, LipschitzWith (D i) (F i))
    (hcompact : ∀ i, HasCompactSupport (F i))
    (hzero : ∀ i, ∫ t, F i t = 0) (k : ℕ → ℝ)
    (hk : Tendsto k atTop atTop) (z : HexCoord) :
    Tendsto (fun n => ‖coordinateChangeFiniteVectorShift L z
      (coordinateChangeFiniteVectorL2 L m
        (fun i => coordinateChangeTestPairingL2 L (F i) (k n))) -
          coordinateChangeFiniteVectorL2 L m
        (fun i => coordinateChangeTestPairingL2 L (F i) (k n))‖)
      atTop (𝓝 0) := by
  apply coordinateChangeFiniteVectorShift_tendsto_zero_of_components L z
  intro i
  rcases coordinateChange_microscopic_height_shift_lipschitz L hvar (F i) z
      (hF i) (hcompact i) (hzero i) with ⟨C_F, hC_F, hrest⟩
  exact hrest.2.comp hk

/-- Smooth compactly supported tests are a corollary of the direct Lipschitz estimate. -/
theorem coordinateChangeFiniteVectorMicroscopicShift_tendsto_smooth
    (L : StationaryErgodicLozengeLaw) (hvar : HmsosDiagonalHeightSecondMoment L)
    (m : ℕ) (F : Fin m → DiagonalPoint → ℝ)
    (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hcompact : ∀ i, HasCompactSupport (F i))
    (hzero : ∀ i, ∫ t, F i t = 0) (k : ℕ → ℝ)
    (hk : Tendsto k atTop atTop) (z : HexCoord) :
    Tendsto (fun n => ‖coordinateChangeFiniteVectorShift L z
      (coordinateChangeFiniteVectorL2 L m
        (fun i => coordinateChangeTestPairingL2 L (F i) (k n))) -
          coordinateChangeFiniteVectorL2 L m
        (fun i => coordinateChangeTestPairingL2 L (F i) (k n))‖)
      atTop (𝓝 0) := by
  classical
  let D : Fin m → ℝ≥0 := fun i =>
    (ContDiff.lipschitzWith_of_hasCompactSupport
      (hcompact i) (hF i) (by norm_num)).choose
  have hD : ∀ i, LipschitzWith (D i) (F i) := by
    intro i
    exact (ContDiff.lipschitzWith_of_hasCompactSupport
      (hcompact i) (hF i) (by norm_num)).choose_spec
  exact coordinateChangeFiniteVectorMicroscopicShift_tendsto
    L hvar m F D hD hcompact hzero k hk z

/-- Concrete bounded-Lipschitz decorrelation for a finite vector of the source height-field
pairings. Its only source-specific extra input is `HmsosDiagonalHeightSecondMoment`, through the
proved scalar microscopic-shift estimate. -/
theorem coordinateChangePalmFiniteVectorConditionalMean_tendsto_of_microscopicShift
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (hvar : HmsosDiagonalHeightSecondMoment L) (m : ℕ)
    (F : Fin m → DiagonalPoint → ℝ)
    (D : Fin m → ℝ≥0) (hF : ∀ i, LipschitzWith (D i) (F i))
    (hcompact : ∀ i, HasCompactSupport (F i))
    (hzero : ∀ i, ∫ t, F i t = 0) (k : ℕ → ℝ)
    (hk : Tendsto k atTop atTop)
    (C : ℝ≥0) (Ψ : (Fin m → ℝ) → ℝ) (hΨ : LipschitzWith C Ψ)
    (B : ℝ) (hB : 0 ≤ B)
    (hΨbound : ∀ x, |Ψ x| ≤ B) :
    Tendsto (fun n => coordinateChangePalmRootConditionalMean L
      (coordinateChangeFiniteVectorObservable L C Ψ hΨ
        (coordinateChangeFiniteVectorL2 L m
          (fun i => coordinateChangeTestPairingL2 L (F i) (k n)))) -
      ergodicCorrectionFieldMean
        (coordinateChangeFiniteVectorObservable L C Ψ hΨ
          (coordinateChangeFiniteVectorL2 L m
            (fun i => coordinateChangeTestPairingL2 L (F i) (k n))))
      ) atTop (𝓝 0) := by
  let X : ℕ → Lp (Fin m → ℝ) 2 L.measure := fun n =>
    coordinateChangeFiniteVectorL2 L m
      (fun i => coordinateChangeTestPairingL2 L (F i) (k n))
  apply coordinateChangePalmFiniteVectorConditionalMean_tendsto L m X C Ψ hΨ
    (2 * B) (by positivity)
  · intro n
    exact (coordinateChangeFiniteVectorObservable_norm_le_of_bounded L C Ψ hΨ B hB
      hΨbound (X n))
  · simpa [X] using coordinateChangeFiniteVectorMicroscopicShift_tendsto
      L hvar m F D hF hcompact hzero k hk (1, 0)
  · simpa [X] using coordinateChangeFiniteVectorMicroscopicShift_tendsto
      L hvar m F D hF hcompact hzero k hk (0, 1)

/-- If the unconditioned bounded-Lipschitz finite-vector expectations converge to `ν`, then the
same tests under the root Palm conditioning converge to `ν`. This is the finite-vector law
conclusion, obtained by adding the proved conditional/unconditional decorrelation error to
the unconditioned limit. -/
theorem coordinateChangePalmFiniteVectorConditionalMean_tendsto_to_limit_of_microscopicShift
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (hvar : HmsosDiagonalHeightSecondMoment L) (m : ℕ)
    (F : Fin m → DiagonalPoint → ℝ)
    (D : Fin m → ℝ≥0) (hF : ∀ i, LipschitzWith (D i) (F i))
    (hcompact : ∀ i, HasCompactSupport (F i))
    (hzero : ∀ i, ∫ t, F i t = 0) (k : ℕ → ℝ)
    (hk : Tendsto k atTop atTop)
    (C : ℝ≥0) (Ψ : (Fin m → ℝ) → ℝ) (hΨ : LipschitzWith C Ψ)
    (B : ℝ) (hB : 0 ≤ B)
    (hΨbound : ∀ x, |Ψ x| ≤ B) (ν : ℝ)
    (hlimit : Tendsto (fun n => ergodicCorrectionFieldMean
      (coordinateChangeFiniteVectorObservable L C Ψ hΨ
        (coordinateChangeFiniteVectorL2 L m
          (fun i => coordinateChangeTestPairingL2 L (F i) (k n)))))
      atTop (𝓝 ν)) :
    Tendsto (fun n => coordinateChangePalmRootConditionalMean L
      (coordinateChangeFiniteVectorObservable L C Ψ hΨ
        (coordinateChangeFiniteVectorL2 L m
          (fun i => coordinateChangeTestPairingL2 L (F i) (k n))))
      ) atTop (𝓝 ν) := by
  have hdiff := coordinateChangePalmFiniteVectorConditionalMean_tendsto_of_microscopicShift
    L hvar m F D hF hcompact hzero k hk C Ψ hΨ B hB hΨbound
  let Y : ℕ → Lp ℝ 2 L.measure := fun n =>
    coordinateChangeFiniteVectorObservable L C Ψ hΨ
      (coordinateChangeFiniteVectorL2 L m
        (fun i => coordinateChangeTestPairingL2 L (F i) (k n)))
  have hdecomp : (fun n => coordinateChangePalmRootConditionalMean L (Y n)) =
      fun n => (coordinateChangePalmRootConditionalMean L (Y n) -
        ergodicCorrectionFieldMean (Y n)) + ergodicCorrectionFieldMean (Y n) := by
    funext n
    ring
  rw [hdecomp]
  simpa [Y] using hdiff.add hlimit

/-! ### Statement — bounded-Lipschitz finite-vector helper

`coordinateChangePalmFiniteVectorConditionalMean_tendsto` states that for a finite-vector
`L²` field sequence `X`, every bounded Lipschitz observable represented by
`coordinateChangeFiniteVectorObservable` has conditional Palm mean minus unconditional mean
tending to zero, provided the vector fields have vanishing unit-shift differences. The shift
bound is proved directly from `coordinateChangeFiniteVectorObservable_shift_bound`.

- The stationary ergodic diagonal law is `L`; its canonical translation Koopman action is built
 internally by `stationaryLozengeErgodicCorrectionAction`.
- The finite family of test fields is represented by `X: ℕ → Lp (Fin m → ℝ) 2 L.measure`.
- The source bounded Lipschitz test is `Ψ` with `hΨ`; `C` is its Lipschitz constant.
- Uniform boundedness of the resulting observable is `B`, `hB`, and `hbounded`.
- The two microscopic translation limits are `hshift₁` and `hshift₂`.
- The conclusion is the conditional/unconditional mean comparison used to identify all bounded
 Lipschitz finite-vector laws.
- Source: §6.1 [`sec:quantitative-coordinate-change`]; the coordinatewise shift estimates use
 `HmsosDiagonalHeightSecondMoment` through the proof of Proposition 6.6 [`prop:physical-height-transfer`].
-/

/-! ### HELPER Statement — concrete bounded-Lipschitz instance

`coordinateChangePalmFiniteVectorConditionalMean_tendsto_of_microscopicShift` states, verbatim:

```lean
theorem coordinateChangePalmFiniteVectorConditionalMean_tendsto_of_microscopicShift
 (L: StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
 (hvar: HmsosDiagonalHeightSecondMoment L) (m: ℕ)
 (F: Fin m → DiagonalPoint → ℝ)
 (D: Fin m → ℝ≥0) (hF: ∀ i, LipschitzWith (D i) (F i))
 (hcompact: ∀ i, HasCompactSupport (F i))
 (hzero: ∀ i, ∫ t, F i t = 0) (k: ℕ → ℝ)
 (hk: Tendsto k atTop atTop)
 (C: ℝ≥0) (Ψ : (Fin m → ℝ) → ℝ) (hΨ : LipschitzWith C Ψ)
 (B: ℝ) (hB: 0 ≤ B) (hΨbound: ∀ x, |Ψ x| ≤ B):
 Tendsto (fun n => coordinateChangePalmRootConditionalMean L
 (coordinateChangeFiniteVectorObservable L C Ψ hΨ
 (coordinateChangeFiniteVectorL2 L m
 (fun i => coordinateChangeTestPairingL2 L (F i) (k n)))) -
 ergodicCorrectionFieldMean
 (coordinateChangeFiniteVectorObservable L C Ψ hΨ
 (coordinateChangeFiniteVectorL2 L m
 (fun i => coordinateChangeTestPairingL2 L (F i) (k n))))
 ) atTop (𝓝 0)
```

- Stationary diagonal law and horizontal-face Palm conditioning: `L`.
- Moment hypothesis: `hvar : HmsosDiagonalHeightSecondMoment L`, an expanded form of the moment
 hypothesis of Proposition 6.6 [`prop:physical-height-transfer`].
- Finite family of fixed Lipschitz source tests: `F`, `D`, `hF`, `hcompact`, and `hzero`.
- Scale sequence: `k` and `hk`.
- Bounded Lipschitz test: `Ψ`, `hΨ`, `C`, `B`, `hB`, and `hΨbound`.
- The conclusion is the Palm conditional mean minus the unconditioned mean tending to zero.
 Finite-vector shift convergence is obtained directly by summing the scalar Lipschitz estimates
 from `coordinateChange_microscopic_height_shift_lipschitz`; the Lipschitz composition multiplies the shift
 bound by `C`.
- This proves the bounded-Lipschitz helper under the exact variance input. The source lemma's
 full law-convergence and tightness clauses are not claimed by this conditional helper alone.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

/-! ### HELPER Statement — finite-test limit transfer

`coordinateChangePalmFiniteVectorConditionalMean_tendsto_to_limit_of_microscopicShift` states,
verbatim:

```lean
theorem coordinateChangePalmFiniteVectorConditionalMean_tendsto_to_limit_of_microscopicShift
 (L: StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
 (hvar: HmsosDiagonalHeightSecondMoment L) (m: ℕ)
 (F: Fin m → DiagonalPoint → ℝ)
 (D: Fin m → ℝ≥0) (hF: ∀ i, LipschitzWith (D i) (F i))
 (hcompact: ∀ i, HasCompactSupport (F i))
 (hzero: ∀ i, ∫ t, F i t = 0) (k: ℕ → ℝ)
 (hk: Tendsto k atTop atTop)
 (C: ℝ≥0) (Ψ : (Fin m → ℝ) → ℝ) (hΨ : LipschitzWith C Ψ)
 (B: ℝ) (hB: 0 ≤ B)
 (hΨbound: ∀ x, |Ψ x| ≤ B) (ν : ℝ)
 (hlimit: Tendsto (fun n => ergodicCorrectionFieldMean
 (coordinateChangeFiniteVectorObservable L C Ψ hΨ
 (coordinateChangeFiniteVectorL2 L m
 (fun i => coordinateChangeTestPairingL2 L (F i) (k n)))))
 atTop (𝓝 ν)):
 Tendsto (fun n => coordinateChangePalmRootConditionalMean L
 (coordinateChangeFiniteVectorObservable L C Ψ hΨ
 (coordinateChangeFiniteVectorL2 L m
 (fun i => coordinateChangeTestPairingL2 L (F i) (k n))))
 ) atTop (𝓝 ν)
```

The finite fixed Lipschitz test vector, scale sequence, and bounded-Lipschitz observable are those
of the previous statement. The only added input is `hlimit`, the unconditioned bounded-Lipschitz expectation limit; the
conclusion transfers that same limit to the root-conditioned expectations. The decorrelation
estimate uses `hvar: HmsosDiagonalHeightSecondMoment L`, the expanded Lean form of the moment
hypothesis of Proposition 6.6 [`prop:physical-height-transfer`], and no stronger premise.
Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
