-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeL2Field
public import TiltedIsing.Impl.Ergodic.CorrectionField

import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Tactic

/-!
# The diagonal stationary ergodic action

The stationary law in `LiftMeanSlope.lean` supplies the diagonal translation action and its exact
invariant-set ergodicity. This module packages it as the Koopman action used by the 
decorrelation argument. The almost-everywhere invariant-set formulation is obtained by saturating
the event under the countable lattice action.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge

theorem coordinateChangeLiftShift_measurableEquiv_measurable (k : HexCoord) :
    Measurable (liftShift k) := by
  have hpi : Measurable (fun M : Dimers.PlaneHoneycombMatching =>
      fun v : HexVertex => M.val (translateHex (-(-k)) v)) :=
    measurable_pi_iff.mpr fun v =>
      (measurable_pi_apply (translateHex (-(-k)) v)).comp measurable_subtype_coe
  unfold liftShift translatePlaneMatching
  exact hpi.subtype_mk

theorem coordinateChangeLiftShift_add_pointwise
    (k l : HexCoord) (M : Dimers.PlaneHoneycombMatching) :
    liftShift k (liftShift l M) = liftShift (k + l) M := by
  apply Subtype.ext
  funext v
  change M.val (translateHex (-(-l)) (translateHex (-(-k)) v)) =
    M.val (translateHex (-(-(k + l))) v)
  ext <;> simp [translateHex] <;> ring_nf

theorem coordinateChangeLiftShift_zero_pointwise (M : Dimers.PlaneHoneycombMatching) :
    liftShift (0, 0) M = M := by
  apply Subtype.ext
  funext v
  change M.val (v.1 + (0, 0), v.2) = M.val v
  have hv : (v.1 + (0, 0), v.2) = v := by
    cases v with
    | mk p q =>
        change (p + (0, 0), q) = (p, q)
        congr 1
        ext <;> simp
  exact congrArg M.val hv

/-- The canonical diagonal shift as a measurable equivalence. -/
noncomputable def coordinateChangeLiftShiftEquiv (k : HexCoord) :
    MeasurableEquiv Dimers.PlaneHoneycombMatching Dimers.PlaneHoneycombMatching where
  toFun := liftShift k
  invFun := liftShift (-k)
  left_inv M := by
    have h := coordinateChangeLiftShift_add_pointwise (-k) k M
    have hk : -k + k = (0, 0) := by ext <;> simp
    rw [hk] at h
    rw [coordinateChangeLiftShift_zero_pointwise] at h
    exact h
  right_inv M := by
    have h := coordinateChangeLiftShift_add_pointwise k (-k) M
    have hk : k + -k = (0, 0) := by ext <;> simp
    rw [hk] at h
    rw [coordinateChangeLiftShift_zero_pointwise] at h
    exact h
  measurable_toFun := coordinateChangeLiftShift_measurableEquiv_measurable k
  measurable_invFun := coordinateChangeLiftShift_measurableEquiv_measurable (-k)

theorem coordinateChangeSet_preimage_ae_eq_of_generators
    (L : StationaryErgodicLozengeLaw) (E : Set Dimers.PlaneHoneycombMatching)
    (h₁ : (liftShift (1, 0) ⁻¹' E) =ᵐ[L.measure] E)
    (h₂ : (liftShift (0, 1) ⁻¹' E) =ᵐ[L.measure] E)
    (k : HexCoord) :
    (liftShift k ⁻¹' E) =ᵐ[L.measure] E := by
  letI : IsProbabilityMeasure L.measure := L.probability
  have hp₁i := (coordinateChangeLiftShift_measurePreserving L (-((1, 0) : HexCoord))).quasiMeasurePreserving
  have hp₂i := (coordinateChangeLiftShift_measurePreserving L (-((0, 1) : HexCoord))).quasiMeasurePreserving
  have h₁neg : (liftShift (-((1, 0) : HexCoord)) ⁻¹' E) =ᵐ[L.measure] E := by
    have h := hp₁i.preimage_ae_eq h₁
    have hcomp :
        (liftShift (-((1, 0) : HexCoord)) ⁻¹' (liftShift (1, 0) ⁻¹' E)) = E := by
      ext M
      simp only [Set.mem_preimage]
      change liftShift (1, 0) (liftShift (-((1, 0) : HexCoord)) M) ∈ E ↔ M ∈ E
      rw [coordinateChangeLiftShift_add_pointwise (1, 0) (-((1, 0) : HexCoord)) M]
      have hz : (1, 0) + -((1, 0) : HexCoord) = (0, 0) := by ext <;> simp
      rw [hz]
      rw [coordinateChangeLiftShift_zero_pointwise]
    rw [hcomp] at h
    exact h.symm
  have h₂neg : (liftShift (-((0, 1) : HexCoord)) ⁻¹' E) =ᵐ[L.measure] E := by
    have h := hp₂i.preimage_ae_eq h₂
    have hcomp :
        (liftShift (-((0, 1) : HexCoord)) ⁻¹' (liftShift (0, 1) ⁻¹' E)) = E := by
      ext M
      simp only [Set.mem_preimage]
      change liftShift (0, 1) (liftShift (-((0, 1) : HexCoord)) M) ∈ E ↔ M ∈ E
      rw [coordinateChangeLiftShift_add_pointwise (0, 1) (-((0, 1) : HexCoord)) M]
      have hz : (0, 1) + -((0, 1) : HexCoord) = (0, 0) := by ext <;> simp
      rw [hz]
      rw [coordinateChangeLiftShift_zero_pointwise]
    rw [hcomp] at h
    exact h.symm
  have haxis₁ (n : ℤ) : (liftShift (n, 0) ⁻¹' E) =ᵐ[L.measure] E := by
    induction n using Int.induction_on with
    | zero =>
        have hz : liftShift (0, 0) = id := by
          funext M
          exact coordinateChangeLiftShift_zero_pointwise M
        rw [hz]
        rfl
    | succ n ih =>
        have hcomp : liftShift (n + 1, 0) = liftShift (1, 0) ∘ liftShift (n, 0) := by
          funext M
          have h := coordinateChangeLiftShift_add_pointwise (1, 0) (n, 0) M
          simpa [add_comm] using h.symm
        rw [hcomp, Set.preimage_comp]
        calc
          (liftShift (n, 0) ⁻¹' (liftShift (1, 0) ⁻¹' E)) =ᵐ[L.measure]
              liftShift (n, 0) ⁻¹' E :=
                by
                  have hq := (coordinateChangeLiftShift_measurePreserving L (n, 0)).quasiMeasurePreserving
                  exact hq.preimage_ae_eq h₁
          _ =ᵐ[L.measure] E := ih
    | pred n ih =>
        have hcomp : liftShift (-(n + 1), 0) =
            liftShift (-(n : ℤ), 0) ∘ liftShift (-1, 0) := by
          funext M
          have h := coordinateChangeLiftShift_add_pointwise (-(n : ℤ), 0) (-1, 0) M
          convert h.symm using 1 <;> congr 2 <;> ring
        rw [show -(n + 1 : ℤ) = -(n : ℤ) - 1 by ring] at hcomp
        rw [hcomp, Set.preimage_comp]
        calc
          (liftShift (-1, 0) ⁻¹' (liftShift (-(n : ℤ), 0) ⁻¹' E)) =ᵐ[L.measure]
              liftShift (-1, 0) ⁻¹' E :=
                by
                  have hq := (coordinateChangeLiftShift_measurePreserving L (-1, 0)).quasiMeasurePreserving
                  exact hq.preimage_ae_eq ih
          _ =ᵐ[L.measure] E := h₁neg
  have haxis₂ (n : ℤ) : (liftShift (0, n) ⁻¹' E) =ᵐ[L.measure] E := by
    induction n using Int.induction_on with
    | zero =>
        have hz : liftShift (0, 0) = id := by
          funext M
          exact coordinateChangeLiftShift_zero_pointwise M
        rw [hz]
        rfl
    | succ n ih =>
        have hcomp : liftShift (0, n + 1) = liftShift (0, 1) ∘ liftShift (0, n) := by
          funext M
          have h := coordinateChangeLiftShift_add_pointwise (0, 1) (0, n) M
          simpa [add_comm] using h.symm
        rw [hcomp, Set.preimage_comp]
        calc
          (liftShift (0, n) ⁻¹' (liftShift (0, 1) ⁻¹' E)) =ᵐ[L.measure]
              liftShift (0, n) ⁻¹' E :=
                by
                  have hq := (coordinateChangeLiftShift_measurePreserving L (0, n)).quasiMeasurePreserving
                  exact hq.preimage_ae_eq h₂
          _ =ᵐ[L.measure] E := ih
    | pred n ih =>
        have hcomp : liftShift (0, -(n + 1)) =
            liftShift (0, -(n : ℤ)) ∘ liftShift (0, -1) := by
          funext M
          have h := coordinateChangeLiftShift_add_pointwise (0, -(n : ℤ)) (0, -1) M
          convert h.symm using 1 <;> congr 2 <;> ring
        rw [show -(n + 1 : ℤ) = -(n : ℤ) - 1 by ring] at hcomp
        rw [hcomp, Set.preimage_comp]
        calc
          (liftShift (0, -1) ⁻¹' (liftShift (0, -(n : ℤ)) ⁻¹' E)) =ᵐ[L.measure]
              liftShift (0, -1) ⁻¹' E :=
                by
                  have hq := (coordinateChangeLiftShift_measurePreserving L (0, -1)).quasiMeasurePreserving
                  exact hq.preimage_ae_eq ih
          _ =ᵐ[L.measure] E := h₂neg
  rcases k with ⟨a, b⟩
  have hcomp : liftShift (a, b) = liftShift (a, 0) ∘ liftShift (0, b) := by
    funext M
    have h := coordinateChangeLiftShift_add_pointwise (a, 0) (0, b) M
    simpa using h.symm
  rw [hcomp, Set.preimage_comp]
  calc
    (liftShift (0, b) ⁻¹' (liftShift (a, 0) ⁻¹' E)) =ᵐ[L.measure]
        liftShift (0, b) ⁻¹' E :=
          by
            have hq := (coordinateChangeLiftShift_measurePreserving L (0, b)).quasiMeasurePreserving
            exact hq.preimage_ae_eq (haxis₁ a)
    _ =ᵐ[L.measure] E := haxis₂ b

/-- The stationary diagonal law's canonical translations as a measure-preserving ergodic
Koopman action. The saturation argument upgrades almost-everywhere invariant sets to exact
invariant measurable sets, which are covered by `StationaryErgodicLozengeLaw.ergodic`. -/
noncomputable def stationaryLozengeErgodicCorrectionAction
    (L : StationaryErgodicLozengeLaw) :
    TiltedIsing.Impl.ErgodicCorrectionFieldAction Dimers.PlaneHoneycombMatching L.measure := by
  classical
  letI : IsProbabilityMeasure L.measure := L.probability
  refine {
    shift := coordinateChangeLiftShiftEquiv
    shift_zero := by
      apply MeasurableEquiv.ext
      funext M
      exact coordinateChangeLiftShift_zero_pointwise M
    shift_add := by
      intro x y
      apply MeasurableEquiv.ext
      funext M
      exact (coordinateChangeLiftShift_add_pointwise x y M).symm
    measurePreserving := coordinateChangeLiftShift_measurePreserving L
    ergodic := ?_ }
  · intro E hE hi₁ hi₂
    let E₀ : Set Dimers.PlaneHoneycombMatching :=
      {M | ∀ k : HexCoord, liftShift k M ∈ E}
    have hE₀meas : MeasurableSet E₀ := by
      have hrepr : E₀ = ⋂ k : HexCoord, liftShift k ⁻¹' E := by
        ext M
        simp [E₀]
      rw [hrepr]
      exact MeasurableSet.iInter fun k =>
        (coordinateChangeLiftShiftEquiv k).measurable hE
    have hall (k : HexCoord) : liftShift k ⁻¹' E =ᵐ[L.measure] E :=
      coordinateChangeSet_preimage_ae_eq_of_generators L E hi₁ hi₂ k
    have hE₀ae : E₀ =ᵐ[L.measure] E := by
      have hmem : ∀ᵐ M ∂L.measure,
          ∀ k : HexCoord, (liftShift k M ∈ E ↔ M ∈ E) := by
        rw [ae_all_iff]
        intro k
        filter_upwards [hall k] with M hM
        exact Iff.of_eq hM
      filter_upwards [hmem] with M hM
      apply propext
      change (∀ k, liftShift k M ∈ E) ↔ M ∈ E
      constructor
      · intro hE₀
        have hz := coordinateChangeLiftShift_zero_pointwise M
        simpa only [hz] using hE₀ (0, 0)
      · intro hE k
        exact (hM k).2 hE
    have hE₀inv (k : HexCoord) : liftShift k ⁻¹' E₀ = E₀ := by
      ext M
      change (∀ z, liftShift z (liftShift k M) ∈ E) ↔
        (∀ z, liftShift z M ∈ E)
      constructor
      · intro h z
        have hz := h (z - k)
        have hadd := coordinateChangeLiftShift_add_pointwise (z - k) k M
        have harith : (z - k) + k = z := by ext <;> simp
        rw [hadd, harith] at hz
        exact hz
      · intro h z
        have hz := h (z + k)
        have hadd := coordinateChangeLiftShift_add_pointwise z k M
        rw [hadd]
        exact hz
    rcases L.ergodic E₀ hE₀meas hE₀inv with hzero | hcozero
    · left
      have hmeasure : L.measure E₀ = L.measure E := by
        exact measure_congr hE₀ae
      rwa [hmeasure] at hzero
    · right
      have hcompl : E₀ᶜ =ᵐ[L.measure] Eᶜ := by
        exact hE₀ae.compl
      have hmeasure : L.measure E₀ᶜ = L.measure Eᶜ := measure_congr hcompl
      rwa [hmeasure] at hcozero


end TiltedIsing.Impl.Transfer

end
