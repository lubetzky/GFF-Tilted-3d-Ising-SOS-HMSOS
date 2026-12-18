-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellWithContacts
public import TiltedIsing.Impl.Reference.NativeColumnCenteredRows
public import TiltedIsing.Impl.RG.DensityReferenceVolume
import TiltedIsing.Impl.Reference.W4NativeCalibratedTransfer
import Mathlib.Tactic

/-! # The signed native contact at a Route B receiving step -/

public section

open Filter MeasureTheory Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The atom of the unit source uses the same field normalization as
the prescribed plane contact. -/
theorem routeB_nativeSourceUnitAtomAmplitude_eq (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) :
    nativeSourceUnitAtomAmplitude D g j = nativeDivisor D g j /
      ((((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ)) : ℂ) := by
  have hc := Complex.ofReal_ne_zero.mpr (packet7InitialRadius_pos D).ne'
  have hs := Complex.ofReal_ne_zero.mpr (packet7C3Parameters D).sqrtDisc_pos.ne'
  unfold nativeSourceUnitAtomAmplitude
  push_cast
  field_simp [hc, hs]

/-- Restoring the contact to the centered transfer of a calibrated
insertion gives the next calibrated insertion with its own probe. -/
theorem routeB_nativeCalibratedInsertion_succ_eq_remainder_add_contact
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ) :
    nativeReceivingRemainder D g w L j (nativeCalibratedInsertion D g w L j) +
      nativeFiniteDensity D g w L (j+1) • nativeSourceUnit D g w L (j+1) =
      nativeCalibratedInsertion D g w L (j+1) := by
  rw [nativeReceivingRemainder, trimSourceTransfer, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smulRight_apply, nativeReceivingTransfer_calibratedInsertion]
  exact sub_add_cancel _ _

/-- The signed finite-period subtraction of the calibrated insertion
converges to the plane restoration amplitude in the same calibration. -/
theorem routeB_nativeContactSubtraction_tendsto_of_density
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (h : Tendsto (fun L : ℝ => nativeFiniteDensity D g w L (j+1)) atTop
      (𝓝 (packet7C3ComplexDensity D g (j+1) w))) (b : NativePositionLocalLabel 1) :
    Tendsto (fun L : ℝ => nativePositionColumnContactSubtraction D g w j L
      (nativeCalibratedInsertion D g w L j) 1 b) atTop
      (𝓝 ((packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
        nativePositionPrescribedMarkedContacts D g w (j+1) b)) := by
  classical
  have hL (L : ℝ) :
      nativePositionColumnContactSubtraction D g w j L
        (nativeCalibratedInsertion D g w L j) 1 b =
      if b = nativePositionLocalPairColors (decide (w = 1)) then
        nativeFiniteDensity D g w L (j+1) * nativeSourceUnitAtomAmplitude D g (j+1)
      else 0 := by
    change (if b = _ then _ * _ else 0) = _
    rw [nativeReceivingTransfer_calibratedInsertion]
    rfl
  simp_rw [hL]
  unfold nativePositionPrescribedMarkedContacts
  split_ifs
  · convert h.mul_const (nativeSourceUnitAtomAmplitude D g (j+1)) using 2
    rw [routeB_nativeSourceUnitAtomAmplitude_eq, packet7C3ComplexDensity]
    ring
  · simpa only [mul_zero] using (tendsto_const_nhds (x := (0 : ℂ)))

/-- On the selected member, the contact restoration has its
prescribed period limit for both source chiralities and every depth. -/
theorem routeB_selectedNativeContactSubtraction_tendsto_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ}
      {s : {v : ℝ // 0 < v}} (P : Weak51.VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        g ∈ ball (0 : ℂ) d → ∀ (w : ℤˣ) (j : ℕ) (l : NativePositionLocalLabel 1),
          let D := packet7C3SelectedChart P i
          Tendsto (fun L : ℝ => nativePositionColumnContactSubtraction D g w j L
            (nativeCalibratedInsertion D g w L j) 1 l) atTop
            (𝓝 ((packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
              nativePositionPrescribedMarkedContacts D g w (j+1) l)) := by
  obtain ⟨S, hS, hDensity⟩ :=
    selectedNativeFiniteDensity_tendsto_allChiralities_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, fun P hP => ?_⟩
  obtain ⟨d, hd, h⟩ := hDensity P hP
  exact ⟨d, hd, fun i g hg w j l =>
    routeB_nativeContactSubtraction_tendsto_of_density _ g w j (h i g hg w (j+1)) l⟩

/-- Add back the outgoing signed atom on the active marked label.
The other marked words already agree with the transfer rows. -/
theorem routeB_nativeCalibratedContactRow_add
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords labels) (b : NativePositionLocalLabel 1) :
    let x := nativeCalibratedInsertion D g w L j
    nativePositionColumnRowsT labels D g w j L U x 1 (.contact b) +
      VectorMeasure.dirac 0 (nativePositionColumnContactSubtraction D g w j L x 1 b) =
      nativePositionShellRowsT_withContacts labels D g j L U 1 (.contact b) := by
  intro x
  rw [nativePositionColumnRowsT_contact]
  let T := packet7InitialRadius D / 2 * L
  let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
    (nativePositionTrimGeometryT T ((2 : ℝ)^j)⁻¹ (inv_pos.mpr (pow_pos zero_lt_two _)))
    (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 b
  let r := nativePositionColumnContactSubtraction D g w j L x 1 b
  change VectorMeasure.dirac 0 (α - r) + VectorMeasure.dirac 0 r =
    VectorMeasure.dirac 0 (α - 0)
  have hDirac {Z : Type} [MeasurableSpace Z] (z : Z) (a r : ℂ) :
      VectorMeasure.dirac z (a - r) + VectorMeasure.dirac z r = VectorMeasure.dirac z a := by
    apply VectorMeasure.ext
    intro E hE
    by_cases h0 : z ∈ E
    · simp only [add_apply, VectorMeasure.dirac_apply_of_mem hE h0, sub_add_cancel]
    · simp only [add_apply, VectorMeasure.dirac_apply_of_notMem h0, add_zero]
  rw [sub_zero]
  exact hDirac (0 : (Fin (nativePositionLocalWordLabels.degree 1 b) ⊕ Fin 1) → ℝ × ℝ) α r

end TiltedIsing.Impl.Reference.Packet7R1
