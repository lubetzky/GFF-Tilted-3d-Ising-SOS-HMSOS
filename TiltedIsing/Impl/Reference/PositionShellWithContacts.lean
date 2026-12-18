-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellContacts
public import TiltedIsing.Impl.Reference.PositionShellCarrier
public import TiltedIsing.Impl.Reference.NativeComplexDisc
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # The finite position shells with the local history in receiving units -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The prescribed marked contact carries the density of the outgoing
probe in the stored field units. The next shell performs the incoming
division, while the position word contributes the factor (s * sqrtDisc). -/
@[expose] noncomputable def nativePositionPrescribedMarkedContacts
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) :
    NativePositionLocalLabel 1 → ℂ := by
  classical
  exact fun β =>
    if β = nativePositionLocalPairColors (decide (w = 1)) then
      nativeDivisor D g j * packet7C3ComplexOutgoingDensity D g j w /
        (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)
    else 0

/-- The ordinary prescribed quartic and the marked density are stored
on the same finite labels as their torus counterparts. -/
@[expose] noncomputable def nativePositionPrescribedContacts
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) :
    ∀ m, NativePositionLocalLabel m → ℂ :=
  Fin.cases (motive := fun m => NativePositionLocalLabel m → ℂ)
    (nativePositionPrescribedOrdinaryContacts D g j)
    (fun _ => nativePositionPrescribedMarkedContacts D g w j)

/-- The two-sector torus shell on the guard where its outgoing mass
is finite. The finite part depends on the input signed rows. -/
@[expose] noncomputable def nativePositionShellT_withContacts_of_mass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U : NativePositionPeriodWords labels ((packet7InitialRadius D/2)*L) κ ρ ((2 : ℝ)^j)⁻¹)
    (hMass :
      let R := ((2 : ℝ)^j)⁻¹/2
      let T := (packet7InitialRadius D/2)*L
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsT_withContacts labels D g j L (fun m => (U m).val)
      ∀ m, nativeJetFamilyMass (new.degree m) T κ ρ R R (new.directions m) (rows m) < ⊤) :
    NativePositionPeriodWords (nativePositionShellWordLabels labels nativePositionLocalWordLabels)
      ((packet7InitialRadius D/2)*L) κ ρ (((2 : ℝ)^j)⁻¹/2) :=
  let R := ((2 : ℝ)^j)⁻¹/2
  let T := (packet7InitialRadius D/2)*L
  let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
  let rows := nativePositionShellRowsT_withContacts labels D g j L (fun m => (U m).val)
  fun m => ⟨rows m, by
    change nativeJetFamilyMassAt (m := m.val) (new.degree m) T κ ρ R R
      (new.directions m) (rows m) < ⊤
    rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T)]
    exact hMass m⟩

/-- The two-sector plane shell uses the prescribed local coefficients
at the next receiving depth and is independent of the period. -/
@[expose] noncomputable def nativePositionShellP_withContacts_of_mass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (κ ρ : ℝ)
    (W : NativePositionPlaneWords labels κ ρ ((2 : ℝ)^j)⁻¹)
    (hMass :
      let R := ((2 : ℝ)^j)⁻¹/2
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j
        (fun m => (W m).val) (nativePositionPrescribedContacts D g w (j+1))
      ∀ m, nativeJetPlaneFamilyMass (new.degree m) κ ρ R R (new.directions m) (rows m) < ⊤) :
    NativePositionPlaneWords (nativePositionShellWordLabels labels nativePositionLocalWordLabels)
      κ ρ (((2 : ℝ)^j)⁻¹/2) :=
  nativePositionShellP_of_mass labels nativePositionLocalWordLabels D g j κ ρ W
    (nativePositionPrescribedContacts D g w (j+1)) hMass

/-- At zero coupling the stored marked contact is the unit density in
receiving units. Its positive mass prevents an `A‖g‖`
bound for the full plane family. -/
theorem nativePositionPlaneShell_markedMass_pos_at_zero
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (j : ℕ) (κ ρ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (W : NativePositionWords labels) :
    let R := ((2 : ℝ)^j)⁻¹/2
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsP labels nativePositionLocalWordLabels D 0 j
      W (nativePositionPrescribedContacts D 0 w (j+1))
    0 < nativeJetPlaneFamilyMass (new.degree 1) κ ρ R R (new.directions 1) (rows 1) := by
  intro R new rows
  let β : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
  let l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 := .contact β
  let a := nativePositionPrescribedMarkedContacts D 0 w (j+1) β
  have hRadius : 0 < R := by dsimp [R]; positivity
  have ha : a ≠ 0 := by
    have hs := packet7Radius_pos D
    have hd := (packet7C3Parameters D).sqrtDisc_pos
    have hDen : (((packet7InitialRadius D/2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (half_pos hs) hd).ne'
    simp only [a, nativePositionPrescribedMarkedContacts, β,
      nativeDivisor_zero_coupling, packet7C3ComplexOutgoingDensity_zero_coupling, mul_one]
    split_ifs with h
    · exact div_ne_zero one_ne_zero hDen
    · exact (h rfl).elim
  have hTerms :
      nativeJetPlaneFamilyMass (new.degree 1) κ ρ R R (new.directions 1) (rows 1) ≥
        ENNReal.ofReal (ρ^2 * (Real.sqrt R)^2 * R^(ordinaryJetOrder (fun _ : Fin 2 => []) + 1) / R^2) *
          ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
            ∂(VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) a).variation :=
    by
      unfold nativeJetPlaneFamilyMass
      exact ENNReal.le_tsum (f := fun k =>
        ENNReal.ofReal (ρ^(new.degree 1 k) * (Real.sqrt R)^(new.degree 1 k) *
          R^(ordinaryJetOrder (new.directions 1 k) + 1) / R^2) *
          ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(rows 1 k).variation) l
  have hSpatial :
      ‖a‖ₑ ≤ ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
        ∂(VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) a).variation := by
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, smul_eq_mul]
    have hw : Measurable (fun x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ =>
        referencePlanar_steinerWeight κ (R • x)) :=
      (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul R)
    rw [lintegral_dirac' _ hw]
    exact le_mul_of_one_le_right' (referencePlanar_steinerWeight_one_le κ hκ _)
  refine lt_of_lt_of_le ?_ ((mul_le_mul' le_rfl hSpatial).trans hTerms)
  refine pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_ne_zero_iff.mpr (norm_pos_iff.mpr ha)

end TiltedIsing.Impl.Reference.Packet7R1
