-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.LabelledContacts
import Mathlib.Tactic

/-! # The guarded torus and plane shells on finite position measures -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

variable {I C : Fin 2 → Type*}

/-- The pair of finite-mass position families used at a comparison
period. Both use the selected square-coordinate convention. -/
abbrev NativePositionPeriodWords (labels : NativePositionWordLabels I) (T κ ρ R : ℝ) :=
  ∀ m, nativeJetFiniteFamilies m.val (labels.degree m) T κ ρ R R (labels.directions m)

/-- A plane input has finite mass in the full plane weight and does
not depend on the comparison period. -/
abbrev NativePositionPlaneWords (labels : NativePositionWordLabels I) (κ ρ R : ℝ) :=
  ∀ m : Fin 2,
    { U : (l : I m) → MeasureTheory.VectorMeasure
        ((Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ //
      nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m) U < ⊤ }

/-- The actual torus shell on a finite-mass input with summable
outgoing rows. The value retains all the signed position measures. -/
@[expose] noncomputable def nativePositionShellT_of_mass
    (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U : NativePositionPeriodWords labels ((packet7InitialRadius D/2)*L) κ ρ ((2 : ℝ)^j)⁻¹)
    (finiteContacts : ∀ m, C m → ℂ)
    (hMass :
      let R := ((2 : ℝ)^j)⁻¹/2
      let T := (packet7InitialRadius D/2)*L
      let new := nativePositionShellWordLabels labels contacts
      let rows := nativePositionShellRowsT labels contacts D g j L (fun m => (U m).val) finiteContacts
      ∀ m, nativeJetFamilyMass (new.degree m) T κ ρ R R (new.directions m) (rows m) < ⊤) :
    NativePositionPeriodWords (nativePositionShellWordLabels labels contacts)
      ((packet7InitialRadius D/2)*L) κ ρ (((2 : ℝ)^j)⁻¹/2) :=
  fun m =>
    ⟨nativePositionShellRowsT labels contacts D g j L (fun n => (U n).val) finiteContacts m,
      by
        change nativeJetFamilyMassAt _ _ _ _ _ _ _ _ < ⊤
        rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out :
          0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
        exact hMass m⟩

/-- The actual plane shell on a finite plane input with summable
outgoing rows. Only the subsequent comparison embedding uses a period. -/
@[expose] noncomputable def nativePositionShellP_of_mass
    (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ)
    (W : NativePositionPlaneWords labels κ ρ ((2 : ℝ)^j)⁻¹)
    (prescribedContacts : ∀ m, C m → ℂ)
    (hMass :
      let R := ((2 : ℝ)^j)⁻¹/2
      let new := nativePositionShellWordLabels labels contacts
      let rows := nativePositionShellRowsP labels contacts D g j (fun m => (W m).val) prescribedContacts
      ∀ m, nativeJetPlaneFamilyMass (new.degree m) κ ρ R R (new.directions m) (rows m) < ⊤) :
    NativePositionPlaneWords (nativePositionShellWordLabels labels contacts) κ ρ (((2 : ℝ)^j)⁻¹/2) :=
  fun m => ⟨nativePositionShellRowsP labels contacts D g j (fun n => (W n).val) prescribedContacts m, hMass m⟩

/-- Embed both plane sectors in the comparison carrier at any period
by evaluating the weight on the quotient. -/
@[expose] noncomputable def nativePositionPlaneWordsAtPeriod
    (labels : NativePositionWordLabels I) (T κ ρ R : ℝ) (hκ : 0 ≤ κ)
    (W : NativePositionPlaneWords labels κ ρ R) : NativePositionPeriodWords labels T κ ρ R :=
  fun m => nativeJetPlaneFamilyAtPeriod (labels.degree m)
    (fun l => ⟨.inl ⟨0, labels.positive m l⟩⟩) T κ ρ R R hκ (labels.directions m) (W m).val (W m).property

/-- A finite set of local contact amplitudes has finite mass in the
torus comparison weight, with each amplitude stored at the common pin. -/
theorem nativePositionContactAtoms_torus_mass_lt_top
    (labels : NativePositionWordLabels C) (amplitude : ∀ m, C m → ℂ) (m : Fin 2)
    [Finite (C m)] (T κ ρ R : ℝ) [Fact (0 < R*T)] :
    nativeJetFamilyMass (labels.degree m) T κ ρ R R (labels.directions m)
      (nativePositionContactAtoms labels amplitude m) < ⊤ := by
  classical
  let := Fintype.ofFinite (C m)
  rw [nativeJetFamilyMass, tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro l _
  rw [nativePositionContactAtoms, nativeJetMass_dirac_contact ⟨.inl ⟨0, labels.positive m l⟩⟩]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top

/-- The same finite contact labels have finite plane mass. -/
theorem nativePositionContactAtoms_plane_mass_lt_top
    (labels : NativePositionWordLabels C) (amplitude : ∀ m, C m → ℂ) (m : Fin 2)
    [Finite (C m)] (κ ρ R : ℝ) :
    nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m)
      (nativePositionContactAtoms labels amplitude m) < ⊤ := by
  classical
  let := Fintype.ofFinite (C m)
  rw [nativeJetPlaneFamilyMass, tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro l _
  let : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m l⟩⟩
  have hMeas : Measurable (fun x : (Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ =>
      referencePlanar_steinerWeight κ (R • x)) :=
    (referencePlanar_steinerWeight_measurable _).comp (measurable_const_smul _)
  rw [nativePositionContactAtoms, VectorMeasure.variation_dirac, lintegral_smul_measure,
    lintegral_dirac' _ hMeas, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)

end TiltedIsing.Impl.Reference.Packet7R1
