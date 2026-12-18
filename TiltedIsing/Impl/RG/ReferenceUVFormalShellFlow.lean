-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic

/-! # Formal shell composition in the coupling variable

A normalized integration acts linearly on each coefficient.
Formal exponentiation reverses the formal logarithm of the partition
series, so successive shell integrations can be composed at the action
level. No radius of analyticity is needed for this identity.
-/

public section

namespace TiltedIsing.Impl.RG

open PowerSeries

/-- An additive integration applied to each formal coupling coefficient. -/
@[expose] noncomputable def referenceUV_couplingSeriesMap {A B : Type*} [Semiring A] [Semiring B]
    (G : A →+ B) (Z : PowerSeries A) : PowerSeries B :=
  PowerSeries.mk (fun n => G (coeff n Z))

theorem referenceUV_couplingSeriesMap_constantCoeff {A B : Type*} [Semiring A] [Semiring B]
    (G : A →+ B) (Z : PowerSeries A) :
    constantCoeff (referenceUV_couplingSeriesMap G Z) = G (constantCoeff Z) := by
  rw [← coeff_zero_eq_constantCoeff_apply, referenceUV_couplingSeriesMap,
    coeff_mk, coeff_zero_eq_constantCoeff_apply]

theorem referenceUV_couplingSeriesMap_comp {A B C : Type*}
    [Semiring A] [Semiring B] [Semiring C]
    (D : B →+ C) (G : A →+ B) (Z : PowerSeries A) :
    referenceUV_couplingSeriesMap D (referenceUV_couplingSeriesMap G Z) =
      referenceUV_couplingSeriesMap (D.comp G) Z := by
  ext n
  simp [referenceUV_couplingSeriesMap]

/-- Formal exponential of a coupling series with zero constant term. -/
@[expose] noncomputable def referenceUV_formalExp {A : Type*} [CommRing A] [Algebra ℚ A]
    (V : PowerSeries A) : PowerSeries A :=
  (PowerSeries.exp A).subst V

/-- Formal action of a partition series with unit constant term. -/
@[expose] noncomputable def referenceUV_formalLog {A : Type*} [CommRing A] [Algebra ℚ A]
    (Z : PowerSeries A) : PowerSeries A :=
  PowerSeries.logOf Z

theorem referenceUV_formalExp_constantCoeff {A : Type*} [CommRing A] [Algebra ℚ A]
    {V : PowerSeries A} (hV : constantCoeff V = 0) :
    constantCoeff (referenceUV_formalExp V) = 1 := by
  rw [referenceUV_formalExp, constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hV,
    constantCoeff_exp, map_one]

/-- A formal logarithm followed by the formal exponential yields the
same partition series at every coefficient. -/
theorem referenceUV_formalExp_formalLog {A : Type*} [CommRing A] [Algebra ℚ A]
    {Z : PowerSeries A} (hZ : constantCoeff Z = 1) :
    referenceUV_formalExp (referenceUV_formalLog Z) = Z := by
  have hzero : constantCoeff (Z-1) = 0 := by simp [hZ]
  have h := HasSubst.of_constantCoeff_zero hzero
  change ((PowerSeries.exp A).subst ((PowerSeries.log A).subst (Z-1))) = _
  rw [← subst_comp_subst_apply (HasSubst.log (A := A)) h,
    subst_exp_log, ← coe_substAlgHom h, map_add, map_one, coe_substAlgHom h, subst_X h]
  ring

/-- A shell step of the formal action in the even coefficient ring. -/
@[expose] noncomputable def referenceUV_formalShellStep {A B : Type*}
    [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (G : A →+ B) (V : PowerSeries A) : PowerSeries B :=
  referenceUV_formalLog (referenceUV_couplingSeriesMap G (referenceUV_formalExp V))

/-- The formal action integrates in two stages when the corresponding
partition integrations compose. Unit preservation is needed at the
intermediate integration, where the logarithm is taken. -/
theorem referenceUV_formalShellStep_comp_of_map_one {A B C : Type*}
    [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] [CommRing C] [Algebra ℚ C]
    (D : B →+ C) (G : A →+ B) (hG : G 1 = 1)
    {V : PowerSeries A} (hV : constantCoeff V = 0) :
    referenceUV_formalShellStep D (referenceUV_formalShellStep G V) =
      referenceUV_formalShellStep (D.comp G) V := by
  have hconst :
      constantCoeff (referenceUV_couplingSeriesMap G (referenceUV_formalExp V)) = 1 := by
    rw [referenceUV_couplingSeriesMap_constantCoeff, referenceUV_formalExp_constantCoeff hV, hG]
  unfold referenceUV_formalShellStep
  rw [referenceUV_formalExp_formalLog hconst, referenceUV_couplingSeriesMap_comp]

end TiltedIsing.Impl.RG
