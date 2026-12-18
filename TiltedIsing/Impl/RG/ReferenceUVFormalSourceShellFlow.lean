-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic

/-! # Formal shell flow with independent source variables

The constant coefficient is evaluated jointly at zero
coupling and zero sources. Independent source variables therefore
remain in the formal series throughout shell composition.
-/

public section

namespace TiltedIsing.Impl.RG

/-- Apply a linear integration (as an additive map) to every joint
coupling/source coefficient. -/
@[expose] def referenceUV_multivariateSeriesMap {σ A B : Type*} [Semiring A] [Semiring B]
    (G : A →+ B) (Z : MvPowerSeries σ A) : MvPowerSeries σ B :=
  fun a => G (MvPowerSeries.coeff a Z)

/-- Logarithm in all formal directions at unit joint constant. -/
@[expose] noncomputable def referenceUV_formalSourceLog {σ A : Type*}
    [CommRing A] [Algebra ℚ A] (Z : MvPowerSeries σ A) : MvPowerSeries σ A :=
  (PowerSeries.log A).subst (Z - 1)

/-- Exponential in all formal directions at zero joint constant. -/
@[expose] noncomputable def referenceUV_formalSourceExp {σ A : Type*}
    [CommRing A] [Algebra ℚ A] (V : MvPowerSeries σ A) : MvPowerSeries σ A :=
  (PowerSeries.exp A).subst V

theorem referenceUV_formalSourceExp_formalSourceLog {σ A : Type*}
    [CommRing A] [Algebra ℚ A] {Z : MvPowerSeries σ A}
    (hZ : Z.constantCoeff = 1) :
    referenceUV_formalSourceExp (referenceUV_formalSourceLog Z) = Z := by
  have hzero : (Z - 1).constantCoeff = 0 := by simp [hZ]
  have h := PowerSeries.HasSubst.of_constantCoeff_zero hzero
  unfold referenceUV_formalSourceLog referenceUV_formalSourceExp
  rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.log (A := A)) h,
    PowerSeries.subst_exp_log, ← PowerSeries.coe_substAlgHom h, map_add, map_one,
    PowerSeries.coe_substAlgHom h, PowerSeries.subst_X h]
  ring

/-- Integrate one log action in the ring of formal series in the
coupling and all source labels. -/
@[expose] noncomputable def referenceUV_formalSourceShellStep {σ A B : Type*}
    [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (G : A →+ B) (V : MvPowerSeries σ A) : MvPowerSeries σ B :=
  referenceUV_formalSourceLog (referenceUV_multivariateSeriesMap G (referenceUV_formalSourceExp V))

/-- Formal shell composition retains all source variables. In
particular the intermediate exponential is the partition series even
when its coefficient at zero coupling contains source terms. -/
theorem referenceUV_formalSourceShellStep_comp_of_map_one {σ A B C : Type*}
    [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] [CommRing C] [Algebra ℚ C]
    (D : B →+ C) (G : A →+ B) (hG : G 1 = 1)
    {V : MvPowerSeries σ A} (hV : V.constantCoeff = 0) :
    referenceUV_formalSourceShellStep D (referenceUV_formalSourceShellStep G V) =
      referenceUV_formalSourceShellStep (D.comp G) V := by
  have hmap : (referenceUV_multivariateSeriesMap G (referenceUV_formalSourceExp V)).constantCoeff =
      G (referenceUV_formalSourceExp V).constantCoeff := rfl
  have hconst : (referenceUV_multivariateSeriesMap G (referenceUV_formalSourceExp V)).constantCoeff =
      1 := by
    rw [hmap, referenceUV_formalSourceExp,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hV, PowerSeries.constantCoeff_exp, map_one, hG]
  unfold referenceUV_formalSourceShellStep
  rw [referenceUV_formalSourceExp_formalSourceLog hconst]
  rfl

end TiltedIsing.Impl.RG
