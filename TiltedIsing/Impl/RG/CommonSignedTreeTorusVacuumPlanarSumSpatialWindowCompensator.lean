-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterOnsite
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialRawDegrees
import Mathlib.Tactic

/-! # The original compensator as a matrix on the actual finite section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

/-- The finite matrix of actual localized compensator entries, with the
black variable first in each onsite pair. -/
@[expose] noncomputable def vacuumPlanarSpatial_windowCompensator
    {m : ℕ} (P : PhysicalDispersionSetup) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ j : Fin 2 × Option (Fin 2), ∑ x : V,
    Matrix.single (ix.symm ((jetBlackLabel j.1,JetMultiIndex.zero),x))
      (ix.symm ((jetWhiteLabel j.1,j.2.elim JetMultiIndex.zero JetMultiIndex.unit),x))
      (lastMode_compensatingJetCoefficient P j.1 j.2)

private theorem vacuumPlanarSpatial_bilinearForm_sum {m : ℕ} {I : Type*} (S : Finset I)
    (M : I → Matrix (Fin m) (Fin m) ℂ) :
    bilinearForm m (∑ i ∈ S, M i) = ∑ i ∈ S, bilinearForm m (M i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bilinearForm]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bilinearForm_add, ih]

/-- The bilinear form of the section matrix is the onsite term of the
ordered exterior dictionary. The coefficient carries no extra copy of
the quadratic factorial. -/
theorem vacuumPlanarSpatial_windowCompensator_bilinearForm
    {m : ℕ} (P : PhysicalDispersionSetup) (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) :
    bilinearForm m (vacuumPlanarSpatial_windowCompensator P V ix) =
      ∑ j : Fin 2 × Option (Fin 2), ∑ x : V,
        lastMode_compensatingJetCoefficient P j.1 j.2 • ExteriorAlgebra.ιMulti ℂ 2
          (fun i => vacuumPlanarSpatial_jetGenerator ix
            (jetQuadraticWord j.1 (j.2.elim JetMultiIndex.zero JetMultiIndex.unit) i,x)) := by
  classical
  simp only [vacuumPlanarSpatial_windowCompensator, vacuumPlanarSpatial_bilinearForm_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  let c := lastMode_compensatingJetCoefficient P j.1 j.2
  let a := j.2.elim JetMultiIndex.zero JetMultiIndex.unit
  let b := ix.symm ((jetBlackLabel j.1,JetMultiIndex.zero),x)
  let w := ix.symm ((jetWhiteLabel j.1,a),x)
  have hv : (fun i => vacuumPlanarSpatial_jetGenerator ix (jetQuadraticWord j.1 a i,x)) =
      ![blackVector b,whiteVector w] := by
    funext i
    fin_cases i <;> simp [vacuumPlanarSpatial_jetGenerator, jetQuadraticWord, jetBlackLabel,
      jetWhiteLabel, b, w]
  rw [hv]
  have hEntry : bilinearForm m (Matrix.single b w c) = c • pair b w := by
    simp [bilinearForm, Matrix.single_apply, ite_and, ite_smul]
  change bilinearForm m (Matrix.single b w c) = c • ExteriorAlgebra.ιMulti ℂ 2 ![blackVector b,whiteVector w]
  rw [hEntry]
  change c • pair b w = c • ExteriorAlgebra.ιMulti ℂ 2 ![blackVector b,whiteVector w]
  rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_succ]
  simp only [List.ofFn_zero, List.prod_cons, List.prod_nil, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  rfl

end TiltedIsing.Impl.RG.Packet3

