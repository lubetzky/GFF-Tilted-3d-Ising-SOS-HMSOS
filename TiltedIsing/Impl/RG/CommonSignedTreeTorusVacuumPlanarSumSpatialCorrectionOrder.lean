-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrder
import Mathlib.Tactic

/-! # The fixed correction order on the finite section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The even, positive ordered input words on the finite section through
the indicated complete-degree cutoff. -/
abbrev VacuumPlanarSpatialJetWord (V : Finset Pt) (cut : ℕ) :=
  Σ d : ↥((Finset.range (cut+1)).filter (fun n => 2 ≤ n ∧ Even n)),
    Fin d.val → JetLeg × V

/-- A generator in the given finite jet section, using the original
black-white order and the actual label of each leg. -/
@[expose] noncomputable def vacuumPlanarSpatial_jetGenerator
    {m : ℕ} {V : Finset Pt} (ix : Fin m ≃ JetLeg × V)
    (a : JetLeg × V) : GeneratorSpace m :=
  if a.1.1.val % 2 = 0 then blackVector (ix.symm a) else whiteVector (ix.symm a)

/-- The actual input exterior polynomial presented by the full ordered
words of its finite jet section. -/
@[expose] noncomputable def vacuumPlanarSpatial_rawPolynomial
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (U : Raw) : Algebra m :=
  ∑ a : VacuumPlanarSpatialJetWord V cut,
    (((a.1.val.factorial : ℕ) : ℂ)⁻¹ *
      U a.1.val (fun i => (a.2 i).1) (fun i => (a.2 i).2.val)) •
      ((List.ofFn a.2).map (fun x => ExteriorAlgebra.ι ℂ
        (vacuumPlanarSpatial_jetGenerator ix x))).prod

/-- The fixed-order BBF identity applied to the ordered spatial jet
polynomial. Its matrix is the actual finite section of the correction
pairing and both of its maps retain the same original generators. -/
theorem vacuumPlanarSpatial_correctionOrder_eq_logCoefficient
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (U : Raw) (r : ℕ) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let word (a : VacuumPlanarSpatialJetWord V cut) := List.ofFn a.2
    let c (a : VacuumPlanarSpatialJetWord V cut) :=
      (((a.1.val.factorial : ℕ) : ℂ)⁻¹ *
        U a.1.val (fun i => (a.2 i).1) (fun i => (a.2 i).2.val))
    let v := vacuumPlanarSpatial_jetGenerator ix
    finiteVolumeBBFOrderPolynomial C word c
        (fun a => decide (a.1.1.val % 2 = 0)) ix.symm ix.symm v r =
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries
          ((externalCovarianceFunctional C).comp
            (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap)
          (vacuumPlanarSpatial_rawPolynomial V cut ix U)) (r + 1) := by
  intro C word c v
  have hv (x : JetLeg × V) :
      (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m) (v x) =
        if decide (x.1.1.val % 2 = 0) then blackVector (ix.symm x)
          else whiteVector (ix.symm x) := by
    simp only [LinearMap.id_apply, v, vacuumPlanarSpatial_jetGenerator, decide_eq_true_eq]
  have heven (a : VacuumPlanarSpatialJetWord V cut) : Even (word a).length := by
    rw [show (word a).length = a.1.val by simp [word]]
    exact ((Finset.mem_filter.mp a.1.property).2).2
  exact finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_wordSum
    C LinearMap.id LinearMap.id (vacuumPlanarSpatial_rawPolynomial V cut ix U)
    word c v (fun a => decide (a.1.1.val % 2 = 0)) ix.symm ix.symm hv heven rfl r

end TiltedIsing.Impl.RG.Packet3

