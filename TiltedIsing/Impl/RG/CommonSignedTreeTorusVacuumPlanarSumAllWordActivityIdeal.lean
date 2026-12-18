-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledMap
public import Mathlib.RingTheory.PowerSeries.Basic
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldActivityNilpotence
import Mathlib.Tactic

/-! # The exterior augmentation ideal in arbitrary labelled activity order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann PowerSeries
open scoped FirstSourceGaussianBanach

/-- A formal activity series in the kernel of the labelled exterior
augmentation is nilpotent. Passing through a square-zero coefficient
extension doubles a sufficient exponent. -/
theorem allWord_activity_isNilpotent_of_augmentationZero
    {n : ℕ} (m : ℕ) (q : PowerSeries (AllWordLabelledJet (Algebra n) m))
    (h : PowerSeries.map (allWordLabelledJetAlgebraMap
      (ExteriorAlgebra.algebraMapInv : Algebra n →ₐ[ℂ] ℂ) m).toRingHom q = 0) :
    IsNilpotent q := by
  induction m with
  | zero =>
    let q' : PowerSeries (Algebra n) := q
    apply fieldActivityExterior_isNilpotent q'
    intro i
    let ε : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    have h' : PowerSeries.map ε.toRingHom q' = 0 := h
    have hi := congrArg (coeff i) h'
    simpa only [coeff_map,map_zero,AlgHom.toRingHom_eq_coe,RingHom.coe_coe] using hi
  | succ m ih =>
    let B := AllWordLabelledJet (Algebra n) m
    let Q : PowerSeries (TrivSqZeroExt B B) := q
    apply fieldActivity_isNilpotent_of_fst Q
    let q' := PowerSeries.map (TrivSqZeroExt.fstHom ℂ B B).toRingHom Q
    apply ih q'
    apply PowerSeries.ext
    intro i
    let a (t : PowerSeries (AllWordLabelledJet ℂ (m+1))) :
        TrivSqZeroExt (AllWordLabelledJet ℂ m) (AllWordLabelledJet ℂ m) := coeff i t
    have hi := congrArg (fun t => (a t).fst) h
    simp only [a,coeff_map,map_zero,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
      TrivSqZeroExt.fstHom_apply,q',Q,allWordLabelledJetAlgebraMap] at hi ⊢
    exact hi

end TiltedIsing.Impl.RG.Packet3

