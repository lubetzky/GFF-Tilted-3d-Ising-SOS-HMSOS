-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBasedReadout
import Mathlib.Tactic

/-! # Reading the centred mixed logarithm from a scalar source jet -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Once the scalar activity series has been exponentiated in the
labelled source algebra, the mixed coefficient is the ordered
derivative of the based logarithm. The readout keeps its factor
one half, including when the two directions coincide. -/
theorem vacuumPlanarSpatial_labelledJet_basedLog_of_exp
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (f : A → ℂ) (x u v : A) (hf : AnalyticAt ℂ f x)
    (L : VacuumPlanarSpatialLabelledJet ℂ)
    (hL : vacuumPlanarSpatial_labelledJet f x u v = NormedSpace.exp L) :
    (2 : ℂ)⁻¹ * sourceDirectionalDerivative [u,v] (fun t => Complex.log (f t / f x)) x =
      (2 : ℂ)⁻¹ * L.snd.snd := by
  let e := Complex.exp L.fst.fst
  have h₀ : f x = e := by
    have h : f x = (NormedSpace.exp L).fst.fst :=
      congrArg (fun z : VacuumPlanarSpatialLabelledJet ℂ => z.fst.fst) hL
    rw [h, TrivSqZeroExt.fst_exp, TrivSqZeroExt.fst_exp, ← Complex.exp_eq_exp_ℂ]
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hu : sourceDirectionalDerivative [u] f x = e * L.snd.fst := by
    have h : sourceDirectionalDerivative [u] f x = (NormedSpace.exp L).snd.fst :=
      congrArg (fun z : VacuumPlanarSpatialLabelledJet ℂ => z.snd.fst) hL
    rw [h, TrivSqZeroExt.snd_exp, smul_eq_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_exp,
      ← Complex.exp_eq_exp_ℂ]
  have hv : sourceDirectionalDerivative [v] f x = e * L.fst.snd := by
    have h : sourceDirectionalDerivative [v] f x = (NormedSpace.exp L).fst.snd :=
      congrArg (fun z : VacuumPlanarSpatialLabelledJet ℂ => z.fst.snd) hL
    rw [h, TrivSqZeroExt.fst_exp, TrivSqZeroExt.snd_exp, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]
  have huv : sourceDirectionalDerivative [u,v] f x = e * (L.snd.snd + L.fst.snd * L.snd.fst) := by
    have h : sourceDirectionalDerivative [u,v] f x = (NormedSpace.exp L).snd.snd :=
      congrArg (fun z : VacuumPlanarSpatialLabelledJet ℂ => z.snd.snd) hL
    rw [h, TrivSqZeroExt.snd_exp, smul_eq_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
      op_smul_eq_mul, TrivSqZeroExt.fst_exp, TrivSqZeroExt.snd_exp, smul_eq_mul,
      ← Complex.exp_eq_exp_ℂ]
    change e * L.snd.snd + (e * L.fst.snd) * L.snd.fst = e * (L.snd.snd + L.fst.snd * L.snd.fst)
    ring
  rw [vacuumPlanar_basedLog_directional_two_of_analyticAt hf (h₀.trans_ne he), h₀, hu, hv, huv]
  field_simp [he]
  ring

end TiltedIsing.Impl.RG.Packet3

