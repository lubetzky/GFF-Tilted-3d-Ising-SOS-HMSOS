-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellArea
public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! # Euclidean lifts of the Fourier-torus cell integrals -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory Set

local notation "P" => (2 * Real.pi)

/-- The quotient projection from the real momentum plane. -/
@[expose] noncomputable def rgFourierProjection (x : ℝ × ℝ) : FourierTorus :=
  ((x.1 : AddCircle P), (x.2 : AddCircle P))

private theorem rgFourierProjection_injOn (u v : ℝ) :
    InjOn rgFourierProjection (Ioc u (u + P) ×ˢ Ioc v (v + P)) := by
  letI : Fact (0 < P) := ⟨Real.two_pi_pos⟩
  intro a ha b hb hab
  exact Prod.ext
    ((AddCircle.coe_eq_coe_iff_of_mem_Ioc ha.1 hb.1).mp (congrArg Prod.fst hab))
    ((AddCircle.coe_eq_coe_iff_of_mem_Ioc ha.2 hb.2).mp (congrArg Prod.snd hab))

/-- Transfer a reciprocal cell integral to its real parallelogram
(the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). The box condition allows any fundamental lift
containing the parallelogram, including one straddling the seam of the
fixed Brillouin square. This uses the Haar normalization of total
mass `(2π)^2` on the Fourier torus. -/
theorem rgIntegral_centeredFourierCell_eq_realLift (B : RGPeriodBasis)
    (z : ℝ × ℝ) (u v : ℝ) (f : FourierTorus → ℝ) (hf : Measurable f)
    (hbox : ((fun e => z + rgCenteredReciprocalLinear B e) '' rgCenteredCellCoordinates) ⊆
      Ioc u (u + P) ×ˢ Ioc v (v + P)) :
    letI : Fact (0 < P) := ⟨Real.two_pi_pos⟩
    (∫ k in rgCenteredFourierCell B (rgFourierProjection z), f k) =
      ∫ x in ((fun e => z + rgCenteredReciprocalLinear B e) '' rgCenteredCellCoordinates),
        f (rgFourierProjection x) := by
  letI : Fact (0 < P) := ⟨Real.two_pi_pos⟩
  let Q := Ioc u (u + P) ×ˢ Ioc v (v + P)
  let S := (fun e => z + rgCenteredReciprocalLinear B e) '' rgCenteredCellCoordinates
  let C := rgCenteredFourierCell B (rgFourierProjection z)
  have hvol : ((volume : Measure ℝ).restrict (Ioc u (u + P))).prod
      (volume.restrict (Ioc v (v + P))) = (volume : Measure (ℝ × ℝ)).restrict Q := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmp := (AddCircle.measurePreserving_mk P u).prod (AddCircle.measurePreserving_mk P v)
  rw [hvol, ← Measure.volume_eq_prod] at hmp
  change MeasurePreserving rgFourierProjection (volume.restrict Q) volume at hmp
  have himage : rgFourierProjection '' S = C := by
    rw [show S = (fun e => z + rgCenteredReciprocalLinear B e) '' rgCenteredCellCoordinates from rfl,
      image_image]
    unfold C rgCenteredFourierCell
    congr 1
    funext e
    have he := rgCenteredReciprocalLinear_coe B e
    change rgFourierProjection (z + rgCenteredReciprocalLinear B e) =
      rgFourierProjection z + rgCenteredCellDisplacement B e
    rw [← he]
    apply Prod.ext <;> simp [rgFourierProjection]
  have hpre : rgFourierProjection ⁻¹' C ∩ Q = S := by
    ext x
    constructor
    · rintro ⟨hx, hxQ⟩
      have hx' : rgFourierProjection x ∈ rgFourierProjection '' S := himage ▸ hx
      obtain ⟨y, hy, hyx⟩ := hx'
      exact rgFourierProjection_injOn u v hxQ (hbox hy) hyx.symm ▸ hy
    · intro hx
      refine ⟨?_, hbox hx⟩
      exact himage ▸ mem_image_of_mem rgFourierProjection hx
  have hC : MeasurableSet C := by
    have hpre' : MeasurableSet S := by
      have hdet : LinearMap.det (rgCenteredReciprocalLinear B) ≠ 0 := by
        intro hzero
        have hx := rgCenteredReciprocalCell_volume B
        rw [Measure.addHaar_image_linearMap, hzero] at hx
        simp only [abs_zero, ENNReal.ofReal_zero, zero_mul] at hx
        have hV : 0 < (rgPeriodBasisVolume B : ℝ) := by exact_mod_cast rgPeriodBasisVolume_pos B
        exact (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) hx.symm
      have hlin := LinearMap.continuous_of_finiteDimensional (rgCenteredReciprocalLinear B)
      have hinj := LinearMap.ker_eq_bot.mp (not_ne_iff.mp
        (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hdet))
      exact (measurableSet_Ico.prod measurableSet_Ico).image_of_continuousOn_injOn
        (continuous_const.add hlin).continuousOn
        (fun a _ b _ hab => hinj (add_left_cancel hab))
    have hπ : Continuous rgFourierProjection :=
      ((AddCircle.continuous_mk' _).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' _).comp continuous_snd)
    rw [← himage]
    exact hpre'.image_of_continuousOn_injOn hπ.continuousOn
      ((rgFourierProjection_injOn u v).mono hbox)
  have hmap : Measure.map rgFourierProjection (volume.restrict S) = volume.restrict C := by
    have hh := Measure.restrict_map (μ := volume.restrict Q) hmp.measurable hC
    rw [hmp.map_eq, Measure.restrict_restrict (hmp.measurable hC), hpre] at hh
    exact hh.symm
  change (∫ k, f k ∂volume.restrict C) = _
  rw [← hmap, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

end TiltedIsing.Impl.Transfer

