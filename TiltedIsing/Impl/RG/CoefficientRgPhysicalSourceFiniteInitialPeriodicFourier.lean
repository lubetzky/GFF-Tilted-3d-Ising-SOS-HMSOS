-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusSymbolFourier
import TiltedIsing.Impl.RG.FirstIntegrationExternalProfileBounds

/-! # Fourier inversion for periodic ultraviolet multipliers

The finite-size comparison in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] samples the actual
periodic multipliers of the first integration. The moving fast symbol may
be nonzero at the boundary of the momentum square.
-/

public section

open MeasureTheory Set
open scoped FourierTransform

namespace TiltedIsing.Impl.RG

private theorem periodicUnitChart_lift_coe (f : (Fin 2 → ℝ) → ℂ)
    (hper : ∀ (x : Fin 2 → ℝ) (n : Fin 2 → ℤ), f (x + fun i => (n i : ℝ)) = f x)
    (x : Fin 2 → ℝ) :
    infraredCentralTorusLift f (fun i => (x i : UnitAddCircle)) = f x := by
  classical
  have hinteger (i : Fin 2) :
      ∃ n : ℤ, infraredCentralRep (x i : UnitAddCircle) - x i = (n : ℝ) := by
    have he : (infraredCentralRep (x i : UnitAddCircle) : UnitAddCircle) =
        (x i : UnitAddCircle) := AddCircle.coe_equivIoc
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ at he
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq_iff_sub_mem.mp he)
    exact ⟨n, by simpa using hn.symm⟩
  choose n hn using hinteger
  have heq : (fun i => infraredCentralRep (x i : UnitAddCircle)) =
      x + fun i => (n i : ℝ) := by
    funext i
    exact sub_eq_iff_eq_add'.mp (hn i)
  unfold infraredCentralTorusLift
  rw [heq, hper]

private theorem periodicUnitChart_lift_continuous {f : (Fin 2 → ℝ) → ℂ}
    (hf : Continuous f)
    (hper : ∀ (x : Fin 2 → ℝ) (n : Fin 2 → ℤ), f (x + fun i => (n i : ℝ)) = f x) :
    Continuous (infraredCentralTorusLift f) := by
  let Q : (Fin 2 → Icc (-(1 / 2 : ℝ)) (1 / 2)) → UnitAddTorus (Fin 2) :=
    fun x i => ((x i).1 : UnitAddCircle)
  have hQc : Continuous Q := by
    exact continuous_pi fun i =>
      (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp (continuous_apply i))
  have hQs : Function.Surjective Q := by
    intro x
    let y := fun i => AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (x i)
    refine ⟨fun i => ⟨(y i).1, (y i).2.1.le, by have := (y i).2.2; linarith⟩, ?_⟩
    funext i
    exact AddCircle.coe_equivIoc
  rw [(Topology.IsQuotientMap.of_surjective_continuous hQs hQc).continuous_iff]
  have heq : infraredCentralTorusLift f ∘ Q = fun x => f (fun i => (x i).1) :=
    funext fun x => periodicUnitChart_lift_coe f hper _
  rw [heq]
  exact hf.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))

private theorem periodicUnitChart_fourierCoeff (f : ℝ × ℝ → ℂ)
    (hper : ∀ (x : Fin 2 → ℝ) (n : Fin 2 → ℤ),
      infraredUnitChart f (x + fun i => (n i : ℝ)) = infraredUnitChart f x)
    (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (infraredCentralTorusLift (infraredUnitChart f)) n =
      normalizedFourierInverse f (-(n 0), -(n 1)) := by
  classical
  let O : Set (Fin 2 → ℝ) := univ.pi fun _ => Ioo (-(1 / 2 : ℝ)) (1 / 2)
  let g : ℝ × ℝ → ℂ := fun p =>
    if |p.1| < Real.pi ∧ |p.2| < Real.pi then f p else 0
  have hchart (x : Fin 2 → ℝ) :
      (|2 * Real.pi * x 0| < Real.pi ∧ |2 * Real.pi * x 1| < Real.pi) ↔ x ∈ O := by
    simp only [O, mem_univ_pi, mem_Ioo, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    have h (r : ℝ) : 2 * Real.pi * |r| < Real.pi ↔ -(1 / 2 : ℝ) < r ∧ r < 1 / 2 := by
      calc
        _ ↔ 2 * Real.pi * |r| < (2 * Real.pi) * (1 / 2) := by
          rw [show (2 * Real.pi) * (1 / 2) = Real.pi by ring]
        _ ↔ _ := by
          rw [mul_lt_mul_iff_right₀ (show 0 < 2 * Real.pi by positivity), abs_lt]
    rw [h, h]
    exact ⟨fun hx i => by fin_cases i; exacts [hx.1, hx.2],
      fun hx => ⟨hx 0, hx 1⟩⟩
  have hz (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) : infraredUnitChart g x = 0 := by
    obtain ⟨i, hi⟩ := hx
    have hout : x ∉ O := by
      intro h
      have hlt := mem_univ_pi.mp h i
      exact (not_lt_of_ge hi) (abs_lt.mpr hlt)
    exact ite_eq_right (mt (hchart x).mp hout)
  have hc :
      UnitAddTorus.mFourierCoeff (infraredCentralTorusLift (infraredUnitChart f)) n =
        UnitAddTorus.mFourierCoeff (infraredCentralTorusLift (infraredUnitChart g)) n := by
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => -(1 / 2 : ℝ)),
      UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => -(1 / 2 : ℝ))]
    have hset : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} =ᵐ[volume] O := by
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
      rw [show {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)} =
        univ.pi (fun _ : Fin 2 => Ioc (-(1 / 2 : ℝ)) (1 / 2)) by ext x; simp]
      dsimp [O]
      rw [volume_pi]
      exact Measure.univ_pi_Ioc_ae_eq_Icc.trans Measure.univ_pi_Ioo_ae_eq_Icc.symm
    rw [Measure.restrict_congr_set hset]
    apply integral_congr_ae
    have hO : MeasurableSet O :=
      MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ioo)
    filter_upwards [ae_restrict_mem hO] with x hx
    rw [periodicUnitChart_lift_coe _ hper, infraredCentralTorusLift_coe _ hz]
    · simp only [infraredUnitChart, g, ite_eq_left ((hchart x).mpr hx)]
    · exact fun i => Ioo_subset_Icc_self (mem_univ_pi.mp hx i)
  rw [hc, infraredUnitChart_fourierCoeff _ hz]
  have hout (p : ℝ × ℝ) (hp : p ∉ momentumSquare) : g p = 0 := by
    apply ite_eq_right
    intro h
    exact hp ⟨Ioo_subset_Icc_self (abs_lt.mp h.1), Ioo_subset_Icc_self (abs_lt.mp h.2)⟩
  rw [← show normalizedFourierInverse g (-(n 0), -(n 1)) =
    shellInverseFourierInterpolation g (-(n 0 : ℝ), -(n 1 : ℝ)) by
      simpa only [Int.cast_neg] using firstIntegration_normalizedInverse_eq g hout (-(n 0), -(n 1))]
  unfold normalizedFourierInverse
  congr 1
  apply integral_congr_ae
  have hbox : momentumSquare =ᵐ[volume.prod volume]
      (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi) := by
    exact Measure.set_prod_ae_eq (Ioo_ae_eq_Icc (μ := volume)).symm
      (Ioo_ae_eq_Icc (μ := volume)).symm
  filter_upwards [hbox] with p hp
  by_cases h : p ∈ momentumSquare
  · have hi := hp.mp h
    simp [g, h, abs_lt.mpr hi.1, abs_lt.mpr hi.2]
  · simp [h]

/-- A continuous periodic symbol is recovered at every momentum from its
absolutely summable lattice inverse transform. -/
theorem periodicSymbol_lattice_fourier (f : ℝ × ℝ → ℂ) (hf : Continuous f)
    (hper : ∀ (k : ℝ × ℝ) (m n : ℤ),
      f (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) = f k)
    (hs : Summable (normalizedFourierInverse f)) (p : ℝ × ℝ) :
    (∑' z : ℤ × ℤ, normalizedFourierInverse f z *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) = f p := by
  let F := infraredUnitChart f
  have hF : Continuous F := hf.comp (by fun_prop)
  have hperiod (x : Fin 2 → ℝ) (n : Fin 2 → ℤ) : F (x + fun i => (n i : ℝ)) = F x := by
    simpa only [F, infraredUnitChart, Pi.add_apply, Prod.mk_add_mk, mul_add] using
      hper (2 * Real.pi * x 0, 2 * Real.pi * x 1) (n 0) (n 1)
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    (finTwoArrowEquiv ℤ).trans (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ))
  have heq (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff (infraredCentralTorusLift F) n =
        normalizedFourierInverse f (e n) :=
    periodicUnitChart_fourierCoeff f hperiod n
  have hsum : Summable (UnitAddTorus.mFourierCoeff (infraredCentralTorusLift F)) := by
    rw [show UnitAddTorus.mFourierCoeff (infraredCentralTorusLift F) =
      fun n => normalizedFourierInverse f (e n) from funext heq]
    exact e.summable_iff.mpr hs
  let P : C(UnitAddTorus (Fin 2), ℂ) := ⟨_, periodicUnitChart_lift_continuous hF hperiod⟩
  let u : Fin 2 → ℝ := ![p.1 / (2 * Real.pi), p.2 / (2 * Real.pi)]
  have h := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (f := P) hsum (fun i => (u i : UnitAddCircle))).tsum_eq
  have hval : P (fun i => (u i : UnitAddCircle)) = f p := by
    change infraredCentralTorusLift F (fun i => (u i : UnitAddCircle)) = _
    rw [periodicUnitChart_lift_coe _ hperiod]
    dsimp [F, infraredUnitChart, u]
    congr 1
    all_goals field_simp
  rw [hval] at h
  have hphase (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourier n (fun i => (u i : UnitAddCircle)) =
        Complex.exp (-Complex.I * (momentumPairing p ((e n).1, (e n).2) : ℂ)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
      fourier_coe_apply, div_one, Complex.ofReal_one]
    rw [← Complex.exp_add]
    congr 1
    simp [u, e, finTwoArrowEquiv, momentumPairing]
    field_simp
    ring
  change (∑' n, UnitAddTorus.mFourierCoeff (infraredCentralTorusLift F) n •
    UnitAddTorus.mFourier n (fun i => (u i : UnitAddCircle))) = f p at h
  simp only [heq, hphase, smul_eq_mul] at h
  exact (e.tsum_eq _).symm.trans h

end TiltedIsing.Impl.RG
