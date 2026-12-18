-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsWitnesses
public import TiltedIsing.Impl.Sector.FreeCentralSectorPartition
import TiltedIsing.Impl.RG.FatPatternPressure
import TiltedIsing.Impl.Sector.FreeCentralSectorPressureGradient
import TiltedIsing.Impl.RG.CoefficientRgCanonicalPressureGauge

/-! # A compact-uniform positive free partition pressure -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory
open scoped Classical Topology

private theorem freeSector_weightedSymbol (w : LiquidHoneycombWeights) (k : ℝ × ℝ) :
    kasteleynSymbol w k = w.a * freeDispersion
      (freeWeights (freeSectorDensityOfLiquidWeights w)) k := by
  rw [freeSectorDensityOfLiquidWeights_weights]
  simp [kasteleynSymbol, freeDispersion]
  field_simp [w.a_pos.ne']

private theorem freeSector_pressureGauge (w : LiquidHoneycombWeights) :
    freeDimerPressure w = Real.log w.a + freeSectorPressure (freeSectorDensityOfLiquidWeights w) := by
  let ρ := freeSectorDensityOfLiquidWeights w
  let μ := (volume.prod volume).restrict momentumSquare
  have he : (fun k => Real.log ‖kasteleynSymbol w k‖) =ᵐ[μ]
      (fun k => Real.log w.a + Real.log ‖freeDispersion (freeWeights ρ) k‖) := by
    filter_upwards [Dimers.kasteleynSymbol_ne_zero_ae_on_square w] with k hk
    have h : freeDispersion (freeWeights ρ) k ≠ 0 := by
      intro hz
      exact hk (by rw [freeSector_weightedSymbol w k, hz, mul_zero])
    rw [freeSector_weightedSymbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos w.a_pos, Real.log_mul w.a_pos.ne' (norm_ne_zero_iff.mpr h)]
  letI : IsFiniteMeasure μ := by
    unfold μ momentumSquare
    rw [← Measure.prod_restrict]
    infer_instance
  have hfun : Integrable (fun k => Real.log ‖freeDispersion (freeWeights ρ) k‖) μ := by
    have h := (kasteleynLogNorm_integrableOn_momentumSquare w).congr he
    convert h.sub (integrable_const (Real.log w.a)) using 1
    funext k
    change _ = Real.log w.a + _ - Real.log w.a
    ring
  have hmass : μ.real Set.univ = (2 * Real.pi) ^ 2 := by
    simp only [μ, Measure.real, Measure.restrict_apply_univ, momentumSquare,
      Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add, ← two_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), pow_two]
  rw [freeDimerPressure_eq_pressureBoxIntegral, pressureBoxIntegral, freeSectorPressure]
  change _ * (∫ k, Real.log ‖kasteleynSymbol w k‖ ∂μ) =
    Real.log w.a + _ * (∫ k, Real.log ‖freeDispersion (freeWeights ρ) k‖ ∂μ)
  rw [integral_congr_ae he, integral_add (integrable_const _) hfun,
    integral_const, smul_eq_mul, hmass, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : (2 * Real.pi) ^ 2 ≠ 0), one_mul]

/-- The normalized triangle weights have a positive minimum pressure
on each compact liquid region. -/
theorem hmsosCanonicalFreePressure_lower (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ p : ℝ, 0 < p ∧ ∀ w ∈ W.weights, p ≤ freeDimerPressure w := by
  let s (x : Fin 3 → ℝ) := (Real.log (x 1 / x 0), Real.log (x 2 / x 0))
  let f (x : Fin 3 → ℝ) := Real.log (x 0) + freeSectorLogWeightPressure (s x)
  let X := coefficientRgLiquidWeightCoordinates '' W.weights
  have hcoords (w : LiquidHoneycombWeights) :
      s (coefficientRgLiquidWeightCoordinates w) = (Real.log (w.b / w.a), Real.log (w.c / w.a)) := by
    simp [s, coefficientRgLiquidWeightCoordinates]
  have hdomain : Set.MapsTo s X freeSectorLogWeightLiquidDomain := by
    rintro x ⟨w, hw, rfl⟩
    rw [hcoords]
    change (Real.exp (Real.log (w.b / w.a)), Real.exp (Real.log (w.c / w.a))) ∈
      freeSectorLiquidPairDomain
    rw [Real.exp_log (div_pos w.b_pos w.a_pos), Real.exp_log (div_pos w.c_pos w.a_pos)]
    change 0 < w.b / w.a ∧ 0 < w.c / w.a ∧ _
    refine ⟨div_pos w.b_pos w.a_pos, div_pos w.c_pos w.a_pos, ?_⟩
    constructor
    · have h := w.a_lt
      rw [show (1 : ℝ) = w.a / w.a from (div_self w.a_pos.ne').symm,
        ← add_div, div_lt_div_iff_of_pos_right w.a_pos]
      linarith
    constructor
    · have h := w.b_lt
      rw [show (1 : ℝ) = w.a / w.a from (div_self w.a_pos.ne').symm,
        ← add_div, div_lt_div_iff_of_pos_right w.a_pos]
      linarith
    · have h := w.c_lt
      rw [show (1 : ℝ) = w.a / w.a from (div_self w.a_pos.ne').symm,
        ← add_div, div_lt_div_iff_of_pos_right w.a_pos]
      linarith
  have hvalue (w : LiquidHoneycombWeights) : f (coefficientRgLiquidWeightCoordinates w) =
      freeDimerPressure w := by
    dsimp [f]
    rw [hcoords, freeSector_pressureGauge]
    congr 1
    apply freeSectorLogWeightPressure_eq
    · simpa [freeSectorDensityOfLiquidWeights_weights] using Real.exp_log (div_pos w.b_pos w.a_pos)
    · simpa [freeSectorDensityOfLiquidWeights_weights] using Real.exp_log (div_pos w.c_pos w.a_pos)
  have hcont : ContinuousOn f X := by
    have hpos (x) (hx : x ∈ X) (i : Fin 3) : 0 < x i := by
      rcases hx with ⟨w, hw, rfl⟩
      fin_cases i <;> simpa [coefficientRgLiquidWeightCoordinates] using
        (by first | exact w.a_pos | exact w.b_pos | exact w.c_pos)
    have ha : ContinuousOn (fun x : Fin 3 → ℝ => x 0) X := (continuous_apply 0).continuousOn
    have hz (x) (hx : x ∈ X) : x 0 ≠ 0 := (hpos x hx 0).ne'
    have hbc (i : Fin 3) : ContinuousOn (fun x : Fin 3 → ℝ => Real.log (x i / x 0)) X :=
      (((continuous_apply i).continuousOn).div ha hz).log
        (fun x hx => (div_pos (hpos x hx i) (hpos x hx 0)).ne')
    exact (ha.log hz).add (freeSectorLogWeightPressure_contDiffOn.continuousOn.comp
      ((hbc 1).prodMk (hbc 2)) hdomain)
  by_cases hn : X.Nonempty
  · obtain ⟨x, hx, hmin⟩ := W.coordinates_compact.exists_isMinOn hn hcont
    rcases hx with ⟨w, hw, rfl⟩
    refine ⟨f (coefficientRgLiquidWeightCoordinates w), ?_, ?_⟩
    · rw [hvalue]
      exact (fatPatternPositivePressure w).2
    · intro u hu
      rw [← hvalue u]
      exact hmin ⟨u, hu, rfl⟩
  · exact ⟨1, zero_lt_one, fun w hw => False.elim (hn ⟨_, w, hw, rfl⟩)⟩

/-- A finite RG matching uses one edge for every black site. -/
theorem hmsosCanonicalFreeWeight_card (T : RGTorusShape) (M : RGTorusPerfectEdgeMatching T) :
    (M.1.card : ℝ) = freeSectorVolume T := by
  rw [rgTorusPerfectMatching_card_eq_sites, freeSectorVolume, ← Nat.card_eq_fintype_card]
  congr 1
  exact Nat.card_congr ⟨fun q => ⟨(q, true), rfl⟩, fun v => v.1.1, fun _ => rfl,
    fun v => Subtype.ext (Prod.ext rfl v.2.symm)⟩

/-- At the original normalized liquid weights, the free partition is
at least the exponential of the free pressure times the number of
black sites (the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
theorem hmsosCanonicalFreeWeight_partition_lower (T : RGTorusShape)
    [Fintype (RGTorusPerfectEdgeMatching T)]
    (w : LiquidHoneycombWeights) :
    Real.exp (freeSectorVolume T * freeDimerPressure w) ≤
      ∑ M : RGTorusPerfectEdgeMatching T,
        ∏ e ∈ M.1, if e.2 = 0 then w.c else if e.2 = 1 then w.b else w.a := by
  let ρ := freeSectorDensityOfLiquidWeights w
  have hr (i : Fin 3) : (if i = 0 then w.c else if i = 1 then w.b else w.a) =
      w.a * freeWeights ρ i.rev := by
    rw [freeSectorDensityOfLiquidWeights_weights]
    fin_cases i <;> simp <;> field_simp [w.a_pos.ne']
  have hg (M : RGTorusPerfectEdgeMatching T) :
      ∏ e ∈ M.1, (if e.2 = 0 then w.c else if e.2 = 1 then w.b else w.a) =
        Real.exp (freeSectorVolume T * Real.log w.a) * freeSectorMatchingWeight ρ M := by
    simp_rw [hr]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.rpow_natCast, hmsosCanonicalFreeWeight_card,
      Real.rpow_def_of_pos w.a_pos, mul_comm (Real.log w.a)]
    rfl
  simp_rw [hg]
  rw [← Finset.mul_sum, freeSector_pressureGauge, mul_add, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h := freeSectorPartition_exp_le T ρ
  unfold freeSectorPartition at h
  convert h using 2
  exact congrArg (@Finset.univ (RGTorusPerfectEdgeMatching T)) (Subsingleton.elim _ _)

end TiltedIsing.Impl.Transfer

end
