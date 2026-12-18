-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.TestFourier
public import TiltedIsing.Impl.Transfer.HmsosLeafSpectralVariance
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# Plancherel on the unit torus, transported to the momentum square

The momentum square `[-pi, pi]^2` of `heightSpectralSquare` is mapped onto `UnitAddTorus (Fin 2)`
by `p ↦ p / (2 pi)`. The pushforward of Lebesgue measure on the square is `(2 pi)^2` times the
Haar probability measure. With Mathlib's Hilbert basis `mFourierBasis` this gives the
Riesz--Fischer theorem for square-summable lattice sequences, and, for a positive-definite
matrix-valued sequence, a matrix spectral density that is a.e. positive semidefinite.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Height

noncomputable section

local instance haarMeasureSpaceTorus : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

noncomputable def momentumTorusPoint (p : HeightTestPlane) : UnitAddTorus (Fin 2) :=
  fun i => (((p i) / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem measurable_momentumTorusPoint : Measurable momentumTorusPoint := by
  refine measurable_pi_iff.2 fun i => ?_
  exact AddCircle.measurable_mk'.comp (by fun_prop)

/-- Rescaled momentum coordinates. -/
noncomputable def momentumUnitCoordinates (p : HeightTestPlane) : Fin 2 → ℝ :=
  fun i => p i / (2 * Real.pi)

theorem measurable_momentumUnitCoordinates : Measurable momentumUnitCoordinates := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [momentumUnitCoordinates]
  fun_prop

theorem map_momentumUnitCoordinates :
    (volume : Measure HeightTestPlane).map momentumUnitCoordinates =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) • (volume : Measure (Fin 2 → ℝ)) := by
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  have h1 : momentumUnitCoordinates =
      (fun x : Fin 2 → ℝ => (2 * Real.pi)⁻¹ • x) ∘ (@WithLp.ofLp 2 (Fin 2 → ℝ)) := by
    funext p i
    simp [momentumUnitCoordinates, div_eq_inv_mul]
  rw [h1, ← Measure.map_map (measurable_const_smul _) (PiLp.volume_preserving_ofLp (Fin 2)).measurable,
    (PiLp.volume_preserving_ofLp (Fin 2)).map_eq,
    Measure.map_addHaar_smul volume (inv_ne_zero hpi.ne')]
  rw [Module.finrank_fin_fun]
  congr 2
  rw [inv_pow, inv_inv, abs_of_pos (by positivity)]

/-- The quotient map from real coordinates to the unit torus. -/
def unitCoordinatesTorusPoint (x : Fin 2 → ℝ) : UnitAddTorus (Fin 2) :=
  fun i => (x i : UnitAddCircle)

theorem measurable_unitCoordinatesTorusPoint : Measurable unitCoordinatesTorusPoint :=
  measurable_pi_iff.2 fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)

theorem momentumTorusPoint_eq :
    momentumTorusPoint = unitCoordinatesTorusPoint ∘ momentumUnitCoordinates := rfl

theorem map_unitCoordinatesTorusPoint_restrict_Ioc :
    (volume.restrict {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}).map
      unitCoordinatesTorusPoint = volume := by
  ext s hs
  have hm : MeasurableSet (unitCoordinatesTorusPoint ⁻¹' s) :=
    measurable_unitCoordinatesTorusPoint hs
  rw [Measure.map_apply measurable_unitCoordinatesTorusPoint hs]
  calc (volume.restrict {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)})
        (unitCoordinatesTorusPoint ⁻¹' s)
      = ∫⁻ x in {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)},
          (unitCoordinatesTorusPoint ⁻¹' s).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) x :=
        (lintegral_indicator_one hm).symm
    _ = ∫⁻ x in {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)},
          s.indicator (1 : UnitAddTorus (Fin 2) → ℝ≥0∞) (unitCoordinatesTorusPoint x) := by
        refine lintegral_congr fun x => ?_
        by_cases h : unitCoordinatesTorusPoint x ∈ s <;> simp [Set.indicator, h]
    _ = ∫⁻ t, s.indicator (1 : UnitAddTorus (Fin 2) → ℝ≥0∞) t :=
        (UnitAddTorus.lintegral_preimage (fun t => s.indicator (1 : UnitAddTorus (Fin 2) → ℝ≥0∞) t)
          (fun _ => -(1 / 2 : ℝ))).symm
    _ = volume s := lintegral_indicator_one hs

/-- The closed momentum square in rescaled coordinates. -/
theorem heightSpectralSquare_eq_preimage :
    heightSpectralSquare = momentumUnitCoordinates ⁻¹'
      {x : Fin 2 → ℝ | ∀ i, x i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)} := by
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  ext p
  simp only [heightSpectralSquare, mem_ofPred_eq, mem_preimage, momentumUnitCoordinates,
    mem_Icc, abs_le]
  refine forall_congr' fun i => ?_
  rw [le_div_iff₀ hpi, div_le_iff₀ hpi]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith [Real.pi_pos]

theorem map_momentumTorusPoint_restrict_square :
    (volume.restrict heightSpectralSquare).map momentumTorusPoint =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) • (volume : Measure (UnitAddTorus (Fin 2))) := by
  have hC : MeasurableSet {x : Fin 2 → ℝ | ∀ i, x i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)} := by
    have : {x : Fin 2 → ℝ | ∀ i, x i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)} =
        (univ : Set (Fin 2)).pi (fun _ => Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
      ext x; exact Set.mem_univ_pi.symm
    rw [this]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [momentumTorusPoint_eq, ← Measure.map_map measurable_unitCoordinatesTorusPoint
    measurable_momentumUnitCoordinates, heightSpectralSquare_eq_preimage,
    ← Measure.restrict_map measurable_momentumUnitCoordinates hC, map_momentumUnitCoordinates,
    Measure.restrict_smul, Measure.map_smul]
  congr 1
  rw [← map_unitCoordinatesTorusPoint_restrict_Ioc]
  congr 1
  refine Measure.restrict_congr_set ?_
  have h := Measure.pi_Ioc_ae_eq_pi_Icc (μ := fun _ : Fin 2 => (volume : Measure ℝ))
    (s := (univ : Set (Fin 2))) (f := fun _ => -(1 / 2 : ℝ)) (g := fun _ => -(1 / 2 : ℝ) + 1)
  have hset : {x : Fin 2 → ℝ | ∀ i, x i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)} =
      (univ : Set (Fin 2)).pi (fun _ => Icc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) := by
    ext x; rw [Set.mem_univ_pi]; norm_num
  have hset' : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} =
      (univ : Set (Fin 2)).pi (fun _ => Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) := by
    ext x; exact Set.mem_univ_pi.symm
  rw [hset, hset']
  simpa only [volume_pi] using h.symm
  exact measurable_unitCoordinatesTorusPoint.aemeasurable

theorem integral_square_comp_momentumTorusPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : UnitAddTorus (Fin 2) → E) (hg : AEStronglyMeasurable g (volume : Measure (UnitAddTorus (Fin 2)))) :
    ∫ p in heightSpectralSquare, g (momentumTorusPoint p) =
      (2 * Real.pi) ^ 2 • ∫ t, g t := by
  have hg' : AEStronglyMeasurable g
      ((volume.restrict heightSpectralSquare).map momentumTorusPoint) := by
    rw [map_momentumTorusPoint_restrict_square]
    exact hg.smul_measure _
  rw [← integral_map measurable_momentumTorusPoint.aemeasurable hg',
    map_momentumTorusPoint_restrict_square, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

theorem memLp_comp_momentumTorusPoint {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 (volume : Measure (UnitAddTorus (Fin 2)))) :
    MemLp (fun p => f (momentumTorusPoint p)) 2 (volume.restrict heightSpectralSquare) := by
  have h1 : MemLp f 2 ((volume.restrict heightSpectralSquare).map momentumTorusPoint) := by
    rw [map_momentumTorusPoint_restrict_square]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff h1.aestronglyMeasurable
    measurable_momentumTorusPoint.aemeasurable).1 h1

/-- Torus almost-everywhere statements pull back to the momentum square. -/
theorem ae_square_of_ae_torus {P : UnitAddTorus (Fin 2) → Prop}
    (h : ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))), P t) :
    ∀ᵐ p ∂(volume.restrict heightSpectralSquare), P (momentumTorusPoint p) := by
  refine ae_of_ae_map measurable_momentumTorusPoint.aemeasurable ?_
  rw [map_momentumTorusPoint_restrict_square]
  exact Measure.ae_smul_measure h _

/-- Phase of a lattice point is the torus monomial at the rescaled momentum. -/
theorem mFourier_momentumTorusPoint (n : Fin 2 → ℤ) (p : HeightTestPlane) :
    UnitAddTorus.mFourier n (momentumTorusPoint p) = heightTestPhase p (n 0, n 1) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, momentumTorusPoint,
    fourier_coe_apply, heightTestPhase, heightTestAngle, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

local notation "L²(" α ")" => Lp ℂ 2 (volume : Measure α)

/-- Riesz--Fischer on the two-dimensional unit torus. -/
theorem exists_torus_function_of_summable_sq (a : (Fin 2 → ℤ) → ℂ)
    (ha : Summable fun n => ‖a n‖ ^ 2) :
    ∃ f : UnitAddTorus (Fin 2) → ℂ, Measurable f ∧ MemLp f 2 volume ∧
      ∀ n, UnitAddTorus.mFourierCoeff f n = a n := by
  have hmem : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using ha
  let g : L²(UnitAddTorus (Fin 2)) := UnitAddTorus.mFourierBasis.repr.symm ⟨a, hmem⟩
  refine ⟨g, (Lp.stronglyMeasurable g).measurable, Lp.memLp g, fun n => ?_⟩
  rw [← UnitAddTorus.mFourierBasis_repr]
  simp [g]

/-- Uniqueness of Fourier coefficients in `L²`. -/
theorem ae_eq_zero_of_mFourierCoeff_eq_zero {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (h : ∀ n, UnitAddTorus.mFourierCoeff f n = 0) : f =ᵐ[volume] 0 := by
  let g : L²(UnitAddTorus (Fin 2)) := hf.toLp f
  have hg : (g : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  have hcoeff : ∀ n, UnitAddTorus.mFourierBasis.repr g n = 0 := by
    intro n
    rw [UnitAddTorus.mFourierBasis_repr, ← h n]
    unfold UnitAddTorus.mFourierCoeff
    exact integral_congr_ae (by filter_upwards [hg] with t ht; rw [ht])
  have hg0 : g = 0 := by
    apply UnitAddTorus.mFourierBasis.repr.injective
    ext n
    simpa using hcoeff n
  have h0 : (g : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] 0 := by
    rw [hg0]; exact Lp.coeFn_zero ℂ 2 volume
  filter_upwards [hg, h0] with t ht ht0
  rw [← ht, ht0]

local instance haarProbabilityTorus : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance haarAddHaarTorus : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- An `L²` function integrating nonnegatively against every nonnegative continuous function
is almost everywhere nonnegative. -/
theorem ae_nonneg_of_forall_continuous_integral_nonneg {h : UnitAddTorus (Fin 2) → ℝ}
    (hh : MemLp h 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (hψ : ∀ ψ : C(UnitAddTorus (Fin 2), ℝ), (∀ t, 0 ≤ ψ t) → 0 ≤ ∫ t, ψ t * h t) :
    0 ≤ᵐ[volume] h := by
  have hint : Integrable h (volume : Measure (UnitAddTorus (Fin 2))) :=
    hh.integrable (by norm_num)
  refine ae_nonneg_of_forall_setIntegral_nonneg hint fun s hs _ => ?_
  let H : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2))) := hh.toLp h
  have hHco : (H : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] h := hh.coeFn_toLp
  let φ : UnitAddTorus (Fin 2) → ℝ := s.indicator fun _ => (1 : ℝ)
  have hφ : MemLp φ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _))
  let Φ : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2))) := hφ.toLp φ
  have hΦco : (Φ : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] φ := hφ.coeFn_toLp
  have hF : ∀ f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2))),
      inner ℝ f H = ∫ t, (f : UnitAddTorus (Fin 2) → ℝ) t * h t := by
    intro f
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hHco] with t ht
    simp [ht, mul_comm]
  have hΦ : inner ℝ Φ H = ∫ t in s, h t := by
    rw [hF]
    have : ∫ t, (Φ : UnitAddTorus (Fin 2) → ℝ) t * h t = ∫ t, φ t * h t :=
      integral_congr_ae (by filter_upwards [hΦco] with t ht; rw [ht])
    rw [this, ← integral_indicator hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ s <;> simp [φ, Set.indicator, ht]
  rw [← hΦ]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hdense := ContinuousMap.toLp_denseRange ℝ (volume : Measure (UnitAddTorus (Fin 2)))
    (p := (2 : ENNReal)) ℝ (by norm_num)
  obtain ⟨c, hc⟩ := Metric.denseRange_iff.1 hdense Φ (ε / (‖H‖ + 1)) (by positivity)
  let ψ : C(UnitAddTorus (Fin 2), ℝ) := ⟨fun t => max (c t) 0, by fun_prop⟩
  have hψnonneg : ∀ t, 0 ≤ ψ t := fun t => le_max_right _ _
  have hψco : ((ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℝ ψ :
      Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2)))) : UnitAddTorus (Fin 2) → ℝ)
      =ᵐ[volume] ψ := ContinuousMap.coeFn_toLp _ ψ
  have hcco := ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (𝕜 := ℝ)
    (volume : Measure (UnitAddTorus (Fin 2))) c
  have hnorm : ‖ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℝ ψ - Φ‖ ≤
      ‖ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℝ c - Φ‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℝ ψ) Φ,
      Lp.coeFn_sub (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℝ c) Φ,
      hψco, hcco, hΦco] with t h1 h2 h3 h4 h5
    rw [h1, h2]
    simp only [Pi.sub_apply, h3, h4, h5, ψ, ContinuousMap.coe_mk, Real.norm_eq_abs, φ,
      Set.indicator]
    by_cases ht : t ∈ s
    · simp only [ht, ite_true]
      rcases le_total (c t) 0 with hct | hct
      · rw [max_eq_right hct]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left hct]
    · simp only [ht, ite_false, sub_zero]
      rcases le_total (c t) 0 with hct | hct
      · rw [max_eq_right hct]; simp [abs_nonneg]
      · rw [max_eq_left hct]
  have h1 : inner ℝ (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℝ ψ) H =
      ∫ t, ψ t * h t := by
    rw [hF]
    exact integral_congr_ae (by filter_upwards [hψco] with t ht; rw [ht])
  have h2 : 0 ≤ inner ℝ (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℝ ψ) H := by
    rw [h1]; exact hψ ψ hψnonneg
  have h3 : |inner ℝ (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℝ ψ - Φ) H| ≤
      ‖ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℝ ψ - Φ‖ * ‖H‖ :=
    abs_real_inner_le_norm _ _
  rw [inner_sub_left] at h3
  have hdist : ‖ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℝ c - Φ‖ <
      ε / (‖H‖ + 1) := by
    rw [← dist_eq_norm, dist_comm]; exact hc
  have h4 : ‖ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℝ ψ - Φ‖ * ‖H‖ ≤ ε := by
    calc _ ≤ ε / (‖H‖ + 1) * ‖H‖ :=
          mul_le_mul_of_nonneg_right (hnorm.trans hdist.le) (norm_nonneg _)
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg H]
  have h5 := (abs_le.1 h3).2
  linarith

/-- Trigonometric polynomials: the span of the torus monomials. -/
abbrev TorusTrigPoly : Submodule ℂ C(UnitAddTorus (Fin 2), ℂ) :=
  Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2)))

/-- A real `L²` function on the torus that integrates nonnegatively against `|P|²`, for every
trigonometric polynomial `P`, is almost everywhere nonnegative. -/
theorem ae_nonneg_of_forall_trigPoly_nonneg {h : UnitAddTorus (Fin 2) → ℝ}
    (hh : MemLp h 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (hT : ∀ P ∈ TorusTrigPoly, 0 ≤ ∫ t, ‖P t‖ ^ 2 * h t) : 0 ≤ᵐ[volume] h := by
  have hint : Integrable h (volume : Measure (UnitAddTorus (Fin 2))) :=
    hh.integrable (by norm_num)
  refine ae_nonneg_of_forall_continuous_integral_nonneg hh fun ψ hψ => ?_
  let sq : C(UnitAddTorus (Fin 2), ℂ) := ⟨fun t => ((Real.sqrt (ψ t) : ℝ) : ℂ), by fun_prop⟩
  let M : ℝ := ‖sq‖
  have hM : ∀ t, ‖sq t‖ ≤ M := fun t => sq.norm_coe_le_norm t
  have hsq2 : ∀ t, ‖sq t‖ ^ 2 = ψ t := by
    intro t
    simp only [sq, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    exact Real.sq_sqrt (hψ t)
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hcl := UnitAddTorus.span_mFourier_closure_eq_top (d := Fin 2)
  have hcl' : closure ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))) :
      Submodule ℂ C(UnitAddTorus (Fin 2), ℂ)) : Set C(UnitAddTorus (Fin 2), ℂ)) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, hcl]; rfl
  have hmemcl : sq ∈ closure ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))) :
      Submodule ℂ C(UnitAddTorus (Fin 2), ℂ)) : Set C(UnitAddTorus (Fin 2), ℂ)) := by
    rw [hcl']; trivial
  set A : ℝ := ∫ t, |h t| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun t => abs_nonneg _
  have hK : 0 < (2 * M + 1) * (A + 1) := by
    have : 0 ≤ M := norm_nonneg _
    positivity
  set ε : ℝ := min 1 (η / ((2 * M + 1) * (A + 1))) with hε
  have hεpos : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨P, hP, hdist⟩ := Metric.mem_closure_iff.1 hmemcl ε hεpos
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεK : ε * ((2 * M + 1) * (A + 1)) ≤ η := by
    have := min_le_right 1 (η / ((2 * M + 1) * (A + 1)))
    calc ε * ((2 * M + 1) * (A + 1)) ≤ η / ((2 * M + 1) * (A + 1)) * ((2 * M + 1) * (A + 1)) :=
          mul_le_mul_of_nonneg_right this hK.le
      _ = η := div_mul_cancel₀ _ hK.ne'
  have hpt : ∀ t, ‖sq t - P t‖ ≤ ε := fun t =>
    ((sq - P).norm_coe_le_norm t).trans (by rw [← dist_eq_norm]; exact hdist.le)
  have hbound : ∀ t, |‖P t‖ ^ 2 - ψ t| ≤ ε * (2 * M + 1) := by
    intro t
    have h1 : |‖P t‖ - ‖sq t‖| ≤ ε := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [norm_sub_rev]; exact hpt t
    have h2 : ‖P t‖ + ‖sq t‖ ≤ 2 * M + 1 := by
      have := abs_le.1 h1
      have := hM t
      linarith
    rw [← hsq2 t]
    have : ‖P t‖ ^ 2 - ‖sq t‖ ^ 2 = (‖P t‖ - ‖sq t‖) * (‖P t‖ + ‖sq t‖) := by ring
    rw [this, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) hεpos.le
  have hPmem : P ∈ TorusTrigPoly := hP
  have hP0 := hT P hPmem
  -- integrability
  have hI1 : Integrable (fun t => ‖P t‖ ^ 2 * h t) (volume : Measure (UnitAddTorus (Fin 2))) := by
    refine Integrable.bdd_mul (c := ‖P‖ ^ 2) hint ?_ ?_
    · exact (by fun_prop : Continuous fun t => ‖P t‖ ^ 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_coe_le_norm t) 2
  have hI2 : Integrable (fun t => ψ t * h t) (volume : Measure (UnitAddTorus (Fin 2))) := by
    refine Integrable.bdd_mul (c := ‖ψ‖) hint ψ.continuous.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => ψ.norm_coe_le_norm t
  have hdiff : |(∫ t, ‖P t‖ ^ 2 * h t) - ∫ t, ψ t * h t| ≤ ε * (2 * M + 1) * A := by
    rw [← integral_sub hI1 hI2]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ t, |‖P t‖ ^ 2 * h t - ψ t * h t|
        ≤ ∫ t, ε * (2 * M + 1) * |h t| := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => abs_nonneg _)
            (hint.abs.const_mul _) (Filter.Eventually.of_forall fun t => ?_)
          show |‖P t‖ ^ 2 * h t - ψ t * h t| ≤ ε * (2 * M + 1) * |h t|
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hbound t) (abs_nonneg _)
      _ = ε * (2 * M + 1) * A := by rw [integral_const_mul]
  have hfin : ε * (2 * M + 1) * A ≤ η := by
    calc ε * (2 * M + 1) * A ≤ ε * ((2 * M + 1) * (A + 1)) := by
          have : 0 ≤ M := norm_nonneg _
          nlinarith [mul_nonneg hεpos.le (by linarith : (0:ℝ) ≤ 2 * M + 1)]
      _ ≤ η := hεK
  have := (abs_le.1 hdiff).2
  linarith

open scoped ComplexConjugate ComplexOrder

theorem integrable_mFourier_mul (n : Fin 2 → ℤ) {g : UnitAddTorus (Fin 2) → ℂ}
    (hg : Integrable g (volume : Measure (UnitAddTorus (Fin 2)))) :
    Integrable (fun t => UnitAddTorus.mFourier n t * g t) volume := by
  refine Integrable.bdd_mul (c := 1) hg (UnitAddTorus.mFourier n).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have := (UnitAddTorus.mFourier n).norm_coe_le_norm t
  rwa [UnitAddTorus.mFourier_norm] at this

/-- The quadratic form of a trigonometric polynomial against a Fourier-coefficient function. -/
theorem integral_trigPoly_normSq_mul {F : UnitAddTorus (Fin 2) → ℂ}
    (hF : Integrable F (volume : Measure (UnitAddTorus (Fin 2))))
    (κ : (Fin 2 → ℤ) → ℂ) (hκ : ∀ n, ∫ t, UnitAddTorus.mFourier n t * F t = κ n)
    (A : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ) :
    ∫ t, (((‖∑ x ∈ A, c x * UnitAddTorus.mFourier x t‖ ^ 2 : ℝ)) : ℂ) * F t =
      ∑ x ∈ A, ∑ y ∈ A, c x * conj (c y) * κ (x - y) := by
  have hpt : ∀ t, (((‖∑ x ∈ A, c x * UnitAddTorus.mFourier x t‖ ^ 2 : ℝ)) : ℂ) * F t =
      ∑ x ∈ A, ∑ y ∈ A, c x * conj (c y) * (UnitAddTorus.mFourier (x - y) t * F t) := by
    intro t
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : UnitAddTorus.mFourier (x - y) t =
        UnitAddTorus.mFourier x t * conj (UnitAddTorus.mFourier y t) := by
      rw [sub_eq_add_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg]
    rw [this]
    simp only [map_mul]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun x _ => ?_)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [integral_finsetSum _ (fun y _ => ?_)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [integral_const_mul, hκ]
    · exact (integrable_mFourier_mul _ hF).const_mul _
  · exact integrable_finsetSum _ fun y _ => (integrable_mFourier_mul _ hF).const_mul _

private theorem exists_trigPoly_repr {P : C(UnitAddTorus (Fin 2), ℂ)} (hP : P ∈ TorusTrigPoly) :
    ∃ (A : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ),
      ∀ t, P t = ∑ x ∈ A, c x * UnitAddTorus.mFourier x t := by
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hP
  refine ⟨c.support, c, fun t => ?_⟩
  rw [← hc]
  simp [Finsupp.sum, ContinuousMap.sum_apply]

/-- Matrix Plancherel with positivity. -/
theorem exists_torus_matrix_of_positiveDefinite {ι : Type*} [Fintype ι]
    (κ : (Fin 2 → ℤ) → ι → ι → ℂ)
    (hsum : ∀ r s, Summable fun n => ‖κ n r s‖ ^ 2)
    (hPD : ∀ (A : Finset (Fin 2 → ℤ)) (α : ι → (Fin 2 → ℤ) → ℂ),
      0 ≤ ∑ r, ∑ s, ∑ x ∈ A, ∑ y ∈ A, α r x * conj (α s y) * κ (x - y) r s) :
    ∃ F : ι → ι → UnitAddTorus (Fin 2) → ℂ,
      (∀ r s, Measurable (F r s)) ∧
      (∀ r s, MemLp (F r s) 2 (volume : Measure (UnitAddTorus (Fin 2)))) ∧
      (∀ n r s, ∫ t, UnitAddTorus.mFourier n t * F r s t = κ n r s) ∧
      ∀ u : ι → ℂ, ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))),
        0 ≤ ∑ r, ∑ s, conj (u r) * F r s t * u s := by
  have hex : ∀ r s, ∃ f : UnitAddTorus (Fin 2) → ℂ, Measurable f ∧ MemLp f 2 volume ∧
      ∀ n, UnitAddTorus.mFourierCoeff f n = κ (-n) r s := fun r s =>
    exists_torus_function_of_summable_sq (fun n => κ (-n) r s)
      ((hsum r s).comp_injective neg_injective)
  choose F hFm hFL hFc using hex
  have hFourier : ∀ n r s, ∫ t, UnitAddTorus.mFourier n t * F r s t = κ n r s := by
    intro n r s
    have := hFc r s (-n)
    unfold UnitAddTorus.mFourierCoeff at this
    simpa only [neg_neg, smul_eq_mul] using this
  refine ⟨F, hFm, hFL, hFourier, fun u => ?_⟩
  have hint : ∀ r s, Integrable (F r s) (volume : Measure (UnitAddTorus (Fin 2))) :=
    fun r s => (hFL r s).integrable (by norm_num)
  let q : UnitAddTorus (Fin 2) → ℂ := fun t => ∑ r, ∑ s, conj (u r) * F r s t * u s
  have hqL : MemLp q 2 (volume : Measure (UnitAddTorus (Fin 2))) := by
    refine memLp_finsetSum _ fun r _ => memLp_finsetSum _ fun s _ => ?_
    exact ((hFL r s).const_mul (conj (u r))).mul_const (u s)
  have hqI : Integrable q (volume : Measure (UnitAddTorus (Fin 2))) := hqL.integrable (by norm_num)
  have hPos : ∀ P ∈ TorusTrigPoly, 0 ≤ ∫ t, (((‖P t‖ ^ 2 : ℝ)) : ℂ) * q t := by
    intro P hP
    obtain ⟨A, c, hc⟩ := exists_trigPoly_repr hP
    have h1 : ∀ r s, ∫ t, (((‖P t‖ ^ 2 : ℝ)) : ℂ) * F r s t =
        ∑ x ∈ A, ∑ y ∈ A, c x * conj (c y) * κ (x - y) r s := by
      intro r s
      simp_rw [hc]
      exact integral_trigPoly_normSq_mul (hint r s) (fun n => κ n r s) (fun n => hFourier n r s) A c
    have hbdd : ∀ r s, Integrable (fun t => (((‖P t‖ ^ 2 : ℝ)) : ℂ) * F r s t)
        (volume : Measure (UnitAddTorus (Fin 2))) := by
      intro r s
      refine Integrable.bdd_mul (c := ‖P‖ ^ 2) (hint r s) ?_ ?_
      · exact (by fun_prop : Continuous fun t => (((‖P t‖ ^ 2 : ℝ)) : ℂ)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t => ?_
        rw [Complex.norm_real, norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_coe_le_norm t) 2
    have h2 : ∫ t, (((‖P t‖ ^ 2 : ℝ)) : ℂ) * q t =
        ∑ r, ∑ s, conj (u r) * u s * ∫ t, (((‖P t‖ ^ 2 : ℝ)) : ℂ) * F r s t := by
      have : ∀ t, (((‖P t‖ ^ 2 : ℝ)) : ℂ) * q t =
          ∑ r, ∑ s, conj (u r) * u s * ((((‖P t‖ ^ 2 : ℝ)) : ℂ) * F r s t) := by
        intro t
        simp only [q, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        ring
      simp_rw [this]
      rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ => (hbdd r s).const_mul _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_finsetSum _ (fun s _ => (hbdd r s).const_mul _)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul]
    rw [h2]
    simp_rw [h1]
    have := hPD A (fun r x => conj (u r) * c x)
    convert this using 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [map_mul, Complex.conj_conj]
    ring
  have hint2 : ∀ P : C(UnitAddTorus (Fin 2), ℂ),
      Integrable (fun t => (((‖P t‖ ^ 2 : ℝ)) : ℂ) * q t) (volume : Measure (UnitAddTorus (Fin 2))) := by
    intro P
    refine Integrable.bdd_mul (c := ‖P‖ ^ 2) hqI ?_ ?_
    · exact (by fun_prop : Continuous fun t => (((‖P t‖ ^ 2 : ℝ)) : ℂ)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [Complex.norm_real, norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_coe_le_norm t) 2
  have hre_eq : ∀ P : C(UnitAddTorus (Fin 2), ℂ),
      ∫ t, ‖P t‖ ^ 2 * (q t).re = (∫ t, (((‖P t‖ ^ 2 : ℝ)) : ℂ) * q t).re := by
    intro P
    have h := integral_re (hint2 P)
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1; ext t; exact (Complex.re_ofReal_mul _ _).symm
  have him_eq : ∀ P : C(UnitAddTorus (Fin 2), ℂ),
      ∫ t, ‖P t‖ ^ 2 * (q t).im = (∫ t, (((‖P t‖ ^ 2 : ℝ)) : ℂ) * q t).im := by
    intro P
    have h := integral_im (hint2 P)
    simp only [RCLike.im_to_complex] at h
    rw [← h]
    congr 1; ext t; exact (Complex.im_ofReal_mul _ _).symm
  have hre : 0 ≤ᵐ[volume] fun t => (q t).re := by
    refine ae_nonneg_of_forall_trigPoly_nonneg hqL.re fun P hP => ?_
    rw [hre_eq]; exact (Complex.nonneg_iff.1 (hPos P hP)).1
  have him1 : 0 ≤ᵐ[volume] fun t => -(q t).im := by
    refine ae_nonneg_of_forall_trigPoly_nonneg hqL.im.neg fun P hP => ?_
    have h0 := (Complex.nonneg_iff.1 (hPos P hP)).2
    have : ∫ t, ‖P t‖ ^ 2 * -(q t).im = -(∫ t, ‖P t‖ ^ 2 * (q t).im) := by
      rw [← integral_neg]; congr 1; ext t; ring
    rw [this, him_eq, ← h0]; simp
  have him2 : 0 ≤ᵐ[volume] fun t => (q t).im := by
    refine ae_nonneg_of_forall_trigPoly_nonneg hqL.im fun P hP => ?_
    have h0 := (Complex.nonneg_iff.1 (hPos P hP)).2
    rw [him_eq, ← h0]
  filter_upwards [hre, him1, him2] with t h1 h2 h3
  exact Complex.nonneg_iff.2 ⟨h1, by simp only [Pi.zero_apply] at h2 h3 ⊢; linarith⟩

/-- The Fourier integral over the momentum square of a torus function. -/
theorem integral_square_phase_comp (n : Fin 2 → ℤ) {F : UnitAddTorus (Fin 2) → ℂ}
    (hF : AEStronglyMeasurable F (volume : Measure (UnitAddTorus (Fin 2)))) :
    ∫ p in heightSpectralSquare, heightTestPhase p (n 0, n 1) * F (momentumTorusPoint p) =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ t, UnitAddTorus.mFourier n t * F t := by
  have hg : AEStronglyMeasurable (fun t => UnitAddTorus.mFourier n t * F t)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    (UnitAddTorus.mFourier n).continuous.aestronglyMeasurable.mul hF
  have := integral_square_comp_momentumTorusPoint (fun t => UnitAddTorus.mFourier n t * F t) hg
  simp only [mFourier_momentumTorusPoint] at this
  rw [this, Complex.real_smul]

/-- The index equivalence between pairs and functions on `Fin 2`. -/
private def latticeEquiv : (Fin 2 → ℤ) ≃ ℤ × ℤ where
  toFun n := (n 0, n 1)
  invFun x := ![x.1, x.2]
  left_inv n := by ext i; fin_cases i <;> rfl
  right_inv x := rfl

private theorem latticeEquiv_sub (x y : Fin 2 → ℤ) :
    latticeEquiv x - latticeEquiv y = latticeEquiv (x - y) := rfl

/-- Planar form of the matrix Plancherel theorem with positivity. -/
theorem exists_planar_matrix_of_positiveDefinite {ι : Type*} [Fintype ι]
    (κ : ℤ × ℤ → ι → ι → ℂ)
    (hsum : ∀ r s, Summable fun x => ‖κ x r s‖ ^ 2)
    (hPD : ∀ (A : Finset (ℤ × ℤ)) (α : ι → ℤ × ℤ → ℂ),
      0 ≤ ∑ r, ∑ s, ∑ x ∈ A, ∑ y ∈ A, α r x * conj (α s y) * κ (x - y) r s) :
    ∃ F : ι → ι → UnitAddTorus (Fin 2) → ℂ,
      (∀ r s, Measurable (F r s)) ∧
      (∀ r s, MemLp (F r s) 2 (volume : Measure (UnitAddTorus (Fin 2)))) ∧
      (∀ x r s, κ x r s = (∫ p in heightSpectralSquare,
          heightTestPhase p x * F r s (momentumTorusPoint p)) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) ∧
      ∀ u : ι → ℂ, ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))),
        0 ≤ ∑ r, ∑ s, conj (u r) * F r s t * u s := by
  obtain ⟨F, hFm, hFL, hFc, hFpsd⟩ := exists_torus_matrix_of_positiveDefinite
    (fun n r s => κ (latticeEquiv n) r s)
    (fun r s => (latticeEquiv.summable_iff (f := fun x => ‖κ x r s‖ ^ 2)).2 (hsum r s))
    (fun A α => by
      have := hPD (A.map latticeEquiv.toEmbedding) (fun r x => α r (latticeEquiv.symm x))
      simp only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
        latticeEquiv_sub] at this
      exact this)
  refine ⟨F, hFm, hFL, fun x r s => ?_, hFpsd⟩
  have hpi : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    exact_mod_cast this.ne'
  rw [eq_div_iff hpi]
  have h := integral_square_phase_comp (latticeEquiv.symm x) (hFm r s).aestronglyMeasurable
  have hx : ((latticeEquiv.symm x) 0, (latticeEquiv.symm x) 1) = x :=
    latticeEquiv.apply_symm_apply x
  rw [hx] at h
  rw [h, hFc, Equiv.apply_symm_apply, mul_comm]

/-- A family of continuous functions that is nonnegative almost everywhere at each point of a
separable parameter space is almost everywhere nonnegative at all parameters simultaneously. -/
theorem ae_forall_nonneg_of_forall_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι] (q : α → ι → ℂ)
    (hq : ∀ a, Continuous (q a)) (h : ∀ u, ∀ᵐ a ∂μ, 0 ≤ q a u) :
    ∀ᵐ a ∂μ, ∀ u, 0 ≤ q a u := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  have hD : ∀ᵐ a ∂μ, ∀ u ∈ D, 0 ≤ q a u := (ae_ball_iff hDc).2 fun u _ => h u
  filter_upwards [hD] with a ha u
  have hcl : IsClosed {u | 0 ≤ q a u} := isClosed_le continuous_const (hq a)
  have hsub : closure D ⊆ {u | 0 ≤ q a u} := closure_minimal (fun v hv => ha v hv) hcl
  have : u ∈ closure D := by rw [hDd.closure_eq]; trivial
  exact hsub this

end

end TiltedIsing.Impl.Height