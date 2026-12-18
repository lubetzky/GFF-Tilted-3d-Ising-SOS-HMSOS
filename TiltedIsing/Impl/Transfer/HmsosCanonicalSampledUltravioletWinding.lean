-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSpatial
public import TiltedIsing.Impl.RG.FirstStepFamilyMoving
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import TiltedIsing.Impl.RG.TorusFirstTreesReducedNodeFourierCoefficients
import Mathlib.Tactic

/-! # Nonzero images of the sampled ultraviolet covariance

The local Fourier inversion proof is from the read-only
`WitnessMovingTorusFourier` implementation. It is kept private here so the
sampled source prefix can be built on the imports before migration.
-/

public section

namespace TiltedIsing.Impl.Transfer

open Filter Grassmann Lozenge MeasureTheory RG Set
open scoped Classical

private noncomputable def firstStepFastSymbolTorusLift
    (f : ℝ × ℝ → ℂ) (x : UnitAddTorus (Fin 2)) : ℂ :=
  f
    (2 * Real.pi * infraredCentralRep (x 0), 2 * Real.pi * infraredCentralRep (x 1))

private theorem firstStepFastCentralRep_lower :
    infraredCentralRep ((-(1 / 2 : ℝ)) : UnitAddCircle) = 1 / 2 := by
  have h := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2 : ℝ))
  norm_num at h
  rw [← h]
  exact infraredCentralRep_coe (by norm_num) le_rfl

private theorem firstStepFastSymbolTorusLift_coe (f : ℝ × ℝ → ℂ)
    (hperX : ∀ v : ℝ, f (Real.pi, v) = f (-Real.pi, v))
    (hperY : ∀ v : ℝ, f (v, Real.pi) = f (v, -Real.pi))
    (p : ℝ × ℝ) (hp : p ∈ momentumSquare) :
    firstStepFastSymbolTorusLift f
      (fun i => ((![p.1 / (2 * Real.pi), p.2 / (2 * Real.pi)] i : ℝ) : UnitAddCircle)) =
        f p := by
  let u : Fin 2 → ℝ := ![p.1 / (2 * Real.pi), p.2 / (2 * Real.pi)]
  have hu : ∀ i, u i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals
      have hp0 : p.1 ∈ Set.Icc (-Real.pi) Real.pi := hp.left
      have hp1 : p.2 ∈ Set.Icc (-Real.pi) Real.pi := hp.right
      constructor
      · apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
        linarith [hp0.1, hp1.1]
      · apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
        linarith [hp0.2, hp1.2]
  have hrep (t : Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
      2 * Real.pi * infraredCentralRep (t.1 : UnitAddCircle) =
        if t.1 = -(1 / 2 : ℝ) then Real.pi else 2 * Real.pi * t.1 := by
    by_cases ht : t.1 = -(1 / 2 : ℝ)
    · have hval : infraredCentralRep (t.1 : UnitAddCircle) = 1 / 2 := by
        rw [ht]
        exact firstStepFastCentralRep_lower
      rw [hval, ite_eq_left ht]
      ring
    · have hgt : -(1 / 2 : ℝ) < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      have hupper : t.1 ≤ 1 / 2 := t.2.2
      rw [infraredCentralRep_coe hgt hupper, ite_eq_right ht]
  have hp0eq : 2 * Real.pi * u 0 = p.1 := by
    dsimp [u]
    field_simp
  have hp1eq : 2 * Real.pi * u 1 = p.2 := by
    dsimp [u]
    field_simp
  change f
    (2 * Real.pi * infraredCentralRep (u 0 : UnitAddCircle),
      2 * Real.pi * infraredCentralRep (u 1 : UnitAddCircle)) =
        f (p.1, p.2)
  have hrep0 : 2 * Real.pi * infraredCentralRep (u 0 : UnitAddCircle) =
      if u 0 = -(1 / 2 : ℝ) then Real.pi else 2 * Real.pi * u 0 := by
    simpa using hrep ⟨u 0, hu 0⟩
  have hrep1 : 2 * Real.pi * infraredCentralRep (u 1 : UnitAddCircle) =
      if u 1 = -(1 / 2 : ℝ) then Real.pi else 2 * Real.pi * u 1 := by
    simpa using hrep ⟨u 1, hu 1⟩
  rw [hrep0, hrep1]
  by_cases h0 : u 0 = -(1 / 2 : ℝ)
  · have hp0 : p.1 = -Real.pi := by rw [← hp0eq, h0]; ring
    by_cases h1 : u 1 = -(1 / 2 : ℝ)
    · have hp1 : p.2 = -Real.pi := by rw [← hp1eq, h1]; ring
      rw [ite_eq_left h0, ite_eq_left h1, hp0, hp1]
      exact (hperX Real.pi).trans (hperY (-Real.pi))
    · rw [ite_eq_left h0, ite_eq_right h1, hp0, hp1eq]
      exact hperX p.2
  · by_cases h1 : u 1 = -(1 / 2 : ℝ)
    · have hp1 : p.2 = -Real.pi := by rw [← hp1eq, h1]; ring
      rw [ite_eq_right h0, ite_eq_left h1, hp1, hp0eq]
      exact hperY p.1
    · rw [ite_eq_right h0, ite_eq_right h1, hp0eq, hp1eq]

private theorem firstStepFastSymbolTorusLift_continuous (f : ℝ × ℝ → ℂ)
    (hf : Continuous f)
    (hperX : ∀ v : ℝ, f (Real.pi, v) = f (-Real.pi, v))
    (hperY : ∀ v : ℝ, f (v, Real.pi) = f (v, -Real.pi)) :
    Continuous (firstStepFastSymbolTorusLift f) := by
  let Q : (Fin 2 → Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) → UnitAddTorus (Fin 2) :=
    fun x i => (x i).1
  have hQc : Continuous Q := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' 1).comp
      (continuous_subtype_val.comp (continuous_apply i))
  have hQs : Function.Surjective Q := by
    intro x
    let y := fun i => AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (x i)
    refine ⟨fun i => ⟨(y i).1, (y i).2.1.le, ?_⟩, ?_⟩
    · have hh := (y i).2.2
      linarith
    · funext i
      exact (AddCircle.equivIoc 1 (-(1 / 2 : ℝ))).symm_apply_apply (x i)
  have hQ := Topology.IsQuotientMap.of_surjective_continuous hQs hQc
  rw [hQ.continuous_iff]
  let g : (Fin 2 → Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) → ℝ × ℝ :=
    fun x => (2 * Real.pi * (x 0).1, 2 * Real.pi * (x 1).1)
  have hg : Continuous g := by fun_prop
  have hgrange : ∀ x, g x ∈ momentumSquare := by
    intro x
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · have h := (x 0).2.1; dsimp [g]; nlinarith [Real.pi_pos]
    · have h := (x 0).2.2; dsimp [g]; nlinarith [Real.pi_pos]
    · have h := (x 1).2.1; dsimp [g]; nlinarith [Real.pi_pos]
    · have h := (x 1).2.2; dsimp [g]; nlinarith [Real.pi_pos]
  have heq : firstStepFastSymbolTorusLift f ∘ Q = f ∘ g := by
    funext x
    have h := firstStepFastSymbolTorusLift_coe f hperX hperY (g x) (hgrange x)
    have hp : (fun i => ((![((g x).1) / (2*Real.pi), ((g x).2) / (2*Real.pi)] i : ℝ) :
        UnitAddCircle)) = Q x := by
      funext i
      fin_cases i <;> simp [g, Q, Real.pi_ne_zero]
    rw [hp] at h
    exact h
  rw [heq]
  exact hf.comp hg

/-- A chart-truncated symbol used only to compute the torus Fourier coefficients. Its lift
agrees almost everywhere with the continuous periodic lift of the actual fast multiplier. -/
private noncomputable def firstStepFastOpenChartSymbol
    (f : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  if |q.1| < Real.pi ∧ |q.2| < Real.pi then f q else 0

/-- The open-chart truncation vanishes at and beyond every Brillouin face. -/
private theorem firstStepFastOpenChartSymbol_boundary_zero (f : ℝ × ℝ → ℂ)
    (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) :
    infraredUnitChart (firstStepFastOpenChartSymbol f) x = 0 := by
  obtain ⟨i, hi⟩ := hx
  unfold infraredUnitChart firstStepFastOpenChartSymbol
  by_cases hi0 : i = 0
  · subst i
    have hscale : Real.pi ≤ |2 * Real.pi * x 0| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos, hi]
    have : ¬ |2 * Real.pi * x 0| < Real.pi := not_lt.mpr hscale
    have hbad : ¬ (|2 * Real.pi * x 0| < Real.pi ∧ |2 * Real.pi * x 1| < Real.pi) :=
      fun h => this h.1
    rw [ite_eq_right hbad]
  · have hi1 : i = 1 := by omega
    subst i
    have hscale : Real.pi ≤ |2 * Real.pi * x 1| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos, hi]
    have : ¬ |2 * Real.pi * x 1| < Real.pi := not_lt.mpr hscale
    have hbad : ¬ (|2 * Real.pi * x 0| < Real.pi ∧ |2 * Real.pi * x 1| < Real.pi) :=
      fun h => this h.2
    rw [ite_eq_right hbad]

private noncomputable def firstStepFastFourierIntegrand (f : ℝ × ℝ → ℂ) (x : ℤ × ℤ)
    (q : ℝ × ℝ) : ℂ :=
  if q ∈ momentumSquare then f q * Complex.exp
    (Complex.I * ((momentumPairing q ((x.1 : ℝ), (x.2 : ℝ)) : ℝ) : ℂ)) else 0

private theorem firstStepFastFourierIntegrand_finTwoArrow (f : ℝ × ℝ → ℂ)
    (x : ℤ × ℤ) :
    (∫ q : ℝ × ℝ, firstStepFastFourierIntegrand f x q ∂(volume.prod volume)) =
      ∫ q : Fin 2 → ℝ,
        firstStepFastFourierIntegrand f x (q 0, q 1) ∂volume := by
  have h := (volume_preserving_finTwoArrow ℝ).integral_comp'
    (fun p : ℝ × ℝ => firstStepFastFourierIntegrand f x p)
  change (∫ q : Fin 2 → ℝ, firstStepFastFourierIntegrand f x (q 0, q 1) ∂volume) = _ at h
  exact h.symm

private theorem firstStepFastOpenChart_normalizedInverse_eq
    (f : ℝ × ℝ → ℂ) (x : ℤ × ℤ) :
    normalizedFourierInverse (firstStepFastOpenChartSymbol f) x =
      normalizedFourierInverse (f) x := by
  unfold normalizedFourierInverse
  congr 1
  change (∫ q : ℝ × ℝ, firstStepFastFourierIntegrand
      (firstStepFastOpenChartSymbol f) x q ∂(volume.prod volume)) =
    ∫ q : ℝ × ℝ, firstStepFastFourierIntegrand
      (f) x q ∂(volume.prod volume)
  rw [firstStepFastFourierIntegrand_finTwoArrow (firstStepFastOpenChartSymbol f) x,
    firstStepFastFourierIntegrand_finTwoArrow (f) x]
  let O : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Set.Ioo (-Real.pi) Real.pi
  let C : Set (Fin 2 → ℝ) := Set.Icc (fun _ : Fin 2 => -Real.pi) (fun _ => Real.pi)
  have hOC : O =ᵐ[volume] C := by
    dsimp [O, C]
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
      (μ := fun _ : Fin 2 => (volume : Measure ℝ))
      (f := fun _ : Fin 2 => -Real.pi) (g := fun _ => Real.pi)
  apply integral_congr_ae
  filter_upwards [hOC] with q hq
  have hpairC : (q 0, q 1) ∈ momentumSquare ↔ q ∈ C := by
    simp [C, momentumSquare, Pi.le_def]
  by_cases hqC : q ∈ C
  · have hqO : q ∈ O := hq.mpr hqC
    have hpair : (q 0, q 1) ∈ momentumSquare := hpairC.mpr hqC
    have hq0 := (Set.mem_pi.mp hqO) 0 (Set.mem_univ _)
    have hq1 := (Set.mem_pi.mp hqO) 1 (Set.mem_univ _)
    have hstrict0 : |q 0| < Real.pi := by rw [abs_lt]; exact hq0
    have hstrict1 : |q 1| < Real.pi := by rw [abs_lt]; exact hq1
    simp [firstStepFastFourierIntegrand, firstStepFastOpenChartSymbol, hpair,
      hstrict0, hstrict1]
  · have hpair : (q 0, q 1) ∉ momentumSquare := mt hpairC.mp hqC
    simp [firstStepFastFourierIntegrand, hpair]

/-- The open chart's Fourier coefficients are the actual normalized inverse kernels. -/
private theorem firstStepFastSymbolTorusLift_fourierCoeff (f : ℝ × ℝ → ℂ)
    (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift f) n =
      normalizedFourierInverse f (-(n 0), -(n 1)) := by
  let S : Set (Fin 2 → ℝ) := Set.univ.pi fun _ =>
    Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
  let O : Set (Fin 2 → ℝ) := Set.univ.pi fun _ =>
    Set.Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
  have hSO : S =ᵐ[volume] O := by
    dsimp [S, O]
    rw [volume_pi]
    exact (Measure.univ_pi_Ioc_ae_eq_Icc
      (f := fun _ : Fin 2 => -(1 / 2 : ℝ)) (g := fun _ => -(1 / 2 : ℝ) + 1)).trans
      (Measure.univ_pi_Ioo_ae_eq_Icc
        (f := fun _ : Fin 2 => -(1 / 2 : ℝ)) (g := fun _ => -(1 / 2 : ℝ) + 1)).symm
  have hcoeff : UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift f) n =
      UnitAddTorus.mFourierCoeff
        (infraredCentralTorusLift (infraredUnitChart (firstStepFastOpenChartSymbol f))) n := by
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => -(1 / 2 : ℝ)),
      UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => -(1 / 2 : ℝ))]
    rw [show {x : Fin 2 → ℝ | ∀ i, x i ∈
        Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} = S by
          ext x
          simp [S]]
    rw [Measure.restrict_congr_set hSO]
    apply integral_congr_ae
    have hOmeas : MeasurableSet O := by
      have hset : MeasurableSet {x : Fin 2 → ℝ | ∀ i,
          x i ∈ Set.Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} :=
        MeasurableSet.univ_pi' (fun _ : Fin 2 =>
        (show MeasurableSet (Set.Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) from
          measurableSet_Ioo))
      have hOeq : O = {x : Fin 2 → ℝ | ∀ i,
          x i ∈ Set.Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} := by
        ext x
        simp [O]
      rw [hOeq]
      exact hset
    filter_upwards [ae_restrict_mem hOmeas] with x hx
    have hx0 := (Set.mem_pi.mp hx) 0 (Set.mem_univ _)
    have hx1 := (Set.mem_pi.mp hx) 1 (Set.mem_univ _)
    have hx0upper : x 0 ≤ 1 / 2 := by linarith [hx0.2]
    have hx1upper : x 1 ≤ 1 / 2 := by linarith [hx1.2]
    have hrep0 : infraredCentralRep (x 0 : UnitAddCircle) = x 0 :=
      infraredCentralRep_coe hx0.1 hx0upper
    have hrep1 : infraredCentralRep (x 1 : UnitAddCircle) = x 1 :=
      infraredCentralRep_coe hx1.1 hx1upper
    simp only [firstStepFastSymbolTorusLift, infraredCentralTorusLift, infraredUnitChart,
      UnitAddTorus.mFourier, ContinuousMap.coe_mk, hrep0, hrep1]
    have hinside0 : |2 * Real.pi * x 0| < Real.pi := by
      have habs : |x 0| < 1 / 2 := by
        rw [abs_lt]
        constructor <;> have := hx0 <;> simp only [Set.mem_Ioo] at this <;> linarith
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [mul_lt_mul_of_pos_left habs (by positivity : 0 < 2 * Real.pi)]
    have hinside1 : |2 * Real.pi * x 1| < Real.pi := by
      have habs : |x 1| < 1 / 2 := by
        rw [abs_lt]
        constructor <;> have := hx1 <;> simp only [Set.mem_Ioo] at this <;> linarith
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [mul_lt_mul_of_pos_left habs (by positivity : 0 < 2 * Real.pi)]
    simp only [firstStepFastOpenChartSymbol,
      ite_eq_left (show |2 * Real.pi * x 0| < Real.pi ∧ |2 * Real.pi * x 1| < Real.pi from
        And.intro hinside0 hinside1)]
  rw [hcoeff]
  rw [infraredUnitChart_fourierCoeff (firstStepFastOpenChartSymbol f)
    (firstStepFastOpenChartSymbol_boundary_zero f)]
  have hnorm : normalizedFourierInverse (firstStepFastOpenChartSymbol f)
      (-(n 0), -(n 1)) = shellInverseFourierInterpolation (firstStepFastOpenChartSymbol f)
        (-(n 0 : ℝ), -(n 1 : ℝ)) :=
    by simpa only [Int.cast_neg] using
      firstIntegration_normalizedInverse_eq (firstStepFastOpenChartSymbol f) (by
        intro q hq
        by_cases hc : |q.1| < Real.pi ∧ |q.2| < Real.pi
        · have hmem : q ∈ momentumSquare := by
            dsimp [momentumSquare]
            constructor
            · exact ⟨(abs_lt.mp hc.1).1.le, (abs_lt.mp hc.1).2.le⟩
            · exact ⟨(abs_lt.mp hc.2).1.le, (abs_lt.mp hc.2).2.le⟩
          exact (hq hmem).elim
        · simp [firstStepFastOpenChartSymbol, hc]) (-(n 0), -(n 1))
  change shellInverseFourierInterpolation (firstStepFastOpenChartSymbol f)
    (-(n 0 : ℝ), -(n 1 : ℝ)) =
      normalizedFourierInverse (f) (-(n 0), -(n 1))
  calc
    _ = normalizedFourierInverse (firstStepFastOpenChartSymbol f) (-(n 0), -(n 1)) := hnorm.symm
    _ = normalizedFourierInverse (f) (-(n 0), -(n 1)) :=
      firstStepFastOpenChart_normalizedInverse_eq f _

private theorem periodicSymbol_latticeFourier (f : ℝ × ℝ → ℂ)
    (hcont : Continuous f)
    (hperX : ∀ v : ℝ, f (Real.pi, v) = f (-Real.pi, v))
    (hperY : ∀ v : ℝ, f (v, Real.pi) = f (v, -Real.pi))
    (hf : Summable (fun z : ℤ × ℤ => ‖normalizedFourierInverse f z‖))
    (p : ℝ × ℝ) (hp : p ∈ momentumSquare) :
    (∑' z : ℤ × ℤ, normalizedFourierInverse f z *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) =
        f p := by
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    (finTwoArrowEquiv ℤ).trans (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ))
  have hcoeff (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift f) n =
        normalizedFourierInverse f (e n) := by
    rw [firstStepFastSymbolTorusLift_fourierCoeff]
    simp [e, finTwoArrowEquiv]
  have hsum : Summable
      (UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift f)) := by
    have hcoeffFun : UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift f) =
        fun n => normalizedFourierInverse f (e n) := funext hcoeff
    rw [hcoeffFun]
    exact (e.summable_iff).2 (hf.of_norm)
  let P : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨firstStepFastSymbolTorusLift f, firstStepFastSymbolTorusLift_continuous f hcont hperX hperY⟩
  let u : Fin 2 → ℝ := ![p.1 / (2 * Real.pi), p.2 / (2 * Real.pi)]
  have hp' : p.1 ∈ Set.Icc (-Real.pi) Real.pi ∧
      p.2 ∈ Set.Icc (-Real.pi) Real.pi := by
    exact Set.mem_prod.mp hp
  have hu : ∀ i, u i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals
      constructor
      · apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
        linarith [hp'.1.1, hp'.2.1]
      · apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
        linarith [hp'.1.2, hp'.2.2]
  have hseries := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (f := P) hsum (fun i => (u i : UnitAddCircle))).tsum_eq
  have hvalue : P (fun i => (u i : UnitAddCircle)) = f p := by
    change firstStepFastSymbolTorusLift f (fun i => (u i : UnitAddCircle)) = _
    exact firstStepFastSymbolTorusLift_coe f hperX hperY p hp
  rw [hvalue] at hseries
  have hphase (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourier n (fun i => (u i : UnitAddCircle)) =
        Complex.exp (-Complex.I * (momentumPairing p
          (((e n).1 : ℝ), ((e n).2 : ℝ)) : ℂ)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
      fourier_coe_apply, div_one, Complex.ofReal_one]
    rw [← Complex.exp_add]
    congr 1
    simp [u, e, finTwoArrowEquiv, momentumPairing]
    field_simp
    ring
  change (∑' n, UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift f) n •
    UnitAddTorus.mFourier n (fun i => (u i : UnitAddCircle))) = _ at hseries
  simp only [hcoeff, hphase, smul_eq_mul] at hseries
  calc
    _ = ∑' n : Fin 2 → ℤ, normalizedFourierInverse f (e n) *
        Complex.exp (-Complex.I *
          (momentumPairing p (((e n).1 : ℝ), ((e n).2 : ℝ)) : ℂ)) :=
      (e.tsum_eq (fun z : ℤ × ℤ => normalizedFourierInverse f z *
        Complex.exp (-Complex.I * (momentumPairing p ((z.1 : ℝ), (z.2 : ℝ)) : ℂ)))).symm
    _ = f p := hseries

private theorem movingFastSpatial_summable (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
    Summable (fun x => ‖dressedSourceFastSpatialMatrixElement F z x‖) := by
  obtain ⟨C,c,hC,hc,hdecay⟩ := F.movingFastCovariance_uniformSpatialDecay
  obtain ⟨_,_,hs⟩ := infrared_exp_sqrt_lattice_sum c 1 hc one_pos
  have hb := (hs 1 one_pos le_rfl).1.mul_left C
  exact hb.of_nonneg_of_le (fun _ => norm_nonneg _) (by
    intro x
    simpa only [one_mul] using hdecay z x)

/-- The moving fast spatial kernel recovers the matched multiplier at
every momentum, including the twisted-grid momenta (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
private theorem sampledUV_movingFastSymbol_latticeFourier (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (p : ℝ × ℝ) (hp : p ∈ momentumSquare) :
    (∑' x : ℤ × ℤ, dressedSourceFastSpatialMatrixElement F z x *
      Complex.exp (-Complex.I * (momentumPairing p (x.1,x.2) : ℂ))) =
      movingFastCovarianceSymbol (sourceFastSetup F z) p := by
  let P := sourceFastSetup F z
  let f := movingFastCovarianceSymbol P
  have hcont : Continuous f := F.movingFastCovariance_jointContinuous.comp
    (continuous_const.prodMk continuous_id)
  have hper (p : ℝ × ℝ) (m n : ℤ) :
      f (p + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) = f p := by
    unfold f movingFastCovarianceSymbol
    rw [P.mu_periodic, physicalDispersionCutoff_periodic]
  have hx (v : ℝ) : f (Real.pi, v) = f (-Real.pi, v) := by
    rw [← hper (-Real.pi, v) 1 0]
    congr 1
    ext <;> simp
    ring
  have hy (v : ℝ) : f (v, Real.pi) = f (v, -Real.pi) := by
    rw [← hper (v, -Real.pi) 0 1]
    congr 1
    ext <;> simp
    ring
  have hsum := movingFastSpatial_summable F z
  simp_rw [firstStepFamilyMoving_normalizedInverse] at hsum ⊢
  exact periodicSymbol_latticeFourier f hcont hx hy hsum p hp

/-- The actual Berezin site pairing of the moving fast block has one
reciprocal-volume factor and the white mode's common unitary gauge.
The displacement in the mode quotient is white minus black (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosSampledUVSiteCovariance_eq_fourier
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (b w : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    let n := torusFirstStepSiteCount T
    let I := torusFirstStepCharacterModeIndex T
    hmsosSampledUVSiteCovariance T y P
        (torusFirstStepBlackModeIndex T b) (torusFirstStepWhiteModeIndex T w) =
      torusFirstStepModeGauge y * ((n : ℂ)⁻¹ * ∑ i : Fin n,
        movingFastCovarianceSymbol P (hmsosStoppedMomentum T y i) * I.symm i (b - w)) := by
  intro n I
  let B (i : Fin n) := (torusFirstStepGeneratorColorEquiv n
    (torusFirstStepActualGrassmannFourierEquiv T y (blackVector
      (torusFirstStepBlackModeIndex T b)))).1 i
  let W (i : Fin n) := (torusFirstStepGeneratorColorEquiv n
    (torusFirstStepActualGrassmannFourierEquiv T y (whiteVector
      (torusFirstStepWhiteModeIndex T w)))).2 i
  let g (i : Fin n) := ((1 - physicalDispersionCutoff P (hmsosStoppedMomentum T y i) : ℝ) : ℂ) /
    P.mu (hmsosStoppedMomentum T y i)
  change (∑ i, ∑ j, B i * (Matrix.diagonal g) i j * W j) = _
  have hb (i : Fin n) : B i = (n : ℂ)⁻¹ * I.symm i b := by
    have hB (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
        B (I η) = (n : ℂ)⁻¹ * η b := by
      dsimp only [I, B]
      rw [torusFirstTrees_actualGrassmann_blackOccurrenceCoefficient]
      unfold torusFirstTreesSpatialFourierCoefficient torusFirstTreesBlackOccurrenceSpatialKernel
      rw [Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm]
      congr 1
      simp [mul_ite]
    simpa only [I.apply_symm_apply] using hB (I.symm i)
  have hw (i : Fin n) : W i = torusFirstStepModeGauge y * I.symm i (-w) := by
    have hW (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
        W (I η) = torusFirstStepModeGauge y * η (-w) := by
      dsimp only [I, W]
      rw [torusFirstTrees_actualGrassmann_whiteOccurrenceCoefficient,
        torusFirstStepModeFourierDualEquiv_apply_eq_spatialSum]
      simp [torusFirstTreesWhiteOccurrenceSpatialKernel, mul_ite]
    simpa only [I.apply_symm_apply] using hW (I.symm i)
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hg : g i = movingFastCovarianceSymbol P (hmsosStoppedMomentum T y i) := by
    by_cases h : P.mu (hmsosStoppedMomentum T y i) = 0 <;>
      simp [g, movingFastCovarianceSymbol, h]
  calc
    _ = B i * g i * W i := by simp [Matrix.diagonal_apply, mul_ite, ite_mul]
    _ = _ := by
      rw [hb, hw, hg, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring

/-- The site covariance contracted in the physical source-marked
ultraviolet rows is the periodization of the same moving planar
multiplier. The local gauge uses the chosen lift of the displacement
and the white coordinate's physical phase (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSiteCovariance_eq_localImage
    (T : RGTorusShape) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (b w : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (x : HexCoord) (hx : (x : HexCoord ⧸ torusFirstStepModePeriodLattice T) = w - b) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    (τ x * (torusFirstStepModeGauge y)⁻¹) *
      hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
        (torusFirstStepBlackModeIndex T b) (torusFirstStepWhiteModeIndex T w) =
      firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
        (dressedSourceFastSpatialMatrixElement F z) x := by
  intro Γ τ
  let n := torusFirstStepSiteCount T
  let I := torusFirstStepCharacterModeIndex T
  let f := dressedSourceFastSpatialMatrixElement F z
  let m := movingFastCovarianceSymbol (sourceFastSetup F z)
  have hfr : Summable (fun v => ‖f (-v)‖) :=
    (movingFastSpatial_summable F z).comp_injective (Equiv.neg HexCoord).injective
  have hfourier (p : ℝ × ℝ) (hp : |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi) :
      (∑' v : HexCoord, f (-v) *
        Complex.exp (-Complex.I * (momentumPairing p (v.1, v.2) : ℂ))) = m (-p) := by
    rw [← (Equiv.neg HexCoord).tsum_eq (fun v : HexCoord => f (-v) *
      Complex.exp (-Complex.I * (momentumPairing p (v.1, v.2) : ℂ)))]
    simp_rw [Equiv.neg_apply, neg_neg, torusFirstStep_momentumPairing_neg_both]
    apply sampledUV_movingFastSymbol_latticeFourier F z
    exact ⟨Set.mem_Icc.mpr (abs_le.mp (by simpa only [Prod.fst_neg, abs_neg] using hp.1)),
      Set.mem_Icc.mpr (abs_le.mp (by simpa only [Prod.snd_neg, abs_neg] using hp.2))⟩
  have hcard : Fintype.card (HexCoord ⧸ Γ) = n :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  rw [hmsosSampledUVSiteCovariance_eq_fourier,
    ← torusFirstStep_reflectedImageCovariance Γ τ f x,
    infraredTorusImageCovariance_fourier_of_lattice_fourier Γ τ
      (torusFirstStepOrientationCharacter_norm y) (fun v => f (-v)) hfr
      (fun p => m (-p)) hfourier, hcard]
  have hgauge : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  rw [mul_assoc, inv_mul_cancel_left₀ hgauge]
  change τ x * ((n : ℂ)⁻¹ * ∑ i : Fin n,
    m (hmsosStoppedMomentum T y i) * I.symm i (b - w)) = _
  rw [← neg_sub w b, ← hx, mul_left_comm (τ x), ← I.sum_comp (fun i =>
    m (hmsosStoppedMomentum T y i) * I.symm i (-(x : HexCoord ⧸ Γ))), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro η _
  simp only [hmsosStoppedMomentum, I, Equiv.symm_apply_apply,
    torusFirstStep_momentumPairing_neg_both]
  change _ = m (torusFirstStepActualModeMomentum y η) * Complex.exp
    (Complex.I * (momentumPairing (torusFirstStepActualModeMomentum y η) (x.1, x.2) : ℂ))
  rw [torusFirstStep_actualMode_planeWave]
  ring

/-- The nonzero images of the actual moving fast covariance in the
sampled UV source rows have a common stretched-exponential bound.
Use a chart of radius one quarter of the lower bound on nonzero
period length. Constants are selected on the moving family and the
shape class before the member, torus, twist or observation (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSiteCovariance_localError
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (F : DressedDispersionSourceFastFamily) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        (T : RGTorusShape), T ∈ A.tori → ∀ (y : Fin 3 → ℂ)
        (b w : HexCoord ⧸ torusFirstStepModePeriodLattice T) (x : HexCoord),
        (x : HexCoord ⧸ torusFirstStepModePeriodLattice T) = w - b →
        momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ (T.scale : ℝ) / (24 * A.shapeConstant) →
        ‖(torusFirstStepOrientationCharacter y x * (torusFirstStepModeGauge y)⁻¹) *
            hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
              (torusFirstStepBlackModeIndex T b) (torusFirstStepWhiteModeIndex T w) -
          dressedSourceFastSpatialMatrixElement F z x‖ ≤
          C * Real.exp (-a * Real.sqrt (T.scale : ℝ)) := by
  obtain ⟨M, c, hM, hc, hdecay⟩ := F.movingFastCovariance_uniformSpatialDecay
  obtain ⟨K, hK, hbound⟩ := infraredWeightedL1_le_of_decay c 1 hc one_pos
  have hshape := A.shapeConstant_pos
  refine ⟨(c / 2) / Real.sqrt (8 * A.shapeConstant), K * M, by positivity, mul_pos hK hM, ?_⟩
  intro z T hT y b w x hx hnear
  let Γ := torusFirstStepModePeriodLattice T
  let τ := torusFirstStepOrientationCharacter y
  let θ : AddChar Γ ℂ := (τ⁻¹).compAddMonoidHom Γ.subtype
  let B : ℝ := (T.scale : ℝ) / (24 * A.shapeConstant)
  let L : ℝ := (T.scale : ℝ) / (8 * A.shapeConstant)
  let f := dressedSourceFastSpatialMatrixElement F z
  have hθ (γ : Γ) : ‖θ γ‖ = 1 := torusFirstStepOrientationCharacter_norm y (-γ.val)
  obtain ⟨hs, hm⟩ := hbound 1 M one_pos le_rfl hM.le f
    (by simpa only [one_mul] using hdecay z)
  have hsum : Summable (fun p => firstIntegrationSpatialWeight (c / 2) p * ‖f p‖) := by
    simpa only [firstIntegrationSpatialWeight, one_mul] using hs
  have hmass : firstStepPlanarWeightedNorm (c / 2) f ≤ K * M := by
    simpa only [infraredWeightedL1, firstStepPlanarWeightedNorm,
      firstIntegrationSpatialWeight, one_mul, one_pow, div_one] using hm
  have himages : Summable (fun γ : Γ => θ γ * f (x + γ.val)) := by
    apply Summable.of_norm
    simp only [norm_mul, hθ, one_mul]
    exact (movingFastSpatial_summable F z).comp_injective
      (fun _ _ h => Subtype.ext (add_left_cancel h))
  have hperiod (γ : Γ) (hγ : γ ≠ 0) :
      B + L ≤ momentumNorm ((γ.val.1 : ℝ), (γ.val.2 : ℝ)) := by
    let e := torusFirstStep_periodModeEquiv T
    let p := e.symm γ
    have hp : p.val ≠ 0 := by
      intro hzero
      apply hγ
      calc
        γ = e p := (e.apply_symm_apply γ).symm
        _ = 0 := by rw [show p = 0 from Subtype.ext hzero, map_zero]
    have hval : γ.val = torusFirstStepModeCoordinates p.val := by
      rw [← e.apply_symm_apply γ]
      rfl
    have hnorm : momentumNorm ((γ.val.1 : ℝ), (γ.val.2 : ℝ)) = ‖jetShellSite p.val‖ := by
      rw [hval]
      simp [torusFirstStepModeCoordinates, momentumNorm, jetShellSite,
        Complex.norm_def, Complex.normSq_apply, pow_two]
    rw [hnorm, show B + L = (T.scale : ℝ) / (6 * A.shapeConstant) by
      dsimp only [B, L]
      ring]
    exact torusFirstStep_period_jetShellSite_lower A hT p.val p.property hp
  rw [hmsosSampledUVSiteCovariance_eq_localImage T y F z b w x hx]
  change ‖firstStepTwistedImageSum Γ θ f x - f x‖ ≤ _
  rw [firstStepTwistedImageSum_sub_eq_remainder Γ θ f x himages]
  have h := firstStepImageRemainder_norm_le Γ θ hθ f (c / 2) B L
    (by positivity) (by dsimp [B]; positivity) (by dsimp [L]; positivity)
    hsum hperiod x hnear
  calc
    _ ≤ Real.exp (-(c / 2) * Real.sqrt L) * firstStepPlanarWeightedNorm (c / 2) f := h
    _ ≤ Real.exp (-(c / 2) * Real.sqrt L) * (K * M) :=
      mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le
    _ = _ := by
      dsimp only [L]
      rw [Real.sqrt_div (by positivity), mul_comm _ (K * M)]
      congr 2
      ring

end TiltedIsing.Impl.Transfer
