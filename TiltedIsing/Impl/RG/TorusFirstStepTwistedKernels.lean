-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusDistance
public import TiltedIsing.Impl.RG.FirstIntegrationFastDecayNode
public import TiltedIsing.Impl.RG.FirstIntegrationExternalNode
public import TiltedIsing.Impl.RG.InfraredTorusImageTranslation
public import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
public import TiltedIsing.Impl.RG.Packet
public import TiltedIsing.Impl.RG.FirstParametersProfile
public import TiltedIsing.Impl.RG.FirstIntegrationFastBoundary
public import TiltedIsing.Impl.RG.InfraredCovarianceTorusReconstruction
public import TiltedIsing.Impl.RG.InfraredTorusRemainderFourier
public import TiltedIsing.Impl.RG.TorusFirstStepTorusGram

import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Basic

/-! # Twisted first-step kernels on finite lattice quotients

The weighted periodization and local image-sum conventions follow
the proof of Theorem 5.15 [`thm:torus-first-step`]. This module reuses the actual fast
multiplier, external-leg multipliers, and finite-index quotient kernels.
-/

@[expose] public section

open Classical
open Filter
open MeasureTheory Set
open scoped BigOperators
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- Actual twisted periodization of the fast first-integration kernel on a finite quotient. -/
@[expose] noncomputable def torusFirstStepFastKernel
    (Γ : AddSubgroup (ℤ × ℤ)) (phase : Γ → ℂ)
    (D : FirstIntegrationCutoff) (q : (ℤ × ℤ) ⧸ Γ) : ℂ :=
  infraredTwistedPeriodization Γ phase (firstIntegrationFastKernel D) q

/-- Actual twisted periodization of the two external-leg kernels on a finite quotient. -/
@[expose] noncomputable def torusFirstStepExternalKernel
    (Γ : AddSubgroup (ℤ × ℤ)) (phase : Γ → ℂ)
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d : ℝ) (j : Fin 2)
    (q : (ℤ × ℤ) ⧸ Γ) : ℂ :=
  infraredTwistedPeriodization Γ phase
    (firstIntegrationExternalKernel w ζ (2 * d) j) q

/-- The actual external-leg covariance obtained by averaging its multiplier over the shifted
quotient-character grid. -/
@[expose] noncomputable def torusFirstStepExternalGridKernel
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d : ℝ) (j : Fin 2) (x : ℤ × ℤ) : ℂ :=
  (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ *
    ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
      ((kasteleynSymbol w
          (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ))) ^ (j : ℕ) *
        firstIntegrationExternalCutoffSymbol w ζ d
          (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ))) *
        Complex.exp (Complex.I * (momentumPairing
          (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) (x.1, x.2) : ℂ))

/-- Planar weighted norm in the spatial exponent used for the first-step kernels
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
@[expose] noncomputable def firstStepPlanarWeightedNorm (a : ℝ)
    (f : ℤ × ℤ → ℂ) : ℝ :=
  ∑' x : ℤ × ℤ, firstIntegrationSpatialWeight a x * ‖f x‖

/-- Weighted norm of a kernel on the Euclidean torus quotient, using its quotient distance
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
@[expose] noncomputable def firstStepTorusWeightedNorm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] (a : ℝ)
    (f : (ℤ × ℤ) ⧸ Γ → ℂ) : ℝ :=
  ∑ q : (ℤ × ℤ) ⧸ Γ,
    Real.exp (a * Real.sqrt (infraredTorusDistance Γ q)) * ‖f q‖

private def firstStepEuclideanLattice (x : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)]

private theorem firstStepEuclideanLattice_norm (x : ℤ × ℤ) :
    ‖firstStepEuclideanLattice x‖ = momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) := by
  simp [firstStepEuclideanLattice, momentumNorm, EuclideanSpace.norm_eq]

/-- Euclidean triangle inequality for the lattice radius used by the source kernels. -/
private theorem firstStep_momentumNorm_add (x y : ℤ × ℤ) :
    momentumNorm (((x + y).1 : ℝ), ((x + y).2 : ℝ)) ≤
      momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) + momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) := by
  rw [← firstStepEuclideanLattice_norm (x + y), ← firstStepEuclideanLattice_norm x,
    ← firstStepEuclideanLattice_norm y]
  have hadd : firstStepEuclideanLattice (x + y) =
      firstStepEuclideanLattice x + firstStepEuclideanLattice y := by
    ext i
    fin_cases i <;> simp [firstStepEuclideanLattice]
  rw [hadd]
  exact norm_add_le _ _

/-- The fast multiplier viewed as a function on the unit momentum torus. The central
representatives are used only to evaluate the actual multiplier on the closed Brillouin square;
the boundary-jet identities make the resulting function continuous across the identified faces. -/
@[expose] noncomputable def firstStepFastSymbolTorusLift
    (D : FirstIntegrationCutoff) (x : UnitAddTorus (Fin 2)) : ℂ :=
  firstIntegrationFastMultiplier D
    (2 * Real.pi * infraredCentralRep (x 0), 2 * Real.pi * infraredCentralRep (x 1))

private theorem firstStepFastCentralRep_lower :
    infraredCentralRep ((-(1 / 2 : ℝ)) : UnitAddCircle) = 1 / 2 := by
  have h := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2 : ℝ))
  norm_num at h
  rw [← h]
  exact infraredCentralRep_coe (by norm_num) le_rfl

/-- The torus lift of the actual fast multiplier is continuous for each cutoff selected below
the Fourier boundary. -/
theorem firstStepFastSymbolTorusLift_continuous (D : FirstIntegrationCutoff)
    (hd : D.d.1 < firstIntegrationBoundaryScale D.weights) :
    Continuous (firstStepFastSymbolTorusLift D) := by
  let cube : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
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
  have hfast : ContinuousOn (firstIntegrationFastMultiplier D) momentumSquare := by
    intro q hq
    exact (firstIntegrationFastMultiplier_contDiffAt D q hq).continuousAt.continuousWithinAt
  let g : (Fin 2 → Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) → ℝ × ℝ :=
    fun x => (2 * Real.pi * (x 0).1, 2 * Real.pi * (x 1).1)
  have hg : Continuous g := by fun_prop
  have hgrange : ∀ x, g x ∈ momentumSquare := by
    intro x
    simp only [momentumSquare, Set.mem_prod, Set.mem_Icc]
    constructor
    · constructor
      · have hx := (x 0).2.1
        nlinarith [Real.pi_pos]
      · have hx := (x 0).2.2
        nlinarith [Real.pi_pos]
    · constructor
      · have hx := (x 1).2.1
        nlinarith [Real.pi_pos]
      · have hx := (x 1).2.2
        nlinarith [Real.pi_pos]
  have hcomp : Continuous (fun x : Fin 2 → Set.Icc (-(1 / 2 : ℝ)) (1 / 2) =>
      firstIntegrationFastMultiplier D (g x)) := hfast.comp_continuous hg hgrange
  have hperX (u : ℝ) : firstIntegrationFastMultiplier D (Real.pi, u) =
      firstIntegrationFastMultiplier D (-Real.pi, u) := by
    simpa [infraredDirectionalJet] using firstIntegrationFast_boundary_jetX D hd u 0
  have hperY (u : ℝ) : firstIntegrationFastMultiplier D (u, Real.pi) =
      firstIntegrationFastMultiplier D (u, -Real.pi) := by
    simpa [infraredDirectionalJet] using firstIntegrationFast_boundary_jetY D hd u 0
  have hrep (x : Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
      2 * Real.pi * infraredCentralRep (x.1 : UnitAddCircle) =
        if x.1 = -(1 / 2 : ℝ) then Real.pi else 2 * Real.pi * x.1 := by
    by_cases hx : x.1 = -(1 / 2 : ℝ)
    · have hval : infraredCentralRep (x.1 : UnitAddCircle) = 1 / 2 := by
        rw [hx]
        exact firstStepFastCentralRep_lower
      rw [hval, if_pos hx]
      ring
    · have hgt : -(1 / 2 : ℝ) < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hx)
      rw [infraredCentralRep_coe hgt x.2.2, if_neg hx]
  have hperX' (u : ℝ) : firstIntegrationFastMultiplier D (Real.pi, u) =
      firstIntegrationFastMultiplier D (2 * Real.pi * (-(1 / 2 : ℝ)), u) := by
    convert hperX u using 1 <;> congr 1 <;> ring
  have hperY' (u : ℝ) : firstIntegrationFastMultiplier D (u, Real.pi) =
      firstIntegrationFastMultiplier D (u, 2 * Real.pi * (-(1 / 2 : ℝ))) := by
    convert hperY u using 1 <;> congr 1 <;> ring
  have heq : (firstStepFastSymbolTorusLift D) ∘ Q =
      fun x : Fin 2 → Set.Icc (-(1 / 2 : ℝ)) (1 / 2) =>
        firstIntegrationFastMultiplier D (g x) := by
    funext x
    dsimp [firstStepFastSymbolTorusLift, Q, g]
    rw [hrep (x 0), hrep (x 1)]
    by_cases h0 : (x 0).1 = -(1 / 2 : ℝ)
    · by_cases h1 : (x 1).1 = -(1 / 2 : ℝ)
      · rw [if_pos h0, if_pos h1, h0, h1]
        exact (hperX' Real.pi).trans (hperY' (2 * Real.pi * (-(1 / 2 : ℝ))))
      · rw [if_pos h0, if_neg h1, h0]
        exact hperX' (2 * Real.pi * (x 1).1)
    · by_cases h1 : (x 1).1 = -(1 / 2 : ℝ)
      · rw [if_neg h0, if_pos h1, h1]
        exact hperY' (2 * Real.pi * (x 0).1)
      · simp only [if_neg h0, if_neg h1]
  rw [heq]
  exact hcomp

/-- A chart-truncated symbol used only to compute the torus Fourier coefficients. Its lift
agrees almost everywhere with the continuous periodic lift of the actual fast multiplier. -/
@[expose] noncomputable def firstStepFastOpenChartSymbol
    (D : FirstIntegrationCutoff) (q : ℝ × ℝ) : ℂ :=
  if |q.1| < Real.pi ∧ |q.2| < Real.pi then firstIntegrationFastMultiplier D q else 0

/-- The open-chart truncation vanishes at and beyond every Brillouin face. -/
private theorem firstStepFastOpenChartSymbol_boundary_zero (D : FirstIntegrationCutoff)
    (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) :
    infraredUnitChart (firstStepFastOpenChartSymbol D) x = 0 := by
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
    rw [if_neg hbad]
  · have hi1 : i = 1 := by omega
    subst i
    have hscale : Real.pi ≤ |2 * Real.pi * x 1| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos, hi]
    have : ¬ |2 * Real.pi * x 1| < Real.pi := not_lt.mpr hscale
    have hbad : ¬ (|2 * Real.pi * x 0| < Real.pi ∧ |2 * Real.pi * x 1| < Real.pi) :=
      fun h => this h.2
    rw [if_neg hbad]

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
    (D : FirstIntegrationCutoff) (x : ℤ × ℤ) :
    normalizedFourierInverse (firstStepFastOpenChartSymbol D) x =
      normalizedFourierInverse (firstIntegrationFastMultiplier D) x := by
  unfold normalizedFourierInverse
  congr 1
  change (∫ q : ℝ × ℝ, firstStepFastFourierIntegrand
      (firstStepFastOpenChartSymbol D) x q ∂(volume.prod volume)) =
    ∫ q : ℝ × ℝ, firstStepFastFourierIntegrand
      (firstIntegrationFastMultiplier D) x q ∂(volume.prod volume)
  rw [firstStepFastFourierIntegrand_finTwoArrow (firstStepFastOpenChartSymbol D) x,
    firstStepFastFourierIntegrand_finTwoArrow (firstIntegrationFastMultiplier D) x]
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
    simp [C, momentumSquare, Set.mem_prod, Pi.le_def]
  by_cases hqC : q ∈ C
  · have hqO : q ∈ O := hq.mpr hqC
    have hpair : (q 0, q 1) ∈ momentumSquare := hpairC.mpr hqC
    have hq0 := (Set.mem_pi.mp hqO) 0 (Set.mem_univ _)
    have hq1 := (Set.mem_pi.mp hqO) 1 (Set.mem_univ _)
    have hstrict0 : |q 0| < Real.pi := by rw [abs_lt]; exact hq0
    have hstrict1 : |q 1| < Real.pi := by rw [abs_lt]; exact hq1
    simp [firstStepFastFourierIntegrand, firstStepFastOpenChartSymbol, hpair,
      hstrict0, hstrict1]
  · have hqO : q ∉ O := mt hq.mp hqC
    have hpair : (q 0, q 1) ∉ momentumSquare := mt hpairC.mp hqC
    simp [firstStepFastFourierIntegrand, hpair, hqO]

/-- The open chart's Fourier coefficients are the actual normalized inverse kernels. -/
theorem firstStepFastSymbolTorusLift_fourierCoeff (D : FirstIntegrationCutoff)
    (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift D) n =
      firstIntegrationFastKernel D (-(n 0), -(n 1)) := by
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
  have hcoeff : UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift D) n =
      UnitAddTorus.mFourierCoeff
        (infraredCentralTorusLift (infraredUnitChart (firstStepFastOpenChartSymbol D))) n := by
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
      if_pos (show |2 * Real.pi * x 0| < Real.pi ∧ |2 * Real.pi * x 1| < Real.pi from
        And.intro hinside0 hinside1)]
  rw [hcoeff]
  rw [infraredUnitChart_fourierCoeff (firstStepFastOpenChartSymbol D)
    (firstStepFastOpenChartSymbol_boundary_zero D)]
  have hnorm : normalizedFourierInverse (firstStepFastOpenChartSymbol D)
      (-(n 0), -(n 1)) = shellInverseFourierInterpolation (firstStepFastOpenChartSymbol D)
        (-(n 0 : ℝ), -(n 1 : ℝ)) :=
    by simpa only [Int.cast_neg] using
      firstIntegration_normalizedInverse_eq (firstStepFastOpenChartSymbol D) (by
        intro q hq
        by_cases hc : |q.1| < Real.pi ∧ |q.2| < Real.pi
        · have hmem : q ∈ momentumSquare := by
            dsimp [momentumSquare]
            constructor
            · exact ⟨(abs_lt.mp hc.1).1.le, (abs_lt.mp hc.1).2.le⟩
            · exact ⟨(abs_lt.mp hc.2).1.le, (abs_lt.mp hc.2).2.le⟩
          exact (hq hmem).elim
        · simp [firstStepFastOpenChartSymbol, hc]) (-(n 0), -(n 1))
  change shellInverseFourierInterpolation (firstStepFastOpenChartSymbol D)
    (-(n 0 : ℝ), -(n 1 : ℝ)) =
      normalizedFourierInverse (firstIntegrationFastMultiplier D) (-(n 0), -(n 1))
  calc
    _ = normalizedFourierInverse (firstStepFastOpenChartSymbol D) (-(n 0), -(n 1)) := hnorm.symm
    _ = normalizedFourierInverse (firstIntegrationFastMultiplier D) (-(n 0), -(n 1)) :=
      firstStepFastOpenChart_normalizedInverse_eq D _

private theorem firstStepFastSymbolTorusLift_coe (D : FirstIntegrationCutoff)
    (hd : D.d.1 < firstIntegrationBoundaryScale D.weights)
    (p : ℝ × ℝ) (hp : p ∈ momentumSquare) :
    firstStepFastSymbolTorusLift D
      (fun i => ((![p.1 / (2 * Real.pi), p.2 / (2 * Real.pi)] i : ℝ) : UnitAddCircle)) =
        firstIntegrationFastMultiplier D p := by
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
      rw [hval, if_pos ht]
      ring
    · have hgt : -(1 / 2 : ℝ) < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      have hupper : t.1 ≤ 1 / 2 := t.2.2
      rw [infraredCentralRep_coe hgt hupper, if_neg ht]
  have hp0eq : 2 * Real.pi * u 0 = p.1 := by
    dsimp [u]
    field_simp
  have hp1eq : 2 * Real.pi * u 1 = p.2 := by
    dsimp [u]
    field_simp
  have hperX (v : ℝ) : firstIntegrationFastMultiplier D (Real.pi, v) =
      firstIntegrationFastMultiplier D (-Real.pi, v) := by
    simpa only [infraredDirectionalJet] using firstIntegrationFast_boundary_jetX D hd v 0
  have hperY (v : ℝ) : firstIntegrationFastMultiplier D (v, Real.pi) =
      firstIntegrationFastMultiplier D (v, -Real.pi) := by
    simpa only [infraredDirectionalJet] using firstIntegrationFast_boundary_jetY D hd v 0
  change firstIntegrationFastMultiplier D
    (2 * Real.pi * infraredCentralRep (u 0 : UnitAddCircle),
      2 * Real.pi * infraredCentralRep (u 1 : UnitAddCircle)) =
        firstIntegrationFastMultiplier D (p.1, p.2)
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
      rw [if_pos h0, if_pos h1, hp0, hp1]
      exact (hperX Real.pi).trans (hperY (-Real.pi))
    · rw [if_pos h0, if_neg h1, hp0, hp1eq]
      exact hperX p.2
  · by_cases h1 : u 1 = -(1 / 2 : ℝ)
    · have hp1 : p.2 = -Real.pi := by rw [← hp1eq, h1]; ring
      rw [if_neg h0, if_pos h1, hp1, hp0eq]
      exact hperY p.1
    · rw [if_neg h0, if_neg h1, hp0eq, hp1eq]

/-- A cutoff selected in the source's small-radius regime. Its radius keeps the fast multiplier
inside the Fourier boundary and the external profile support inside the Brillouin square
(Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]). -/
structure TorusFirstStepCutoff where
  cutoff : FirstIntegrationCutoff
  profile : FirstParametersProfile
  usesProfile : FirstParametersUsesProfile cutoff profile
  insideFourierBoundary : cutoff.d.1 < firstIntegrationBoundaryScale cutoff.weights
  /-- The source-selected radius keeps the profile's support at external scale `2d`
  strictly inside the Brillouin square (Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]). -/
  externalSupportInsideFourierBoundary :
    2 * cutoff.d.1 < firstIntegrationBoundaryScale cutoff.weights
  radius_le_half : cutoff.d.1 ≤ 1 / 2

/-- The lattice Fourier series of the first-step fast kernel recovers the
fast multiplier throughout the closed Brillouin square. -/
theorem firstStepFastKernel_lattice_fourier (D : FirstIntegrationCutoff)
    (hd : D.d.1 < firstIntegrationBoundaryScale D.weights)
    (hf : Summable (fun z : ℤ × ℤ => ‖firstIntegrationFastKernel D z‖))
    (p : ℝ × ℝ) (hp : p ∈ momentumSquare) :
    (∑' z : ℤ × ℤ, firstIntegrationFastKernel D z *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) =
        firstIntegrationFastMultiplier D p := by
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    (finTwoArrowEquiv ℤ).trans (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ))
  have hcoeff (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift D) n =
        firstIntegrationFastKernel D (e n) := by
    rw [firstStepFastSymbolTorusLift_fourierCoeff]
    simp [e, finTwoArrowEquiv]
  have hsum : Summable
      (UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift D)) := by
    have hcoeffFun : UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift D) =
        fun n => firstIntegrationFastKernel D (e n) := funext hcoeff
    rw [hcoeffFun]
    exact (e.summable_iff).2 (hf.of_norm)
  let P : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨firstStepFastSymbolTorusLift D, firstStepFastSymbolTorusLift_continuous D hd⟩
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
  have hvalue : P (fun i => (u i : UnitAddCircle)) = firstIntegrationFastMultiplier D p := by
    change firstStepFastSymbolTorusLift D (fun i => (u i : UnitAddCircle)) = _
    exact firstStepFastSymbolTorusLift_coe D hd p hp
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
    <;> ring
  change (∑' n, UnitAddTorus.mFourierCoeff (firstStepFastSymbolTorusLift D) n •
    UnitAddTorus.mFourier n (fun i => (u i : UnitAddCircle))) = _ at hseries
  simp only [hcoeff, hphase, smul_eq_mul] at hseries
  calc
    _ = ∑' n : Fin 2 → ℤ, firstIntegrationFastKernel D (e n) *
        Complex.exp (-Complex.I *
          (momentumPairing p (((e n).1 : ℝ), ((e n).2 : ℝ)) : ℂ)) :=
      (e.tsum_eq (fun z : ℤ × ℤ => firstIntegrationFastKernel D z *
        Complex.exp (-Complex.I * (momentumPairing p ((z.1 : ℝ), (z.2 : ℝ)) : ℂ)))).symm
    _ = firstIntegrationFastMultiplier D p := hseries

/-- The sampled planar external profile has its original Fourier multiplier
on the momentum square, including the once differentiated profile. -/
theorem firstStepExternalKernel_lattice_fourier
    (D : TorusFirstStepCutoff) (j : Fin 2)
    (hsmall : 2 * D.cutoff.d.1 <
      firstIntegrationBoundaryScale D.cutoff.weights)
    (hf : Summable (fun z : ℤ × ℤ =>
      ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
        (2 * D.cutoff.d.1) j z‖))
    (p : ℝ × ℝ) (hp : p ∈ momentumSquare) :
    (∑' z : ℤ × ℤ,
      firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
        (2 * D.cutoff.d.1) j z *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) =
        (kasteleynSymbol D.cutoff.weights p)^(j : ℕ) *
          firstIntegrationExternalCutoffSymbol D.cutoff.weights D.profile.toFun
            (2 * D.cutoff.d.1) p := by
  let m : ℝ × ℝ → ℂ := fun q => (kasteleynSymbol D.cutoff.weights q)^(j : ℕ) *
    firstIntegrationExternalCutoffSymbol D.cutoff.weights D.profile.toFun
      (2 * D.cutoff.d.1) q
  have hd0 : 0 < D.cutoff.d.1 := D.cutoff.d.2
  have hdExt : 0 < 2 * D.cutoff.d.1 := mul_pos (by norm_num) hd0
  have hregular := firstIntegrationExternalSymbol_regular D.cutoff.weights
    D.profile.gevrey.1
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ × ℝ) 2) D.profile.support)
    (2 * D.cutoff.d.1) hdExt j
  have hzero (q : ℝ × ℝ) (hq : q ∉ momentumSquare) : m q = 0 := by
    change (kasteleynSymbol D.cutoff.weights q)^(j : ℕ) *
      firstIntegrationExternalCutoffSymbol D.cutoff.weights D.profile.toFun
        (2 * D.cutoff.d.1) q = 0
    rw [firstIntegrationExternalCutoffSymbol_zero_off_square D.cutoff.weights
      D.profile.support (2 * D.cutoff.d.1) hdExt hsmall q hq, mul_zero]
  have hboundary (q : ℝ × ℝ)
      (hq : |q.1| = Real.pi ∨ |q.2| = Real.pi) : m q = 0 := by
    have hqnorm : Real.pi ≤ ‖q‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases hq with hq | hq
      · rw [← hq]
        exact le_max_left _ _
      · rw [← hq]
        exact le_max_right _ _
    have hscale : 4 * D.cutoff.d.1 +
        max (liquidRootAngle₁ D.cutoff.weights) (liquidRootAngle₂ D.cutoff.weights) <
          Real.pi := by
      unfold firstIntegrationBoundaryScale at hsmall
      nlinarith
    have hroots := firstIntegration_liquidRoot_norm D.cutoff.weights
    have hplus : 4 * D.cutoff.d.1 <
        ‖q - liquidRootPlus D.cutoff.weights‖ := by
      have htriangle := norm_sub_norm_le q (liquidRootPlus D.cutoff.weights)
      rw [hroots.1] at htriangle
      have hprod := momentumProductNorm_le (q - liquidRootPlus D.cutoff.weights)
      linarith
    have hminus : 4 * D.cutoff.d.1 <
        ‖q - liquidRootMinus D.cutoff.weights‖ := by
      have htriangle := norm_sub_norm_le q (liquidRootMinus D.cutoff.weights)
      rw [hroots.2] at htriangle
      have hprod := momentumProductNorm_le (q - liquidRootMinus D.cutoff.weights)
      linarith
    have hplus' : 2 * (2 * D.cutoff.d.1) <
        ‖q - liquidRootPlus D.cutoff.weights‖ := by
      nlinarith [hplus]
    have hminus' : 2 * (2 * D.cutoff.d.1) <
        ‖q - liquidRootMinus D.cutoff.weights‖ := by
      nlinarith [hminus]
    have hplusZero := (firstIntegrationExternalChart_plateau D.profile.plateau
      D.profile.support (2 * D.cutoff.d.1) hdExt
      (liquidRootPlus D.cutoff.weights) q).2 hplus'
    have hminusZero := (firstIntegrationExternalChart_plateau D.profile.plateau
      D.profile.support (2 * D.cutoff.d.1) hdExt
      (liquidRootMinus D.cutoff.weights) q).2 hminus'
    change (kasteleynSymbol D.cutoff.weights q)^(j : ℕ) *
      firstIntegrationExternalCutoffSymbol D.cutoff.weights D.profile.toFun
        (2 * D.cutoff.d.1) q = 0
    simp [firstIntegrationExternalCutoffSymbol, hplusZero, hminusZero]
  have hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) →
      infraredUnitChart m x = 0 := by
    intro x hx
    let q : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    change m q = 0
    by_cases hqmem : q ∈ momentumSquare
    · rcases hx with ⟨i, hi⟩
      have hi' : i = 0 ∨ i = 1 := by omega
      have hqProd := Set.mem_prod.mp hqmem
      rcases hi' with rfl | rfl
      · have hqlo : Real.pi ≤ |q.1| := by
          dsimp [q]
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          nlinarith [Real.pi_pos, hi]
        have hqhi : |q.1| ≤ Real.pi := abs_le.mpr ⟨hqProd.1.1, hqProd.1.2⟩
        exact hboundary q (Or.inl (le_antisymm hqhi hqlo))
      · have hqlo : Real.pi ≤ |q.2| := by
          dsimp [q]
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          nlinarith [Real.pi_pos, hi]
        have hqhi : |q.2| ≤ Real.pi := abs_le.mpr ⟨hqProd.2.1, hqProd.2.2⟩
        exact hboundary q (Or.inr (le_antisymm hqhi hqlo))
    · exact hzero q hqmem
  have hpProd := Set.mem_prod.mp hp
  have hkernelSummable : Summable (fun z : ℤ × ℤ =>
      firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
        (2 * D.cutoff.d.1) j z) := hf.of_norm
  have hs : Summable (fun z : ℤ × ℤ =>
      shellInverseFourierInterpolation m ((z.1 : ℝ), (z.2 : ℝ))) := by
    simpa [firstIntegrationExternalKernel, m] using hkernelSummable
  have hfourier := infraredSymbol_lattice_fourier m hregular.1 hz hs p
    ⟨abs_le.mpr ⟨hpProd.1.1, hpProd.1.2⟩, abs_le.mpr ⟨hpProd.2.1, hpProd.2.2⟩⟩
  simpa [firstIntegrationExternalKernel, m, momentumPairing] using hfourier

/-- The fast multiplier average equals the twisted image sum at any
specified pair of integer lifts. -/
theorem firstStepFastGridCovariance_eq_image
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ x, ‖τ x‖ = 1) (hd : D.d.1 < firstIntegrationBoundaryScale D.weights)
    (hf : Summable (fun z : ℤ × ℤ => ‖firstIntegrationFastKernel D z‖))
    (x y : ℤ × ℤ) :
    torusFirstStepFastGridCovariance D Γ τ x y =
      infraredTorusImageCovariance Γ τ (firstIntegrationFastKernel D) (x - y) := by
  rw [infraredTorusImageCovariance_fourier_of_lattice_fourier Γ τ hτ
    (firstIntegrationFastKernel D) hf (firstIntegrationFastMultiplier D)
    (fun p hp => firstStepFastKernel_lattice_fourier D hd hf p (by
      apply Set.mem_prod.mpr
      exact ⟨Set.mem_Icc.mpr (abs_le.mp hp.1), Set.mem_Icc.mpr (abs_le.mp hp.2)⟩))
    (x - y)]
  have hcard :
      (((Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹ : ℝ) : ℂ) =
        (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ := by
    exact Complex.ofReal_inv _
  unfold torusFirstStepFastGridCovariance torusFirstStepGridPoint
    torusFirstStepIntegerPoint
  rw [hcard]
  apply congrArg (fun z : ℂ => (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro χ hχ
  simp [singularTwistTorusMomentum, momentumPairing, Int.cast_sub]

private theorem firstStepExternalGridKernel_eq_image
    (D : TorusFirstStepCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ x, ‖τ x‖ = 1) (j : Fin 2)
    (hf : Summable (fun z : ℤ × ℤ =>
      ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
        (2 * D.cutoff.d.1) j z‖)) (x : ℤ × ℤ) :
    torusFirstStepExternalGridKernel Γ τ D.cutoff.weights D.profile.toFun
      (2 * D.cutoff.d.1) j x =
        infraredTorusImageCovariance Γ τ
          (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
            (2 * D.cutoff.d.1) j) x := by
  rw [infraredTorusImageCovariance_fourier_of_lattice_fourier Γ τ hτ
    (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
      (2 * D.cutoff.d.1) j) hf
    (fun q => (kasteleynSymbol D.cutoff.weights q)^(j : ℕ) *
      firstIntegrationExternalCutoffSymbol D.cutoff.weights D.profile.toFun
        (2 * D.cutoff.d.1) q)
    (fun p hp => firstStepExternalKernel_lattice_fourier D j
      D.externalSupportInsideFourierBoundary hf p (by
        apply Set.mem_prod.mpr
        exact ⟨Set.mem_Icc.mpr (abs_le.mp hp.1),
          Set.mem_Icc.mpr (abs_le.mp hp.2)⟩))
    x]
  unfold torusFirstStepExternalGridKernel
  apply congrArg (fun z : ℂ => (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro χ hχ
  simp [singularTwistTorusMomentum, momentumPairing]

/-- The nonzero-image remainder in the local gauge of a twisted covariance. -/
@[expose] noncomputable def firstStepImageRemainder
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ)
    (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ) : ℂ :=
  ∑' γ : Γ, if γ = 0 then 0 else τ γ * f (x + γ.val)

/-- A twisted kernel written in a chosen local lift, as in the image formula in the proof of Theorem 5.15 [`thm:torus-first-step`]. -/
@[expose] noncomputable def firstStepTwistedImageSum
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ)
    (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ) : ℂ :=
  ∑' γ : Γ, τ γ * f (x + γ.val)

/-- The local twisted sum is the planar term plus its nonzero images. -/
theorem firstStepTwistedImageSum_sub_eq_remainder
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ)
    (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ)
    (hf : Summable (fun γ : Γ => τ γ * f (x + γ.val))) :
    firstStepTwistedImageSum Γ τ f x - f x = firstStepImageRemainder Γ τ f x := by
  have hs := hf.tsum_eq_add_tsum_ite (0 : Γ)
  simpa [firstStepTwistedImageSum, firstStepImageRemainder] using
    congrArg (fun z : ℂ => z - f x) hs

/-- Exponential planar summability gives a uniform absolute bound on every nonzero image, once
the shortest nonzero period is farther than the observation ball. -/
theorem firstStepImageRemainder_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ)
    (hτ : ∀ γ, ‖τ γ‖ = 1) (f : ℤ × ℤ → ℂ) (a B L : ℝ)
    (ha : 0 < a) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hf : Summable (fun y : ℤ × ℤ => firstIntegrationSpatialWeight a y * ‖f y‖))
    (hperiod : ∀ γ : Γ, γ ≠ 0 → B + L ≤ momentumNorm ((γ.val.1 : ℝ), (γ.val.2 : ℝ)))
    (x : ℤ × ℤ) (hx : momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B) :
    ‖firstStepImageRemainder Γ τ f x‖ ≤
      Real.exp (-a * Real.sqrt L) * firstStepPlanarWeightedNorm a f := by
  let g : ℤ × ℤ → ℝ := fun y => firstIntegrationSpatialWeight a y * ‖f y‖
  have hg : Summable g := by simpa only [g] using hf
  have hgnonneg : ∀ y, 0 ≤ g y := by
    intro y
    dsimp [g, firstIntegrationSpatialWeight]
    positivity
  have hinj : Function.Injective (fun γ : Γ => x + γ.val) := by
    intro γ₁ γ₂ h
    apply Subtype.ext
    exact add_left_cancel h
  have hcomp : Summable (fun γ : Γ => g (x + γ.val)) := hg.comp_injective hinj
  let major : Γ → ℝ := fun γ => Real.exp (-a * Real.sqrt L) * g (x + γ.val)
  have hmajor : Summable major := by
    simpa only [major] using hcomp.mul_left (Real.exp (-a * Real.sqrt L))
  have hperiodRadius (γ : Γ) (hγ : γ ≠ 0) :
      L ≤ momentumNorm (((x + γ.val).1 : ℝ), ((x + γ.val).2 : ℝ)) := by
    have htri := firstStep_momentumNorm_add (x + γ.val) (-x)
    have hadd : (x + γ.val) + (-x) = γ.val := by ext <;> simp
    have hneg : momentumNorm (((-x).1 : ℝ), ((-x).2 : ℝ)) =
        momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) := by
      simp [momentumNorm]
    rw [hadd, hneg] at htri
    have hr := hperiod γ hγ
    dsimp [momentumNorm] at hx hr htri ⊢
    nlinarith
  have hweight (γ : Γ) (hγ : γ ≠ 0) :
      1 ≤ Real.exp (-a * Real.sqrt L) * firstIntegrationSpatialWeight a (x + γ.val) := by
    rw [firstIntegrationSpatialWeight, ← Real.exp_add]
    have hsqrt := Real.sqrt_le_sqrt (hperiodRadius γ hγ)
    exact Real.one_le_exp (by nlinarith)
  have hterm (γ : Γ) :
      ‖(if γ = 0 then (0 : ℂ) else τ γ * f (x + γ.val))‖ ≤ major γ := by
    by_cases hγ : γ = 0
    · simp [hγ, major, g, firstIntegrationSpatialWeight]
      positivity
    · rw [if_neg hγ, norm_mul, hτ γ, one_mul]
      dsimp [major, g]
      calc
        ‖f (x + γ.val)‖ ≤
            (Real.exp (-a * Real.sqrt L) * firstIntegrationSpatialWeight a (x + γ.val)) *
              ‖f (x + γ.val)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (hweight γ hγ)
        _ = Real.exp (-a * Real.sqrt L) *
              (firstIntegrationSpatialWeight a (x + γ.val) * ‖f (x + γ.val)‖) := by ring
  have htailNorm : Summable (fun γ : Γ =>
      ‖(if γ = 0 then (0 : ℂ) else τ γ * f (x + γ.val))‖) :=
    hmajor.of_nonneg_of_le (fun γ => norm_nonneg _) hterm
  calc
    _ ≤ ∑' γ : Γ, ‖(if γ = 0 then (0 : ℂ) else τ γ * f (x + γ.val))‖ := by
      exact norm_tsum_le_tsum_norm htailNorm
    _ ≤ ∑' γ : Γ, major γ := htailNorm.tsum_le_tsum hterm hmajor
    _ = Real.exp (-a * Real.sqrt L) * ∑' γ : Γ, g (x + γ.val) := tsum_mul_left
    _ ≤ Real.exp (-a * Real.sqrt L) * ∑' y : ℤ × ℤ, g y := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact tsum_comp_le_tsum_of_inj hg hgnonneg hinj
    _ = _ := by simp [firstStepPlanarWeightedNorm, g]

/-- Split a twisted image covariance into its planar zero image and its nonzero-image remainder. -/
theorem infraredTorusImageCovariance_sub_eq_firstStepImageRemainder
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ)
    (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ)
    (hf : Summable (fun γ : Γ => τ γ.val * f (x + γ.val))) :
    infraredTorusImageCovariance Γ τ f x - f x =
      firstStepImageRemainder Γ (τ.compAddMonoidHom Γ.subtype) f x := by
  rw [infraredTorusImageCovariance_eq_image_sum]
  have hs := hf.tsum_eq_add_tsum_ite (0 : Γ)
  simpa [firstStepImageRemainder] using congrArg (fun z : ℂ => z - f x) hs

/-- Periods escape uniformly if every nonzero vector in the period subgroup eventually leaves
each bounded Euclidean ball. -/
def FirstStepPeriodsEscape (Γ : ℕ → AddSubgroup (ℤ × ℤ)) : Prop :=
  ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ γ : Γ n, γ ≠ 0 →
    R ≤ momentumNorm ((γ.val.1 : ℝ), (γ.val.2 : ℝ))

/-- A sequence of finite torus quotients whose nonzero periods escape every bounded region as
 the torus scale grows (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
structure FirstStepTorusFamily where
  lattice : ℕ → AddSubgroup (ℤ × ℤ)
  finiteQuotient : ∀ n, Fintype ((ℤ × ℤ) ⧸ lattice n)
  periodsEscape : FirstStepPeriodsEscape lattice

/-- For an exponentially weighted summable planar kernel, twisted image covariances converge
locally uniformly to the planar kernel along every family whose nonzero periods escape. The
estimate is uniform in all unitary ambient characters. -/
theorem firstStepTwistedImageSum_uniform_local_limit
    (f : ℤ × ℤ → ℂ) (a : ℝ) (ha : 0 < a)
    (hf : Summable (fun y : ℤ × ℤ => firstIntegrationSpatialWeight a y * ‖f y‖))
    (Γ : ℕ → AddSubgroup (ℤ × ℤ)) (τ : ∀ n, AddChar (Γ n) ℂ)
    (hτ : ∀ n γ, ‖τ n γ‖ = 1) (hescape : FirstStepPeriodsEscape Γ) :
    ∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℤ × ℤ,
        momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B →
        ‖firstStepTwistedImageSum (Γ n) (τ n) f x - f x‖ < ε := by
  intro B hB ε hε
  let W := firstStepPlanarWeightedNorm a f
  have hW : 0 ≤ W := by
    dsimp [W, firstStepPlanarWeightedNorm]
    apply tsum_nonneg
    intro x
    dsimp [firstIntegrationSpatialWeight]
    positivity
  have hsqrt : Tendsto (fun u : ℝ => -a * Real.sqrt u) atTop atBot := by
    simpa [mul_comm] using
      (Real.tendsto_sqrt_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  have hexp : Tendsto (fun u : ℝ => Real.exp (-a * Real.sqrt u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hsqrt
  have hdecay : Tendsto (fun u : ℝ => Real.exp (-a * Real.sqrt u) * W) atTop (𝓝 0) := by
    simpa using hexp.mul_const W
  have heventually : ∀ᶠ u : ℝ in atTop, Real.exp (-a * Real.sqrt u) * W < ε :=
    hdecay.eventually_lt tendsto_const_nhds hε
  obtain ⟨U, hU⟩ := (Filter.eventually_atTop.1 heventually)
  let L := max U 0
  have hL : 0 ≤ L := le_max_right U 0
  have hUL : U ≤ L := le_max_left U 0
  have hsmall : Real.exp (-a * Real.sqrt L) * W < ε := hU L hUL
  obtain ⟨N, hN⟩ := hescape (B + L)
  refine ⟨N, ?_⟩
  intro n hn x hx
  have hperiod : ∀ γ : Γ n, γ ≠ 0 → B + L ≤
      momentumNorm ((γ.val.1 : ℝ), (γ.val.2 : ℝ)) := hN n hn
  have hτn : ∀ γ : Γ n, ‖(τ n) γ‖ = 1 := fun γ => hτ n γ
  have hfUnweighted : Summable (fun y : ℤ × ℤ => ‖f y‖) := by
    apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro y
    have hw : 1 ≤ firstIntegrationSpatialWeight a y := by
      unfold firstIntegrationSpatialWeight
      exact Real.one_le_exp (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (norm_nonneg (f y))
  have hinj : Function.Injective (fun γ : Γ n => x + γ.val) := by
    intro γ₁ γ₂ h
    apply Subtype.ext
    change x + γ₁.val = x + γ₂.val at h
    exact add_left_cancel h
  have hcomp := hfUnweighted.comp_injective hinj
  have hnormsum : Summable (fun γ : Γ n => ‖(τ n) γ * f (x + γ.val)‖) := by
    have heq : (fun γ : Γ n => ‖(τ n) γ * f (x + γ.val)‖) =
        (fun γ : Γ n => ‖f (x + γ.val)‖) := by
      funext γ
      rw [norm_mul, hτn, one_mul]
    rw [heq]
    exact hcomp
  have hfull := hnormsum.of_norm
  rw [firstStepTwistedImageSum_sub_eq_remainder (Γ n) (τ n) f x hfull]
  have htail := firstStepImageRemainder_norm_le (Γ n)
    (τ n) hτn f a B L ha hB hL hf hperiod x hx
  exact htail.trans_lt (by simpa [W] using hsmall)

/-- The twisted periodization contracts the weighted torus `ℓ¹` norm by the planar weighted
`ℓ¹` norm, uniformly over every unitary boundary character
(the proof of Theorem 5.15 [`thm:torus-first-step`]). Applying this theorem to the actual fast and external
kernels is justified by `torusFirstStepPlanarKernelWeightedSummability` below. -/
theorem torusFirstStep_twistedKernel_weightedNorms
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : Γ → ℂ) (hphase : ∀ γ, ‖phase γ‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (f : ℤ × ℤ → ℂ)
    (hf : Summable (fun x => firstIntegrationSpatialWeight a x * ‖f x‖)) :
    firstStepTorusWeightedNorm Γ a (infraredTwistedPeriodization Γ phase f) ≤
      firstStepPlanarWeightedNorm a f := by
  have hf' : Summable (fun x : ℤ × ℤ => Real.exp
      (((2 * a) / 2) * Real.sqrt (1 * momentumNorm (x.1, x.2))) * ‖f x‖) := by
    simpa only [firstIntegrationSpatialWeight, one_mul,
      show (2 * a) / 2 = a by ring] using hf
  have h := infraredTwistedPeriodization_distance_weighted_l1_le
    Γ phase hphase 1 (2 * a) (by norm_num) (by positivity) f hf'
  simpa only [firstStepTorusWeightedNorm, firstStepPlanarWeightedNorm,
    firstIntegrationSpatialWeight, one_mul,
    show (2 * a) / 2 = a by ring] using h

/-- Planar weighted summability for the actual fast and external-leg kernels at the fixed small
source cutoff. The fast clause is `prop:conditional-first-step#fast-propagator-decay`; the two
external clauses are `st:first-external`, with the cutoff-compatible profile. -/
theorem torusFirstStepPlanarKernelWeightedSummability
    (w : LiquidHoneycombWeights) (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile)
    (hDw : D.weights = w) (hsmall : D.d.1 < firstIntegrationBoundaryScale w)
    (hDle : D.d.1 ≤ 1 / 2) :
    (∃ aFast : ℝ, 0 < aFast ∧
      Summable (fun x : ℤ × ℤ => firstIntegrationSpatialWeight aFast x *
        ‖firstIntegrationFastKernel D x‖)) ∧
    ∃ aExt : ℝ, 0 < aExt ∧ ∀ j : Fin 2,
      Summable (fun x : ℤ × ℤ => firstIntegrationSpatialWeight aExt x *
        ‖firstIntegrationExternalKernel w ζ.toFun (2 * D.d.1) j x‖) := by
  have hsmallD : D.d.1 < firstIntegrationBoundaryScale D.weights := by
    simpa only [hDw] using hsmall
  obtain ⟨aFast, haFast, hfast⟩ := firstIntegrationFastKernel_weightedSummable D hsmallD
  obtain ⟨C, c, hC, hc, hnode⟩ := firstExternalNode w ζ.gevrey ζ.support ζ.plateau
  let d₀ : ℝ := D.d.1
  have hd₀ : 0 < d₀ := D.d.2
  have hd₀le : d₀ ≤ 1 / 2 := hDle
  let aExt : ℝ := c * Real.sqrt d₀ / 4
  have haExt : 0 < aExt := by dsimp [aExt]; positivity
  have haExtsmall : aExt < c * Real.sqrt d₀ / 2 := by
    dsimp [aExt]
    nlinarith [mul_pos hc (Real.sqrt_pos.2 hd₀)]
  refine ⟨⟨aFast, haFast, hfast⟩, aExt, haExt, ?_⟩
  intro j
  exact ((hnode d₀ hd₀ hd₀le).2.2.2 j aExt haExtsmall).2.1

/-- Kernel value in the original character gauge: the ambient unitary character multiplies the
local image sum. This is the quotient Fourier kernel of the character-gauged planar kernel. -/
@[expose] noncomputable def firstStepTwistedKernelValue
    (Γ : AddSubgroup (ℤ × ℤ)) (θ : AddChar (ℤ × ℤ) ℂ)
    (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ) : ℂ :=
  infraredTwistedPeriodization Γ (fun _ => 1) (fun y => θ y * f y)
    (x : (ℤ × ℤ) ⧸ Γ)

/-- The original-gauge kernel value is the local-gauge image sum times its unit lift phase
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem firstStepTwistedKernelValue_eq_phase_mul_imageSum
    (Γ : AddSubgroup (ℤ × ℤ)) (θ : AddChar (ℤ × ℤ) ℂ)
    (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ) :
    firstStepTwistedKernelValue Γ θ f x = θ x *
      firstStepTwistedImageSum Γ (θ.compAddMonoidHom Γ.subtype) f x := by
  calc
    _ = θ x * infraredTorusImageCovariance Γ θ f x := by
      unfold firstStepTwistedKernelValue infraredTorusImageCovariance
      simp [mul_assoc, (θ.val_isUnit x).ne_zero]
    _ = θ x * firstStepTwistedImageSum Γ (θ.compAddMonoidHom Γ.subtype) f x := by
      rw [infraredTorusImageCovariance_eq_image_sum]
      rfl

/-- Multiplication by the unit gauge phase preserves the local image-sum error. -/
theorem firstStepTwistedKernelValue_error_norm_eq
    (Γ : AddSubgroup (ℤ × ℤ)) (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ x, ‖θ x‖ = 1) (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ) :
    ‖firstStepTwistedKernelValue Γ θ f x - θ x * f x‖ =
      ‖firstStepTwistedImageSum Γ (θ.compAddMonoidHom Γ.subtype) f x - f x‖ := by
  rw [firstStepTwistedKernelValue_eq_phase_mul_imageSum, ← mul_sub, norm_mul, hθ, one_mul]

/-- Uniform local convergence of the actual torus kernel value in the original character
gauge. The phase factor is retained in the kernel and in its planar limit. -/
theorem firstStepTwistedKernelValue_uniform_local_limit
    (f : ℤ × ℤ → ℂ) (a : ℝ) (ha : 0 < a)
    (hf : Summable (fun y : ℤ × ℤ => firstIntegrationSpatialWeight a y * ‖f y‖))
    (T : FirstStepTorusFamily) (θ : ∀ n, AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ n x, ‖θ n x‖ = 1) :
    ∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℤ × ℤ,
        momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B →
        ‖firstStepTwistedKernelValue (T.lattice n) (θ n) f x - θ n x * f x‖ < ε := by
  have himage := firstStepTwistedImageSum_uniform_local_limit f a ha hf T.lattice
    (fun n => (θ n).compAddMonoidHom (T.lattice n).subtype)
    (fun n γ => hθ n γ.val) T.periodsEscape
  intro B hB ε hε
  obtain ⟨N, hN⟩ := himage B hB ε hε
  refine ⟨N, ?_⟩
  intro n hn x hx
  rw [firstStepTwistedKernelValue_error_norm_eq (T.lattice n) (θ n) (hθ n) f x]
  exact hN n hn x hx

/-- `thm:torus-first-step#twisted-kernels` (the proof of Theorem 5.15 [`thm:torus-first-step`]): the
actual fast and external kernels periodize with weighted torus norms bounded by their planar
norms. The shifted-character grid averages are identified with those twisted periodizations by
Poisson summation. The external profile is the fixed cutoff-compatible profile at physical radius
`2 * D.cutoff.d.1`; its support lies inside the Brillouin square under the source-selected small
radius condition. The local-gauge image sums and phase-gauged kernel values converge uniformly on
bounded sets. -/
theorem torusFirstStep_twistedKernels_node (D : TorusFirstStepCutoff) :
    ∃ aFast aExt : ℝ, 0 < aFast ∧ 0 < aExt ∧
      Summable (fun x : ℤ × ℤ => firstIntegrationSpatialWeight aFast x *
        ‖firstIntegrationFastKernel D.cutoff x‖) ∧
      (∀ j : Fin 2, Summable (fun x : ℤ × ℤ => firstIntegrationSpatialWeight aExt x *
        ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
          (2 * D.cutoff.d.1) j x‖)) ∧
      (∀ (T : FirstStepTorusFamily)
        (τ : ∀ n, AddChar (T.lattice n) ℂ),
        (∀ n γ, ‖τ n γ‖ = 1) →
        (∀ n, letI := T.finiteQuotient n
          firstStepTorusWeightedNorm (T.lattice n) aFast
            (torusFirstStepFastKernel (T.lattice n) (τ n) D.cutoff) ≤
              firstStepPlanarWeightedNorm aFast
                (firstIntegrationFastKernel D.cutoff)) ∧
        (∀ n (j : Fin 2), letI := T.finiteQuotient n
          firstStepTorusWeightedNorm (T.lattice n) aExt
            (torusFirstStepExternalKernel (T.lattice n) (τ n) D.cutoff.weights
              D.profile.toFun D.cutoff.d.1 j) ≤
              firstStepPlanarWeightedNorm aExt
                (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
                  (2 * D.cutoff.d.1) j)) ∧
        (∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℤ × ℤ,
            momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B →
            ‖firstStepTwistedImageSum (T.lattice n) (τ n)
                (firstIntegrationFastKernel D.cutoff) x -
              firstIntegrationFastKernel D.cutoff x‖ < ε) ∧
        (∀ j : Fin 2, ∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℤ × ℤ,
            momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B →
            ‖firstStepTwistedImageSum (T.lattice n) (τ n)
                (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
                  (2 * D.cutoff.d.1) j) x -
              firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
                (2 * D.cutoff.d.1) j x‖ < ε)) ∧
      (∀ (T : FirstStepTorusFamily)
        (θ : ∀ n, AddChar (ℤ × ℤ) ℂ),
        (∀ n x, ‖θ n x‖ = 1) →
        (∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℤ × ℤ,
            momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B →
            ‖firstStepTwistedKernelValue (T.lattice n) (θ n)
                (firstIntegrationFastKernel D.cutoff) x -
              θ n x * firstIntegrationFastKernel D.cutoff x‖ < ε) ∧
        (∀ j : Fin 2, ∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℤ × ℤ,
            momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B →
            ‖firstStepTwistedKernelValue (T.lattice n) (θ n)
                (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
                  (2 * D.cutoff.d.1) j) x -
              θ n x * firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
                (2 * D.cutoff.d.1) j x‖ < ε)) ∧
      (∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (q : (ℤ × ℤ) ⧸ Γ),
        (∀ x, ‖τ x‖ = 1) →
        torusFirstStepFastGridCovariance D.cutoff Γ τ
          (infraredTorusImageEquiv Γ (q, 0)) 0 =
          torusFirstStepFastKernel Γ (fun γ : Γ => τ γ) D.cutoff q) ∧
      (∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (j : Fin 2) (q : (ℤ × ℤ) ⧸ Γ),
        (∀ x, ‖τ x‖ = 1) →
        torusFirstStepExternalGridKernel Γ τ D.cutoff.weights D.profile.toFun
          (2 * D.cutoff.d.1) j (infraredTorusImageEquiv Γ (q, 0)) =
          torusFirstStepExternalKernel Γ (fun γ : Γ => τ γ) D.cutoff.weights
            D.profile.toFun D.cutoff.d.1 j q) := by
  have hDle : D.cutoff.d.1 ≤ 1 / 2 := D.radius_le_half
  obtain ⟨⟨aFast, haFast, hfast⟩, aExt, haExt, hext⟩ :=
    torusFirstStepPlanarKernelWeightedSummability D.cutoff.weights D.cutoff
      D.profile rfl D.insideFourierBoundary hDle
  refine ⟨aFast, aExt, haFast, haExt, hfast, hext, ?_, ?_, ?_⟩
  · intro T τ hτ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      letI : Fintype ((ℤ × ℤ) ⧸ T.lattice n) := T.finiteQuotient n
      change firstStepTorusWeightedNorm (T.lattice n) aFast
        (infraredTwistedPeriodization (T.lattice n) (τ n)
          (firstIntegrationFastKernel D.cutoff)) ≤ _
      exact torusFirstStep_twistedKernel_weightedNorms (T.lattice n) (τ n) (hτ n)
        aFast haFast.le (firstIntegrationFastKernel D.cutoff) hfast
    · intro n j
      letI : Fintype ((ℤ × ℤ) ⧸ T.lattice n) := T.finiteQuotient n
      change firstStepTorusWeightedNorm (T.lattice n) aExt
        (infraredTwistedPeriodization (T.lattice n) (τ n)
          (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
            (2 * D.cutoff.d.1) j)) ≤ _
      exact torusFirstStep_twistedKernel_weightedNorms (T.lattice n) (τ n) (hτ n)
        aExt haExt.le (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
          (2 * D.cutoff.d.1) j) (hext j)
    · exact firstStepTwistedImageSum_uniform_local_limit
        (firstIntegrationFastKernel D.cutoff) aFast haFast hfast T.lattice τ hτ
        T.periodsEscape
    · intro j
      exact firstStepTwistedImageSum_uniform_local_limit
        (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
          (2 * D.cutoff.d.1) j) aExt haExt (hext j) T.lattice τ hτ T.periodsEscape
  · intro T θ hθ
    refine ⟨?_, ?_⟩
    · exact firstStepTwistedKernelValue_uniform_local_limit
        (firstIntegrationFastKernel D.cutoff) aFast haFast hfast T θ hθ
    · intro j
      exact firstStepTwistedKernelValue_uniform_local_limit
        (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
          (2 * D.cutoff.d.1) j) aExt haExt (hext j) T θ hθ
  · refine ⟨?_, ?_⟩
    · intro Γ _ τ q hτ
      have hfast0 : Summable (fun x : ℤ × ℤ =>
          ‖firstIntegrationFastKernel D.cutoff x‖) := by
        apply hfast.of_nonneg_of_le (fun _ => norm_nonneg _)
        intro x
        unfold firstIntegrationSpatialWeight
        exact le_mul_of_one_le_left (norm_nonneg _)
          (Real.one_le_exp (by positivity))
      calc
        _ = infraredTorusImageCovariance Γ τ (firstIntegrationFastKernel D.cutoff)
            (infraredTorusImageEquiv Γ (q, 0)) := by
              simpa using firstStepFastGridCovariance_eq_image D.cutoff Γ τ hτ
                D.insideFourierBoundary hfast0
                (infraredTorusImageEquiv Γ (q, 0)) 0
        _ = torusFirstStepFastKernel Γ (fun γ : Γ => τ γ) D.cutoff q := by
          simpa [torusFirstStepFastKernel] using
            infraredTorusImageCovariance_lift Γ τ (firstIntegrationFastKernel D.cutoff) q
    · intro Γ _ τ j q hτ
      have hext0 : Summable (fun x : ℤ × ℤ =>
          ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
            (2 * D.cutoff.d.1) j x‖) := by
        apply (hext j).of_nonneg_of_le (fun _ => norm_nonneg _)
        intro x
        unfold firstIntegrationSpatialWeight
        exact le_mul_of_one_le_left (norm_nonneg _)
          (Real.one_le_exp (by positivity))
      calc
        _ = infraredTorusImageCovariance Γ τ
            (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
              (2 * D.cutoff.d.1) j) (infraredTorusImageEquiv Γ (q, 0)) := by
                simpa using firstStepExternalGridKernel_eq_image D Γ τ hτ j hext0
                  (infraredTorusImageEquiv Γ (q, 0))
        _ = torusFirstStepExternalKernel Γ (fun γ : Γ => τ γ) D.cutoff.weights
            D.profile.toFun D.cutoff.d.1 j q := by
          simpa [torusFirstStepExternalKernel] using
            infraredTorusImageCovariance_lift Γ τ
              (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
                (2 * D.cutoff.d.1) j) q

/-!
## Statement — `thm:torus-first-step#twisted-kernels`

Lean statement, verbatim:

    theorem torusFirstStep_twistedKernels_node (D : TorusFirstStepCutoff) :
        ∃ aFast aExt : ℝ, 0 < aFast ∧ 0 < aExt ∧
          Summable (fun x : ℤ × ℤ => firstIntegrationSpatialWeight aFast x *
            ‖firstIntegrationFastKernel D.cutoff x‖) ∧
          (∀ j : Fin 2, Summable (fun x : ℤ × ℤ => firstIntegrationSpatialWeight aExt x *
            ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
              (2 * D.cutoff.d.1) j x‖)) ∧
          (∀ (T : FirstStepTorusFamily)
            (τ : ∀ n, AddChar (T.lattice n) ℂ),
            (∀ n γ, ‖τ n γ‖ = 1) →
            (∀ n, letI := T.finiteQuotient n
              firstStepTorusWeightedNorm (T.lattice n) aFast
                (torusFirstStepFastKernel (T.lattice n) (τ n) D.cutoff) ≤
                  firstStepPlanarWeightedNorm aFast
                    (firstIntegrationFastKernel D.cutoff)) ∧
            (∀ n (j : Fin 2), letI := T.finiteQuotient n
              firstStepTorusWeightedNorm (T.lattice n) aExt
                (torusFirstStepExternalKernel (T.lattice n) (τ n) D.cutoff.weights
                  D.profile.toFun D.cutoff.d.1 j) ≤
                  firstStepPlanarWeightedNorm aExt
                    (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
                      (2 * D.cutoff.d.1) j)) ∧
            (∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε →
              ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℤ × ℤ,
                momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B →
                ‖firstStepTwistedImageSum (T.lattice n) (τ n)
                    (firstIntegrationFastKernel D.cutoff) x -
                  firstIntegrationFastKernel D.cutoff x‖ < ε) ∧
            (∀ j : Fin 2, ∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε →
              ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℤ × ℤ,
                momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B →
                ‖firstStepTwistedImageSum (T.lattice n) (τ n)
                    (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
                      (2 * D.cutoff.d.1) j) x -
                  firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
                    (2 * D.cutoff.d.1) j x‖ < ε)) ∧
          (∀ (T : FirstStepTorusFamily)
            (θ : ∀ n, AddChar (ℤ × ℤ) ℂ),
            (∀ n x, ‖θ n x‖ = 1) →
            (∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε →
              ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℤ × ℤ,
                momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B →
                ‖firstStepTwistedKernelValue (T.lattice n) (θ n)
                    (firstIntegrationFastKernel D.cutoff) x -
                  θ n x * firstIntegrationFastKernel D.cutoff x‖ < ε) ∧
            (∀ j : Fin 2, ∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε →
              ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℤ × ℤ,
                momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B →
                ‖firstStepTwistedKernelValue (T.lattice n) (θ n)
                    (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
                      (2 * D.cutoff.d.1) j) x -
                  θ n x * firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
                (2 * D.cutoff.d.1) j x‖ < ε)) ∧
      (∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (q : (ℤ × ℤ) ⧸ Γ),
        (∀ x, ‖τ x‖ = 1) →
        torusFirstStepFastGridCovariance D.cutoff Γ τ
          (infraredTorusImageEquiv Γ (q, 0)) 0 =
          torusFirstStepFastKernel Γ (fun γ : Γ => τ γ) D.cutoff q) ∧
      (∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (j : Fin 2) (q : (ℤ × ℤ) ⧸ Γ),
        (∀ x, ‖τ x‖ = 1) →
        torusFirstStepExternalGridKernel Γ τ D.cutoff.weights D.profile.toFun
          (2 * D.cutoff.d.1) j (infraredTorusImageEquiv Γ (q, 0)) =
          torusFirstStepExternalKernel Γ (fun γ : Γ => τ γ) D.cutoff.weights
            D.profile.toFun D.cutoff.d.1 j q)

* SOURCE_HYPOTHESES: none. The fixed cutoff, its profile compatibility, and small-radius selection are fields of `TorusFirstStepCutoff`.
* SOURCE_QUANTIFIER, fixed cutoff: the argument `D` is the chosen source cutoff package. Its `usesProfile` field records the actual identification of `D.cutoff.chi` with the profile-generated cutoff (Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]).
* SOURCE_QUANTIFIER, every boundary character: `τ` ranges over all additive characters on each period subgroup, and `hτ` states unit modulus.
* SOURCE_QUANTIFIER, finite torus positions: `Γ` is any finite-index period subgroup and `q` ranges over its quotient; `infraredTorusImageEquiv Γ (q, 0)` is the canonical lattice representative used for the actual grid kernel.
* SOURCE_CONCLUSION, weighted torus norms: the first two clauses under `T` and `τ` compare the periodized fast and external kernels with their planar weighted norms (the proof of Theorem 5.15 [`thm:torus-first-step`]). The external kernel uses radius `2d` through `torusFirstStepExternalKernel`.
* SOURCE_CONCLUSION, local convergence: the next two clauses under `T` and `τ` give convergence to the planar kernels uniformly on bounded sets of lattice positions (the proof of Theorem 5.15 [`thm:torus-first-step`]).
* Kernel-value clarification: the final clauses state convergence for the phase-gauged kernel values. `firstStepTwistedKernelValue_eq_phase_mul_imageSum` identifies each value with the local image sum times the unit lift character, and `firstStepTwistedKernelValue_error_norm_eq` proves that this phase leaves the error norm unchanged.
* SOURCE_CONCLUSION, actual grid identification: the final two clauses identify the shifted quotient-character grid averages of the actual fast and external symbols with their twisted periodizations at the canonical lattice representative `infraredTorusImageEquiv Γ (q, 0)`. The proof uses lattice Fourier inversion (Poisson summation) and `infraredTorusImageCovariance_lift`.
* External support condition: `TorusFirstStepCutoff.externalSupportInsideFourierBoundary` records the source-selected small radius needed to keep the external symbol at scale `2d` inside the Brillouin square; this is internal to the fixed cutoff package, not a new theorem hypothesis.

`torusFirstStep_twistedKernels_node` includes the two actual shifted-grid-to-twisted-periodization identities above. Its fixed-cutoff package also records the already-selected external support bound.

-/

end TiltedIsing.Impl.RG
