-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows
import all TiltedIsing.Impl.RG.WardTerminalProfilePoisson
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusLimit
import all TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestBounds
import TiltedIsing.Impl.RG.FiniteWindowStagedProfileImageBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftQuotient
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! # The plane limit of the restored marked test -/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open Packet7R1 GMT20Parameters WardMerger

private theorem integral_square_images (T : ℝ) (hT : 0 < T)
    (F : ℝ × ℝ → ℂ) (hF : Measurable F) (hInt : Integrable F) :
    (∫ y in closedBall (0 : ℝ × ℝ) (T / 2), ∑' n : ℤ × ℤ,
      F (y + referenceUV_imageDisplacement T n)) = ∫ y, F y := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict (closedBall 0 (T / 2))
  let shift (n : ℤ × ℤ) (y : ℝ × ℝ) := y + referenceUV_imageDisplacement T n
  have hShift (n : ℤ × ℤ) : Measurable (shift n) := measurable_id.add measurable_const
  let ν (n : ℤ × ℤ) := μ.map (shift n)
  have hν : Measure.sum ν = volume := by
    ext U hU
    let f : ℝ × ℝ → ℝ≥0∞ := U.indicator 1
    have hf : Measurable f := measurable_const.indicator hU
    rw [Measure.sum_apply _ hU, ← lintegral_indicator_one hU]
    calc
      _ = ∑' n, ∫⁻ y, f (shift n y) ∂μ := by
        apply tsum_congr
        intro n
        rw [← lintegral_map hf (hShift n)]
        exact (lintegral_indicator_one hU).symm
      _ = ∫⁻ y, ∑' n, f (shift n y) ∂μ :=
        (lintegral_tsum fun n => (hf.comp (hShift n)).aemeasurable).symm
      _ = _ := lintegral_square_images_eq T hT f hf
  have hNorm : (∑' n, ∫⁻ y, ‖F (shift n y)‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum (μ := μ) (f := fun n y => ‖F (shift n y)‖ₑ)
      (fun n => (hF.enorm.comp (hShift n)).aemeasurable)]
    rw [show (∫⁻ y, ∑' n : ℤ × ℤ, ‖F (shift n y)‖ₑ ∂μ) = ∫⁻ y, ‖F y‖ₑ
      from lintegral_square_images_eq T hT _ hF.enorm]
    exact (hasFiniteIntegral_iff_enorm.mp hInt.2).ne
  calc
    _ = ∑' n, ∫ y, F (shift n y) ∂μ :=
      integral_tsum (f := fun n y => F (shift n y))
        (fun n => (hF.comp (hShift n)).aestronglyMeasurable) hNorm
    _ = ∑' n, ∫ y, F y ∂ν n :=
      tsum_congr fun n => (integral_map (hShift n).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂Measure.sum ν := (integral_sum_measure (hν.symm ▸ hInt)).symm
    _ = _ := by rw [hν]

private theorem toSquareTorus_add (T : ℝ) (x y : ℝ × ℝ) :
    referenceUV_toSquareTorus T (x + y) =
      referenceUV_toSquareTorus T x + referenceUV_toSquareTorus T y :=
  Prod.ext (AddCircle.coe_add T x.1 y.1) (AddCircle.coe_add T x.2 y.2)

/-- The translated Schwartz product on the plane in square coordinates. The normalization
of each plane profile comes from the same Poisson identity as the finite-torus test. -/
noncomputable def packet9MarkedPlaneTest (D : AdaptedInfraredCutoffData) {m : ℕ}
    (anchor : Fin m) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (χ : Fin m → Bool) (x : Pos 0 m) : ℂ :=
  let s := packet7InitialRadius D / 2
  ∫ y : ℝ × ℝ, ∏ i, (s : ℂ)^2 *
    planeProfile D (J i (χ i)) (referencePairCoordinates.symm (y + (x (.inr i) - x (.inr anchor))))

/-- The ordered moving product test converges at each retained position. Unfold the images
of the anchor across the central square, then dominate the other factors by the uniform
sup bounds for the periodic profiles. -/
theorem packet9MarkedPeriodTest_tendsto
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (χ : Fin m → Bool) (hc : ∀ i, HasCompactSupport (packet8ProfileFourier (J i (χ i))))
    (x : Pos 0 m) :
    Tendsto (fun L => packet9MarkedPeriodTest D anchor J χ L x) atTop
      (𝓝 (packet9MarkedPlaneTest D anchor J χ x)) := by
  classical
  let s := packet7InitialRadius D / 2
  have hs : 0 < s := packet7InitialRadius_half_pos D
  let T (L : ℝ) := s * L
  have hTop : Tendsto T atTop atTop := (tendsto_const_mul_atTop_of_pos hs).mpr tendsto_id
  let S (L : ℝ) (i : Fin m) := if h : 0 < L then Classical.choose
    (packet7C3WardPeriodizedFourier_finite_of_hasCompactSupport D L h _ (hc i)) else ∅
  let coeff (L : ℝ) (i : Fin m) := packet7C3WardPeriodizedFourier D L
    (packet8ProfileFourier (J i (χ i)))
  have hS (L : ℝ) (hL : 0 < L) (i : Fin m) : ∀ q ∉ S L i, coeff L i q = 0 := by
    simpa only [S, dif_pos hL] using Classical.choose_spec
      (packet7C3WardPeriodizedFourier_finite_of_hasCompactSupport D L hL _ (hc i))
  let K L i := packet7C3WardSpatialProfile (T L) (S L i) (coeff L i)
  let F (i : Fin m) : 𝓢(ReferenceSamplingPlane, ℂ) := (s : ℂ)^2 • planeProfile D (J i (χ i))
  let G (i : Fin m) (y : ℝ × ℝ) := F i (referencePairCoordinates.symm y)
  have hG (i : Fin m) : Continuous (G i) := (F i).continuous.comp referencePairCoordinates.symm.continuous
  have hGInt (i : Fin m) : Integrable (G i) :=
    (measurePreserving_referencePairCoordinates.symm
      referencePairCoordinates.toHomeomorph.toMeasurableEquiv).integrable_comp_of_integrable
        (F i).integrable
  have hImages (L : ℝ) (hL : 0 < L) (i : Fin m) (y : ℝ × ℝ) :
      K L i (referenceUV_toSquareTorus (T L) y) =
        ∑' n : ℤ × ℤ, G i (y + referenceUV_imageDisplacement (T L) n) := by
    exact spatialProfile_images D (J i (χ i)) hL (S L i) (hS L hL i) y
  have hKcont (L : ℝ) (i : Fin m) : Continuous (K L i) :=
    packet7C3WardSpatialProfile_continuous _ _ _
  choose B C hBC using fun i => supportedProfileNorms D (J i (χ i)) (hc i)
  have hSup (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ T L) (i : Fin m) (p : ReferenceUVSquareTorus (T L)) :
      ‖K L i p‖ ≤ max (C i) 0 := by
    letI : Fact (0 < T L) := ⟨mul_pos hs hL⟩
    obtain ⟨E, hE, _, hBound⟩ := hBC i L hL hSide
    have hEq : K L i p = packet7C3WardSpatialProfile (T L) E (coeff L i) p := by
      unfold K packet7C3WardSpatialProfile
      calc
        _ = ∑' q : ℤ × ℤ, coeff L i q * referenceUV_densityPhase (T L) (-q) p :=
          (tsum_eq_sum (fun q hq => by rw [hS L hL i q hq, zero_mul])).symm
        _ = _ := tsum_eq_sum (fun q hq => by
          have he : coeff L i q = 0 := hE q hq
          rw [he, zero_mul])
    rw [hEq]
    apply (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).mp
    rw [ofReal_norm]
    exact (hBound p).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hPoint (i : Fin m) (y : ℝ × ℝ) :
      Tendsto (fun L => K L i (referenceUV_toSquareTorus (T L) y)) atTop (𝓝 (G i y)) := by
    refine ((packet9SquareSchwartzImageSum_tendsto (F i) y).comp hTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact (hImages L hL i y).symm
  let I := Finset.univ.erase anchor
  let offset (i : Fin m) := x (.inr i) - x (.inr anchor)
  have hOffset : offset anchor = 0 := sub_self _
  let Q (L : ℝ) (y : ℝ × ℝ) :=
    ∏ i ∈ I, K L i (referenceUV_toSquareTorus (T L) (y + offset i))
  let H (L : ℝ) (y : ℝ × ℝ) := G anchor y * Q L y
  let H₀ (y : ℝ × ℝ) := G anchor y * ∏ i ∈ I, G i (y + offset i)
  let U := ∏ i ∈ I, max (C i) 0
  let bound (y : ℝ × ℝ) := ‖G anchor y‖ * U
  have hBound : Integrable bound := (hGInt anchor).norm.mul_const U
  have hMeas (L : ℝ) : Measurable (H L) :=
    (hG anchor).measurable.mul (Finset.measurable_prod _ fun i _ =>
      (hKcont L i).measurable.comp ((referenceUV_toSquareTorus_measurable _).comp
        (measurable_id.add measurable_const)))
  have hDom (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ T L) (y : ℝ × ℝ) : ‖H L y‖ ≤ bound y := by
    rw [show ‖H L y‖ = ‖G anchor y‖ *
      ∏ i ∈ I, ‖K L i (referenceUV_toSquareTorus (T L) (y + offset i))‖ by
        simp only [H, Q, norm_mul, norm_prod]]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hSup L hL hSide i _))
      (norm_nonneg _)
  have hConv : Tendsto (fun L => ∫ y, H L y) atTop (𝓝 (∫ y, H₀ y)) := by
    apply tendsto_integral_filter_of_dominated_convergence bound
    · exact .of_forall fun L => (hMeas L).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hTop.eventually_ge_atTop 1] with L hL hSide
      exact .of_forall (hDom L hL hSide)
    · exact hBound
    · exact .of_forall fun y => tendsto_const_nhds.mul
        (tendsto_finsetProd I (fun i _ => hPoint i (y + offset i)))
  have h₀ : (∫ y, H₀ y) = packet9MarkedPlaneTest D anchor J χ x := by
    apply integral_congr_ae
    filter_upwards with y
    change H₀ y = ∏ i, G i (y + offset i)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ anchor), hOffset, add_zero]
  rw [← h₀]
  refine hConv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hTop.eventually_ge_atTop 1] with L hL hSide
  letI : Fact (0 < T L) := ⟨mul_pos hs hL⟩
  have hInt : Integrable (H L) :=
    hBound.mono' (hMeas L).aestronglyMeasurable (.of_forall (hDom L hL hSide))
  rw [← integral_square_images (T L) Fact.out (H L) (hMeas L) hInt, packet9MarkedPeriodTest, dif_pos hL]
  change _ = ∫ p : ReferenceUVSquareTorus (T L), _
  have hMe : Measurable (fun y : ℝ × ℝ => ∑' n : ℤ × ℤ,
      H L (y + referenceUV_imageDisplacement (T L) n)) :=
    Measurable.tsum fun n => (hMeas L).comp (measurable_id.add measurable_const)
  rw [← (referenceUV_squareCellLift_preserving (T L)).map_eq,
    integral_map (referenceUV_squareCellLift_measurable (T L)).aemeasurable hMe.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with p
  let y := referenceUV_squareCellLift (T L) p
  have hq : referenceUV_toSquareTorus (T L) y = p := referenceUV_squareCellLift_quotient _ _
  have hInv (n : ℤ × ℤ) : Q L (y + referenceUV_imageDisplacement (T L) n) = Q L y := by
    apply Finset.prod_congr rfl
    intro i _
    rw [add_right_comm, referenceUV_toSquareTorus_add_image]
  change (∑' n, H L (y + referenceUV_imageDisplacement (T L) n)) = _
  simp only [H, hInv, tsum_mul_right, ← hImages L hL anchor y, hq]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ anchor)]
  congr 1
  · have hz : referenceUV_toSquareTorus (T L) (offset anchor) = 0 := by
      simp [hOffset, referenceUV_toSquareTorus]
    rw [show x (.inr anchor) - x (.inr anchor) = offset anchor from rfl, hz, add_zero]
    unfold K packet7C3WardSpatialProfile
    exact (tsum_eq_sum (fun q hq => by rw [hS L hL anchor q hq, zero_mul])).symm
  · apply Finset.prod_congr rfl
    intro i _
    rw [toSquareTorus_add, hq]
    unfold K packet7C3WardSpatialProfile
    exact (tsum_eq_sum (fun q hq => by rw [hS L hL i q hq, zero_mul])).symm

/-- The occurrence rows and the uniform ratio ball supply the plane-shell limit for each
band-limited ordered list of positive arity. -/
theorem packet9PlaneShellLimits_of_occurrenceRowsM
    (D : AdaptedInfraredCutoffData) (g : ℝ) (Z : ℕ → ℝ → ℂ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {r : ℝ}
    (hJ : Packet9FourierSupportedIn r J)
    (hZ : ∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k)))
    (hBall : ∀ j, ∃ δ C : ℝ, Packet9SignedShellUniformRatioBall D g J j δ C)
    (hRows : P267OccurrenceRowsM D g Z) : Packet9PlaneShellLimits D g J := by
  let anchor : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  obtain ⟨C, hC, hBound⟩ := packet9MarkedPeriodTest_eventually_bounded_measurable D anchor J hJ
  exact packet9PlaneShellLimits_of_occurrenceRowsM_and_testLimits D g Z hm J hJ hZ hBall hRows
    (packet9MarkedPlaneTest D anchor J) C hC hBound (fun χ =>
      packet9MarkedPeriodTest_tendsto D anchor J χ (fun i => markedProfileFourier_compact hJ i (χ i)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
