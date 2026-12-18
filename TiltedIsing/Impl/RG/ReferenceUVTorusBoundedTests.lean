-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusFourierTestMap
public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockAlgebra
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedLog
import Mathlib.Tactic

/-! # Bounded exterior tests on the common torus carrier -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- Each Fourier field is uniformly bounded on the lifted positions
when its finite Fourier carrier is fixed. -/
theorem referenceUV_positionFieldVector_norm_le
    (L : ℝ) (hL : 0 < L) (M : ℕ) (ω black : Bool) :
    ∃ K : ℝ, ∀ x, ‖referenceUV_positionFieldVector L hL M ω black x‖ ≤ K := by
  let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let v (j : Fin m) := if black then blackVector j else whiteVector j
  refine ⟨∑ j : Fin m, ‖((L : ℂ)^2)⁻¹‖ * ‖v j‖, fun x => ?_⟩
  unfold referenceUV_positionFieldVector
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg (v j))
  unfold referenceUV_positionProbe
  dsimp only
  by_cases hj : (referenceDensityTorusDecode L hL M j).1 = ω
  · rw [ite_eq_left hj, norm_mul, Complex.norm_exp]
    have hphase (k : ℤ × ℤ) (y : ℝ × ℝ) :
        (referenceDensityTorusRawFourierPhase L k y).re = 0 := by
      simp [referenceDensityTorusRawFourierPhase, Complex.mul_re]
    rw [hphase, Real.exp_zero, mul_one]
  · rw [ite_eq_right hj, norm_zero]
    exact norm_nonneg _

/-- Input coordinates of an exterior test consist of a uniformly
bounded finite wedge and a bounded product of source tests. -/
theorem referenceUV_exteriorCoefficientTest_measurable_bounded
    {f q d : ℕ} (u : Finset (Fin (2*d))) (α : Fin f → Bool × Bool)
    (Q : (Bool × Bool) → (ℝ × ℝ) → GeneratorSpace d)
    (hQ : ∀ a, Continuous (Q a)) (hBound : ∀ a, ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K)
    (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Measurable (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1) :
    Measurable (referenceUV_exteriorCoefficientTest u α Q φ) ∧
      ∃ K : ℝ, ∀ y, ‖referenceUV_exteriorCoefficientTest u α Q φ y‖ ≤ K := by
  classical
  let b := Pi.basisFun ℂ (Fin (2*d))
  let A := ((monomialBasis d).coord u).compMultilinearMap
    (ExteriorAlgebra.ιMulti ℂ f).toMultilinearMap
  have hA (z : Fin f → GeneratorSpace d) : A z =
      ∑ a : Fin f → Fin (2*d), (∏ i, b.coord (a i) (z i)) * A (fun i => b (a i)) := by
    conv_lhs => rw [← funext (fun i => b.sum_repr (z i))]
    simp only [A.map_sum, A.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
  have hAc : Continuous A := by
    have hfun := funext hA
    change Continuous (fun z => A z)
    rw [hfun]
    exact continuous_finsetSum _ fun a _ => (continuous_finsetProd _ fun i _ =>
      (b.coord (a i)).continuous_of_finiteDimensional.comp (continuous_apply i)).mul continuous_const
  let z (y : (Fin f ⊕ Fin q) → ℝ × ℝ) := fun i => Q (α i) (y (.inl i))
  have hz : Continuous z := continuous_pi fun i => (hQ (α i)).comp (continuous_apply _)
  refine ⟨(Finset.measurable_prod _ fun i _ => (hφ i).comp
    (measurable_pi_apply (Sum.inr i : Fin f ⊕ Fin q))).mul (hAc.comp hz).measurable, ?_⟩
  choose K hK using hBound
  let D : Set (Fin f → GeneratorSpace d) := Set.pi Set.univ fun i => Metric.closedBall 0 (K (α i))
  have hD : IsCompact D := isCompact_univ_pi fun i => isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn hAc.continuousOn
  refine ⟨C, fun y => ?_⟩
  change ‖(∏ i, φ i (y (.inr i))) * A (z y)‖ ≤ C
  rw [norm_mul, norm_prod]
  apply (mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun i _ => hb i _))).trans
  apply hC (z y)
  intro i _
  exact mem_closedBall_zero_iff.mpr (hK (α i) _)

set_option backward.isDefEq.respectTransparency false in
/-- At joint bare order `(r,q)`, all occupied incoming coefficients
have exterior degree at most `4 * (r+q)` on every Fourier carrier. -/
theorem referenceUV_torusFormalLog_incomingDegree_le_bareOrder
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (hφ : ∀ i, Continuous (φ i)) (hb : ∀ i x, ‖φ i x‖ ≤ 1) :
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL h (h+(n : ℤ)) M LinearMap.id X (fun i => (HX i).2))
    ∀ S : Finset (Fin (r+q)), S.Nonempty → ∀ f, 4 * (r+q) < f →
      referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f = 0 := by
  intro cell μ X HX W S hS f hf
  obtain ⟨r', q', e, t, hE, hcard⟩ := referenceUV_bareBlockEmbedding_exists S
  have hs : 0 < r'+q' := by rw [hcard]; exact hS.card_pos
  have : Nonempty (Fin (r'+q')) := ⟨⟨0, hs⟩⟩
  have hc : S.card ≤ r+q := by simpa using Finset.card_le_univ S
  let Q (a : Bool × Bool) := referenceUV_positionFieldVector L hL M a.1 a.2
  let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  have htests (u : Finset (Fin (2*m))) (β : Fin f → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q
      (fun a => referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
      (fun a => referenceUV_positionFieldVector_norm_le L hL M a.1 a.2)
      (φ ∘ t) (fun i => (hφ (t i)).measurable) (fun i => hb (t i))
  have hp := referenceUV_torusFormalLog_bareBlock_degree_eq_zero_of_degree_gt_of_boundedTests
    (f := f) (show 4 * (r'+q') < f by omega) e t L hL M h n v hv χ φ hφ
    (fun u β => (htests u β).1) (fun u β => (htests u β).2)
  dsimp only at hp
  simpa only [hE] using hp

end TiltedIsing.Impl.RG
