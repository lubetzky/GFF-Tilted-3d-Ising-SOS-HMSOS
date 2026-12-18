-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVPoisson
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Poisson summation for continuous Schwartz periodizations -/

public section
open MeasureTheory
open scoped SchwartzMap FourierTransform

namespace TiltedIsing.Impl.RG

/-- Shifted Poisson summation for a Schwartz function whose periodization is continuous. -/
theorem referenceLattice_shifted_poisson_of_continuous (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (hc : Continuous (referenceUV_periodized
      (fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x))))
    (a : Fin 2 → ℝ) :
    (∑' z : ℤ × ℤ, f (WithLp.toLp 2 (a + ![(z.1 : ℝ), (z.2 : ℝ)]))) =
      ∑' n : Fin 2 → ℤ,
        𝓕 f (referenceLatticePoint n) *
          UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) := by
  let g := fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x)
  have hg : Integrable g := by
    change Integrable (f ∘ (WithLp.toLp 2 : (Fin 2 → ℝ) → ReferenceSamplingPlane))
    exact (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_of_integrable f.integrable
  let F : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨referenceUV_periodized g, hc⟩
  have hcoeff (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff F n = 𝓕 f (referenceLatticePoint n) := by
    change UnitAddTorus.mFourierCoeff (referenceUV_periodized g) n = _
    rw [referenceUV_fourierCoeff_of_periodization g hg _ (fun x _ => referenceUV_periodized_coe g x),
      SchwartzMap.fourier_coe, Real.fourier_eq']
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun y : ReferenceSamplingPlane =>
        Complex.exp ((↑(-2 * Real.pi * inner ℝ y (referenceLatticePoint n)) * Complex.I)) • f y)]
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
      Pi.neg_apply, fourier_coe_apply, Int.cast_neg, div_one, PiLp.inner_apply,
      referenceLatticePoint, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_intCast]
    rw [← Complex.exp_add]
    congr 1
    simp only [Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_intCast, inv_one]
    ring
  have hs : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [funext hcoeff]
    exact referenceSchwartz_lattice_summable (𝓕 f)
  have h := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs
    (fun i => (a i : UnitAddCircle))).tsum_eq
  rw [← referenceUV_periodized_coe g a]
  change F (fun i => (a i : UnitAddCircle)) = _
  simpa only [hcoeff, smul_eq_mul] using h.symm

/-- Poisson summation from integrability, periodization continuity, and summability of Fourier samples. -/
theorem referenceLattice_shifted_poisson_of_integrable (f : ReferenceSamplingPlane → ℂ)
    (hfi : Integrable f)
    (hs : Summable (fun n : Fin 2 → ℤ => 𝓕 f (referenceLatticePoint n)))
    (hc : Continuous (referenceUV_periodized
      (fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x))))
    (a : Fin 2 → ℝ) :
    (∑' z : ℤ × ℤ, f (WithLp.toLp 2 (a + ![(z.1 : ℝ), (z.2 : ℝ)]))) =
      ∑' n : Fin 2 → ℤ,
        𝓕 f (referenceLatticePoint n) *
          UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) := by
  let g := fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x)
  have hg : Integrable g := by
    change Integrable (f ∘ (WithLp.toLp 2 : (Fin 2 → ℝ) → ReferenceSamplingPlane))
    exact (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_of_integrable hfi
  let F : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨referenceUV_periodized g, hc⟩
  have hcoeff (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff F n = 𝓕 f (referenceLatticePoint n) := by
    change UnitAddTorus.mFourierCoeff (referenceUV_periodized g) n = _
    rw [referenceUV_fourierCoeff_of_periodization g hg _ (fun x _ => referenceUV_periodized_coe g x),
      Real.fourier_eq']
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun y : ReferenceSamplingPlane =>
        Complex.exp ((↑(-2 * Real.pi * inner ℝ y (referenceLatticePoint n)) * Complex.I)) • f y)]
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
      Pi.neg_apply, fourier_coe_apply, Int.cast_neg, div_one, PiLp.inner_apply,
      referenceLatticePoint, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_intCast]
    rw [← Complex.exp_add]
    congr 1
    simp only [Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_intCast, inv_one]
    ring
  have hs : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [funext hcoeff]
    exact hs
  have h := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs
    (fun i => (a i : UnitAddCircle))).tsum_eq
  rw [← referenceUV_periodized_coe g a]
  change F (fun i => (a i : UnitAddCircle)) = _
  simpa only [hcoeff, smul_eq_mul] using h.symm

/-- A continuous function with a summable fundamental-square majorant has continuous periodization. -/
theorem referenceLattice_periodized_continuous_of_continuous_majorant
    (f : ReferenceSamplingPlane → ℂ) (hf : Continuous f) (u : ℤ × ℤ → ℝ)
    (hu : Summable u)
    (hbound : ∀ (z : ℤ × ℤ) (x : Fin 2 → Set.Icc (-(1/2 : ℝ)) (1/2)),
      ‖f (WithLp.toLp 2 ((fun i => (x i).val) +
        ![(z.1 : ℝ), (z.2 : ℝ)]))‖ ≤ u z) :
    Continuous (referenceUV_periodized
      (fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x))) := by
  let Q : (Fin 2 → Set.Icc (-(1/2 : ℝ)) (1/2)) → UnitAddTorus (Fin 2) :=
    fun x i => ((x i).1 : UnitAddCircle)
  have hQc : Continuous Q := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp (continuous_apply i))
  have hQs : Function.Surjective Q := by
    intro x
    let y := fun i => AddCircle.equivIoc 1 (-(1/2 : ℝ)) (x i)
    refine ⟨fun i => ⟨(y i).1, (y i).2.1.le, by have := (y i).2.2; linarith⟩, ?_⟩
    funext i
    exact (AddCircle.equivIoc 1 (-(1/2 : ℝ))).symm_apply_apply (x i)
  rw [(Topology.IsQuotientMap.of_surjective_continuous hQs hQc).continuous_iff]
  have heq : referenceUV_periodized (fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x)) ∘ Q =
      fun x => ∑' z : ℤ × ℤ, f (WithLp.toLp 2 ((fun i => (x i).val) +
        ![(z.1 : ℝ), (z.2 : ℝ)])) := by
    funext x
    exact referenceUV_periodized_coe _ _
  rw [heq]
  apply continuous_tsum (u := u) _ hu hbound
  intro z
  fun_prop

/-- A summable majorant makes a Schwartz periodization continuous. -/
theorem referenceLattice_periodized_continuous_of_majorant
    (f : 𝓢(ReferenceSamplingPlane, ℂ)) (u : ℤ × ℤ → ℝ)
    (hu : Summable u)
    (hbound : ∀ (z : ℤ × ℤ) (x : Fin 2 → Set.Icc (-(1/2 : ℝ)) (1/2)),
      ‖f (WithLp.toLp 2 ((fun i => (x i).val) +
        ![(z.1 : ℝ), (z.2 : ℝ)]))‖ ≤ u z) :
    Continuous (referenceUV_periodized
      (fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x))) := by
  let Q : (Fin 2 → Set.Icc (-(1/2 : ℝ)) (1/2)) → UnitAddTorus (Fin 2) :=
    fun x i => ((x i).1 : UnitAddCircle)
  have hQc : Continuous Q := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp (continuous_apply i))
  have hQs : Function.Surjective Q := by
    intro x
    let y := fun i => AddCircle.equivIoc 1 (-(1/2 : ℝ)) (x i)
    refine ⟨fun i => ⟨(y i).1, (y i).2.1.le, by have := (y i).2.2; linarith⟩, ?_⟩
    funext i
    exact (AddCircle.equivIoc 1 (-(1/2 : ℝ))).symm_apply_apply (x i)
  rw [(Topology.IsQuotientMap.of_surjective_continuous hQs hQc).continuous_iff]
  have heq : referenceUV_periodized (fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x)) ∘ Q =
      fun x => ∑' z : ℤ × ℤ, f (WithLp.toLp 2 ((fun i => (x i).val) +
        ![(z.1 : ℝ), (z.2 : ℝ)])) := by
    funext x
    exact referenceUV_periodized_coe _ _
  rw [heq]
  apply continuous_tsum (u := u) _ hu hbound
  intro z
  fun_prop

/-- Every Schwartz periodization is continuous. -/
theorem referenceLattice_periodized_continuous_schwartz
    (f : 𝓢(ReferenceSamplingPlane, ℂ)) :
    Continuous (referenceUV_periodized
      (fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x))) := by
  let C : ℝ := 2 ^ 4 * (Finset.Iic (4,0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  let g : ℤ → ℝ := fun z => 1 / (1 + |(z : ℝ)|) ^ 2
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hn : Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2) := by
    simpa [add_comm] using (summable_nat_add_iff 1).mpr hs
  have hg : Summable g := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [g] using hn
  have hp : Summable (fun z : ℤ × ℤ => g z.1 * g z.2) :=
    hg.mul_of_nonneg hg (fun _ => by dsimp [g]; positivity) (fun _ => by dsimp [g]; positivity)
  apply referenceLattice_periodized_continuous_of_majorant f
    (fun z => (16 * C) * (g z.1 * g z.2)) (hp.mul_left _)
  intro z x
  let y : ReferenceSamplingPlane := WithLp.toLp 2 ((fun i => (x i).val) +
    ![(z.1 : ℝ), (z.2 : ℝ)])
  have hb : (1 + ‖y‖) ^ 4 * ‖f y‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (4,0)) (k := 4) (n := 0) le_rfl le_rfl f y)
  have hcoord (i : Fin 2) : |y.ofLp i| ≤ ‖y‖ := by
    simpa using PiLp.norm_apply_le y i
  have h0 : 1 + |(z.1 : ℝ)| ≤ 2 * (1 + ‖y‖) := by
    have hx := (x 0).property
    have ht := abs_add_le (y.ofLp 0) (-(x 0).val)
    have he : y.ofLp 0 - (x 0).val = (z.1 : ℝ) := by simp [y]
    rw [← sub_eq_add_neg, he, abs_neg] at ht
    have ha : |(x 0).val| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    linarith [hcoord 0, norm_nonneg y]
  have h1 : 1 + |(z.2 : ℝ)| ≤ 2 * (1 + ‖y‖) := by
    have hx := (x 1).property
    have ht := abs_add_le (y.ofLp 1) (-(x 1).val)
    have he : y.ofLp 1 - (x 1).val = (z.2 : ℝ) := by simp [y]
    rw [← sub_eq_add_neg, he, abs_neg] at ht
    have ha : |(x 1).val| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    linarith [hcoord 1, norm_nonneg y]
  have hprod : (1 + |(z.1 : ℝ)|)^2 * (1 + |(z.2 : ℝ)|)^2 ≤
      16 * (1 + ‖y‖)^4 := by
    calc
      _ ≤ (2 * (1 + ‖y‖))^2 * (2 * (1 + ‖y‖))^2 := by gcongr
      _ = _ := by ring
  have hb' : ((1 + |(z.1 : ℝ)|)^2 * (1 + |(z.2 : ℝ)|)^2) * ‖f y‖ ≤ 16 * C := by
    calc
      _ ≤ (16 * (1 + ‖y‖)^4) * ‖f y‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = 16 * ((1 + ‖y‖)^4 * ‖f y‖) := by ring
      _ ≤ 16 * C := mul_le_mul_of_nonneg_left hb (by norm_num)
  change ‖f y‖ ≤ _
  dsimp only [g]
  rw [one_div_mul_one_div, ← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [hb']

/-- Shifted Poisson summation for every Schwartz function on the sampling plane. -/
theorem referenceLattice_shifted_poisson_schwartz
    (f : 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin 2 → ℝ) :
    (∑' z : ℤ × ℤ, f (WithLp.toLp 2 (a + ![(z.1 : ℝ), (z.2 : ℝ)]))) =
      ∑' n : Fin 2 → ℤ,
        𝓕 f (referenceLatticePoint n) *
          UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) :=
  referenceLattice_shifted_poisson_of_continuous f
    (referenceLattice_periodized_continuous_schwartz f) a

end TiltedIsing.Impl.RG
