-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBaseChart
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.RG.ReferenceUVTorusPositionDensity
import TiltedIsing.Impl.RG.ReferenceUVTorusLog
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! # Haar integration of the finite-carrier bare interaction

The spatial potential is a continuous function on
the whole torus. For a fixed finite field carrier the density words
select finitely many of its Fourier coefficients, by Haar integration.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- A periodic density phase on the quotient torus, with the sign of
the Fourier density expansion. -/
@[expose] noncomputable def referenceUV_densityPhase (L : ℝ) (p : ℤ × ℤ)
    (z : ReferenceUVSquareTorus L) : ℂ :=
  fourier (-p.1) z.1 * fourier (-p.2) z.2

/-- The density phase on a real lift is the Fourier phase used by the finite model. -/
theorem referenceUV_densityPhase_toSquareTorus (L : ℝ) (p : ℤ × ℤ) (x : ℝ × ℝ) :
    referenceUV_densityPhase L p (referenceUV_toSquareTorus L x) =
      referenceDensityTorusDifferencePhase L x p := by
  change fourier (-p.1) (x.1 : AddCircle L) * fourier (-p.2) (x.2 : AddCircle L) = _
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add,
    referenceDensityTorusDifferencePhase]
  congr 1
  push_cast
  ring

private theorem densityPhase_add (L : ℝ) (p : ℤ × ℤ) (x y : ReferenceUVSquareTorus L) :
    referenceUV_densityPhase L p (x+y) =
      referenceUV_densityPhase L p x * referenceUV_densityPhase L p y := by
  simp only [referenceUV_densityPhase, Prod.fst_add, Prod.snd_add, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul]
  ring

private theorem densityPhase_indexAdd (L : ℝ) (p q : ℤ × ℤ) (x : ReferenceUVSquareTorus L) :
    referenceUV_densityPhase L p x * referenceUV_densityPhase L q x =
      referenceUV_densityPhase L (p+q) x := by
  simp only [referenceUV_densityPhase, Prod.fst_add, Prod.snd_add, neg_add, fourier_add]
  ring

private theorem continuous_densityPhase (L : ℝ) (p : ℤ × ℤ) :
    Continuous (referenceUV_densityPhase L p) :=
  ((fourier (-p.1)).continuous.comp continuous_fst).mul
    ((fourier (-p.2)).continuous.comp continuous_snd)

private theorem integral_fourier_volume (L : ℝ) [Fact (0 < L)] (k : ℤ) :
    (∫ z : AddCircle L, fourier k z) = if k = 0 then (L : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, measureReal_def, (Fact.out : 0 < L).le]
  · rw [ite_eq_right hk]
    exact integral_eq_zero_of_add_right_eq_neg
      (fourier_add_half_inv_index hk (Fact.out : 0 < L))

/-- Orthogonality of the torus characters with Haar mass L². -/
theorem referenceUV_densityPhase_integral (L : ℝ) [Fact (0 < L)] (p : ℤ × ℤ) :
    (∫ z : ReferenceUVSquareTorus L, referenceUV_densityPhase L p z) =
      if p = 0 then (L : ℂ)^2 else 0 := by
  change (∫ z : AddCircle L × AddCircle L, fourier (-p.1) z.1 * fourier (-p.2) z.2
    ∂(volume : Measure (AddCircle L)).prod volume) = _
  rw [integral_prod_mul, integral_fourier_volume, integral_fourier_volume]
  rcases p with ⟨p, q⟩
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [hp, hq, pow_two]

/-- The Fourier coefficient of the spatial potential in the normalization of
the density interaction. The potential itself can have infinitely many modes. -/
@[expose] noncomputable def referenceUV_potentialFourier (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (p : ℤ × ℤ) : ℂ :=
  ∫ z, v z * referenceUV_densityPhase L p z

/-- Haar integration of a potential between two density modes pairs
opposite momenta and returns the actual potential coefficient. -/
theorem referenceUV_potential_pair_densityPhases (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (p q : ℤ × ℤ) :
    (∫ z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L,
      v (z.1-z.2) * (referenceUV_densityPhase L p z.1 * referenceUV_densityPhase L q z.2)) =
      if q = -p then (L : ℂ)^2 * referenceUV_potentialFourier L v p else 0 := by
  let G := ReferenceUVSquareTorus L
  let F := fun z : G × G =>
    v (z.1-z.2) * (referenceUV_densityPhase L p z.1 * referenceUV_densityPhase L q z.2)
  have hF : Continuous F :=
    (hv.comp (continuous_fst.sub continuous_snd)).mul
      (((continuous_densityPhase L p).comp continuous_fst).mul
        ((continuous_densityPhase L q).comp continuous_snd))
  change (∫ z, F z ∂(volume : Measure G).prod volume) = _
  have hFi : Integrable F ((volume : Measure G).prod volume) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod_symm F hFi]
  have hy (y : G) : (∫ x, F (x,y)) =
      referenceUV_potentialFourier L v p * referenceUV_densityPhase L (p+q) y := by
    have : (volume : Measure G).IsAddRightInvariant := by
      change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
      infer_instance
    calc
      _ = ∫ x, F (x+y,y) := (integral_add_right_eq_self (fun x => F (x,y)) y).symm
      _ = ∫ x, (v x * referenceUV_densityPhase L p x) *
          referenceUV_densityPhase L (p+q) y := by
        apply integral_congr_ae
        filter_upwards [] with x
        change v (x+y-y) * (referenceUV_densityPhase L p (x+y) *
          referenceUV_densityPhase L q y) = _
        rw [add_sub_cancel_right, densityPhase_add, ← densityPhase_indexAdd]
        ring
      _ = _ := by rw [integral_mul_const]; rfl
  rw [show (fun y => ∫ x, F (x,y)) = _ from funext hy, integral_const_mul,
    referenceUV_densityPhase_integral]
  by_cases h : q = -p
  · simp [h, mul_comm]
  · have h' : p+q ≠ 0 := fun hzero => h (eq_neg_of_add_eq_zero_right hzero)
    simp [h, h']

/-- The spatial trigonometric density is periodic because every pair
uses the difference of two antiperiodic momenta. -/
@[expose] noncomputable def referenceUV_densityOnTorus (L : ℝ) (hL : 0 < L) (M : ℕ) (ω : Bool)
    (z : ReferenceUVSquareTorus L) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
  ∑ p ∈ referenceDensityTorusDifferenceSet L hL M,
    referenceUV_densityPhase L p z • referenceDensityTorusDensityFourier L hL M ω p

/-- Reading the density on a real lift gives the product of the two
oppositely phased field probes at that point. -/
theorem referenceUV_densityOnTorus_lift_eq_positionProbes
    (L : ℝ) (hL : 0 < L) (M : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceUV_densityOnTorus L hL M ω (referenceUV_toSquareTorus L x) =
      (∑ i, referenceUV_positionProbe L hL M ω x i • psiB i) *
        (∑ j, referenceUV_positionProbe L hL M ω (-x) j • psiW j) := by
  rw [referenceUV_positionProbe_density]
  simp only [referenceUV_densityOnTorus, referenceUV_densityPhase_toSquareTorus,
    referenceDensityTorusDensity, referenceDensityTorusDifferenceSet]

/-- The coordinate-space bare interaction equals the existing Fourier interaction
on the common carrier, with no finite-support assumption on the potential. -/
theorem referenceUV_bareInteraction_integral_eq_fourier
    (L : ℝ) [hL : Fact (0 < L)] (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    (∫ z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L,
      v (z.1-z.2) • (referenceUV_densityOnTorus L hL.out M true z.1 *
        referenceUV_densityOnTorus L hL.out M false z.2)) =
      referenceDensityTorusInteraction L hL.out M 1 (referenceUV_potentialFourier L v) := by
  classical
  let S := referenceDensityTorusDifferenceSet L hL.out M
  let G := ReferenceUVSquareTorus L
  let X := referenceDensityTorusDensityFourier L hL.out M true
  let Y := referenceDensityTorusDensityFourier L hL.out M false
  let a (p q : ℤ × ℤ) (z : G × G) :=
    v (z.1-z.2) * (referenceUV_densityPhase L p z.1 * referenceUV_densityPhase L q z.2)
  have hA (p q : ℤ × ℤ) : Continuous (a p q) :=
    (hv.comp (continuous_fst.sub continuous_snd)).mul
      (((continuous_densityPhase L p).comp continuous_fst).mul
        ((continuous_densityPhase L q).comp continuous_snd))
  have hi (p q) : Integrable (fun z => a p q z • (X p * Y q)) :=
    ((hA p q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_const _
  have he (z : G × G) :
      v (z.1-z.2) • (referenceUV_densityOnTorus L hL.out M true z.1 *
        referenceUV_densityOnTorus L hL.out M false z.2) =
      ∑ p ∈ S, ∑ q ∈ S, a p q z • (X p * Y q) := by
    change v (z.1-z.2) • ((∑ p ∈ S, referenceUV_densityPhase L p z.1 • X p) *
      (∑ q ∈ S, referenceUV_densityPhase L q z.2 • Y q)) = _
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    simp only [a, mul_assoc]
  change (∫ z : G × G, _) = _
  simp_rw [he]
  calc
    _ = ∑ p ∈ S, ∫ z : G × G, ∑ q ∈ S, a p q z • (X p * Y q) :=
      integral_finsetSum S (fun p _ => integrable_finsetSum S (fun q _ => hi p q))
    _ = _ := ?_
  unfold referenceDensityTorusInteraction
  refine Finset.sum_congr rfl fun p hp => ?_
  calc
    _ = ∑ q ∈ S, ∫ z : G × G, a p q z • (X p * Y q) :=
      integral_finsetSum S (fun q _ => hi p q)
    _ = ∑ q ∈ S, (if q = -p then (L : ℂ)^2 * referenceUV_potentialFourier L v p else 0) •
        (X p * Y q) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      calc
        _ = (∫ z : G × G, a p q z) • (X p * Y q) := integral_smul_const _ _
        _ = _ := congrArg (fun c : ℂ => c • (X p * Y q))
          (referenceUV_potential_pair_densityPhases L v hv p q)
    _ = _ := ?_
  have hp' : -p ∈ S := by
    obtain ⟨⟨i,j⟩, _, hij⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨(j,i), Finset.mem_univ _, ?_⟩
    rw [← hij]
    ext <;> simp
  rw [Finset.sum_eq_single_of_mem (-p) hp']
  · simp [X, Y]
  · intro q _ hq
    simp [hq]

/-- The finite-carrier density lies in the even Grassmann algebra. -/
theorem referenceUV_densityOnTorus_even (L : ℝ) (hL : 0 < L) (M : ℕ) (ω : Bool)
    (z : ReferenceUVSquareTorus L) :
    GrassmannEven (referenceUV_densityOnTorus L hL M ω z) :=
  grassmannEven_sum _ _ (fun p _ =>
    (referenceUV_densityFourier_even L hL M (ω,p)).smul _)

/-- Interchanging the two density sites recovers the order used by
the bare retained-slot enumeration, because the spatial potential is even. -/
theorem referenceUV_bareInteraction_reversedDensityOrder_eq_fourier_of_even
    (L : ℝ) [hL : Fact (0 < L)] (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (heven : ∀ z, v (-z) = v z) :
    (∫ z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L,
      v (z.1-z.2) • (referenceUV_densityOnTorus L hL.out M false z.1 *
        referenceUV_densityOnTorus L hL.out M true z.2)) =
      referenceDensityTorusInteraction L hL.out M 1 (referenceUV_potentialFourier L v) := by
  let G := ReferenceUVSquareTorus L
  let F := fun z : G × G => v (z.1-z.2) •
    (referenceUV_densityOnTorus L hL.out M false z.1 * referenceUV_densityOnTorus L hL.out M true z.2)
  change (∫ z, F z ∂(volume : Measure G).prod volume) = _
  rw [← integral_prod_swap F]
  convert referenceUV_bareInteraction_integral_eq_fourier L M v hv using 1
  apply integral_congr_ae
  filter_upwards [] with z
  change v (z.2-z.1) • (referenceUV_densityOnTorus L hL.out M false z.2 *
    referenceUV_densityOnTorus L hL.out M true z.1) = _
  rw [← neg_sub, heven, ((referenceUV_densityOnTorus_even L hL.out M false z.2).commute _).eq]

/-- An arbitrary continuous spatial source gives a finite sum of density
insertions on the common carrier. Its Fourier coefficients are obtained
by integration against the same phases as those of the bare density. -/
theorem referenceUV_sourceInsertion_integral_eq_fourier
    (L : ℝ) [hL : Fact (0 < L)] (M : ℕ) (ω : Bool)
    (J : ReferenceUVSquareTorus L → ℂ) (hJ : Continuous J) :
    (∫ z : ReferenceUVSquareTorus L, J z • referenceUV_densityOnTorus L hL.out M ω z) =
      ∑ p ∈ referenceDensityTorusDifferenceSet L hL.out M,
        referenceUV_potentialFourier L J p • referenceDensityTorusDensityFourier L hL.out M ω p := by
  let S := referenceDensityTorusDifferenceSet L hL.out M
  let ρ := referenceDensityTorusDensityFourier L hL.out M ω
  have he (z : ReferenceUVSquareTorus L) :
      J z • referenceUV_densityOnTorus L hL.out M ω z =
        ∑ p ∈ S, (J z * referenceUV_densityPhase L p z) • ρ p := by
    simp only [referenceUV_densityOnTorus, S, ρ, Finset.smul_sum, smul_smul]
  have hi (p : ℤ × ℤ) : Integrable (fun z =>
      (J z * referenceUV_densityPhase L p z) • ρ p) :=
    (((hJ.mul (continuous_densityPhase L p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_const _)
  calc
    _ = ∫ z : ReferenceUVSquareTorus L, ∑ p ∈ S,
        (J z * referenceUV_densityPhase L p z) • ρ p := by simp only [he]
    _ = ∑ p ∈ S, ∫ z : ReferenceUVSquareTorus L,
        (J z * referenceUV_densityPhase L p z) • ρ p :=
      integral_finsetSum S (fun p _ => hi p)
    _ = _ := Finset.sum_congr rfl fun p _ => integral_smul_const _ _

/-- A scalar convolution read in one relative Fourier mode is the
product of its two Fourier pairings. The Haar factors match those
of the source product in the central displacement chart. -/
theorem referenceUV_torusScalarConvolution_pair_densityPhase
    (L : ℝ) [Fact (0 < L)] (f g : ReferenceUVSquareTorus L → ℂ)
    (hf : Continuous f) (hg : Continuous g) (p : ℤ × ℤ) :
    (∫ x : ReferenceUVSquareTorus L, (∫ y : ReferenceUVSquareTorus L,
      f y * g (x-y)) * referenceUV_densityPhase L p x) =
      referenceUV_potentialFourier L f p * referenceUV_potentialFourier L g p := by
  let G := ReferenceUVSquareTorus L
  let e := referenceUV_densityPhase L p
  let F := fun z : G × G => (f z.2 * g (z.1-z.2)) * e z.1
  have hF : Continuous F :=
    ((hf.comp continuous_snd).mul (hg.comp (continuous_fst.sub continuous_snd))).mul
      ((continuous_densityPhase L p).comp continuous_fst)
  have hFi : Integrable F ((volume : Measure G).prod volume) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfirst : (∫ x : G, (∫ y : G, f y * g (x-y)) * e x) = ∫ z : G × G, F z := by
    change _ = ∫ z, F z ∂(volume : Measure G).prod volume
    rw [integral_prod F hFi]
    apply integral_congr_ae
    filter_upwards with x
    exact (integral_mul_const _ _).symm
  have : (volume : Measure G).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  have hsecond (y : G) : (∫ x : G, F (x,y)) =
      (f y * e y) * referenceUV_potentialFourier L g p := by
    calc
      _ = ∫ x : G, F (x+y,y) := (integral_add_right_eq_self (fun x => F (x,y)) y).symm
      _ = ∫ x : G, (f y * e y) * (g x * e x) := by
        apply integral_congr_ae
        filter_upwards with x
        change (f y * g (x+y-y)) * referenceUV_densityPhase L p (x+y) = _
        rw [add_sub_cancel_right, densityPhase_add]
        dsimp only [e]
        ring
      _ = _ := by rw [integral_const_mul]; rfl
  rw [hfirst]
  change (∫ z, F z ∂(volume : Measure G).prod volume) = _
  rw [integral_prod_symm F hFi]
  simp_rw [hsecond, integral_mul_const]
  rfl

end TiltedIsing.Impl.RG
