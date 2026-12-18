-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatchProducts
import Mathlib.Tactic

/-! # Actual external convolution vectors on finite output windows

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The two halves of the exterior
generator carrier are the two physical colours. Each occurrence is
the actual external cutoff convolution, with the source colour balance
and prescribed degree weight. Injectivity is needed only for output
coordinates within one colour, never between input supports.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Any finite output window is bounded by the actual weighted lattice
norm of the convolution kernel. -/
theorem firstTreeFiniteConvolution_sum_le {d : ℕ}
    (f : (ℤ × ℤ) → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*‖f x‖))
    (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site) (centre : ℤ × ℤ) :
    (∑ i : Fin d, ‖f (centre-site i)‖) ≤ firstIntegrationExternalWeightedL1 a f := by
  let p := fun i => centre-site i
  have hp : Function.Injective p := by
    intro i j h
    apply hinj
    exact sub_right_injective h
  calc
    _ ≤ ∑ i : Fin d, firstIntegrationSpatialWeight a (p i)*‖f (p i)‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply le_mul_of_one_le_left (norm_nonneg _)
      exact Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))
    _ = ∑ x ∈ Finset.univ.image p, firstIntegrationSpatialWeight a x*‖f x‖ := by
      rw [Finset.sum_image (fun i _ j _ h => hp h)]
    _ ≤ _ := hs.sum_le_tsum _ (fun x hx => by
      unfold firstIntegrationSpatialWeight; positivity)

/-- Two physical colour blocks on the exterior generator carrier. -/
def firstTreeTwoColourVector {d : ℕ} (f g : Fin d → ℂ) : GeneratorSpace d :=
  fun j => Fin.append f g (Fin.cast (two_mul d) j)

theorem firstTreeTwoColourVector_sum {d : ℕ} (f g : Fin d → ℂ) :
    (∑ j : Fin (2*d), ‖firstTreeTwoColourVector f g j‖) =
      (∑ j : Fin d, ‖f j‖) + ∑ j : Fin d, ‖g j‖ := by
  calc
    _ = ∑ j : Fin (d+d), ‖Fin.append f g j‖ :=
      Fintype.sum_equiv (finCongr (two_mul d)) _ _ (fun j => rfl)
    _ = _ := by
      have hright (i : Fin d) : i.addNat d = Fin.natAdd d i := by
        apply Fin.ext
        exact Nat.add_comm _ _
      rw [Fin.sum_univ_add]
      simp only [hright,Fin.append_left,Fin.append_right]

/-- Actual balanced external fields, including the degree weight `c`.
White rows use the ordinary cutoff; black columns use the actual
selected-matrix convolution, not its majorant. -/
noncomputable def firstTreePatchConvolutionVector
    {V : Type*} [Fintype V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (site : Fin d → ℤ × ℤ)
    (x : FirstTreePatchLabel n) : GeneratorSpace d :=
  if x.2 then firstTreeTwoColourVector
    (fun j => ((c*Real.sqrt radius : ℝ) : ℂ) *
      firstIntegrationExternalKernel D.weights ζ (2*radius) 0
        ((firstTreePatchWhitePosition (S x.1.1) x.1.2).1-site j))
    (fun _ : Fin d => 0)
  else firstTreeTwoColourVector (fun _ : Fin d => 0)
    (fun j => ((c/Real.sqrt radius : ℝ) : ℂ) *
      firstBalanceBlackKernel (S x.1.1) D.weights ζ (2*radius) x.1.2
        ((firstTreePatchBlackPosition (S x.1.1) x.1.2).1-site j))

/-- The actual convolution vectors discharge the external-budget
premise of the finite cumulant bound. All infinite norms here are
summable, as supplied by the parameter node. -/
theorem firstTreePatchConvolutionVector_budget
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (hw : Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 x‖))
    (hb : ∀ v i, Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖firstBalanceBlackKernel (S v) D.weights ζ (2*radius) i x‖))
    (x : FirstTreePatchLabel n) :
    (∑ j : Fin (2*d), ‖firstTreePatchConvolutionVector S D ζ radius c site x j‖) ≤
      firstTreePatchExternalBudget S D ζ radius a c x := by
  unfold firstTreePatchConvolutionVector firstTreePatchExternalBudget
  split_ifs
  · simp only [firstTreeTwoColourVector_sum,norm_zero,
      Finset.sum_const_zero,add_zero,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg (Real.sqrt_nonneg radius),
      abs_of_nonneg (mul_nonneg hc (Real.sqrt_nonneg radius)),
      ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (firstTreeFiniteConvolution_sum_le _ a ha hw
      site hinj (firstTreePatchWhitePosition (S x.1.1) x.1.2).1)
      (mul_nonneg hc (Real.sqrt_nonneg radius))).trans_eq
    unfold firstNodeWhiteExternalCost
    ring
  · simp only [firstTreeTwoColourVector_sum,norm_zero,
      Finset.sum_const_zero,zero_add,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg (Real.sqrt_nonneg radius),
      abs_of_nonneg (div_nonneg hc (Real.sqrt_nonneg radius)),
      ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (firstTreeFiniteConvolution_sum_le _ a ha (hb _ _)
      site hinj (firstTreePatchBlackPosition (S x.1.1) x.1.2).1)
      (div_nonneg hc (Real.sqrt_nonneg radius))).trans_eq
    unfold firstNodeBlackExternalCost
    ring

end TiltedIsing.Impl.RG
