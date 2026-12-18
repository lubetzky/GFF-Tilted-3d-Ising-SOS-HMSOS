-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TreeLineImages
public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistorySigns
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv

/-! # Pointwise unfolding of a native BBF history -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem covarianceProduct_eq_prod_slots {q b : ℕ}
    (A : Matrix (Fin q) (Fin q) ℂ) (H : ContractionHistory q b) :
    contractionCovarianceProduct A H =
      ∏ l : Fin b, A ((contractionHistoryBlack H).get
        (Fin.cast (contractionHistoryBlack_length H).symm l))
        ((contractionHistoryWhite H).get (Fin.cast (contractionHistoryWhite_length H).symm l)) := by
  rw [jetKernelOneStep_history_covariance_slots]
  let B := contractionHistoryBlack H
  let W := contractionHistoryWhite H
  let D := List.zipWith (fun i j => A i j) B W
  have hD : D.length = b := by
    simp only [D, B, W, List.length_zipWith, contractionHistoryBlack_length,
      contractionHistoryWhite_length, min_self]
  let f (l : Fin b) := A (B.get (Fin.cast (contractionHistoryBlack_length H).symm l))
    (W.get (Fin.cast (contractionHistoryWhite_length H).symm l))
  have hlist : D = List.ofFn f := by
    apply List.ext_get
    · simpa only [List.length_ofFn] using hD
    · intro m hm hn
      simp only [List.get_eq_getElem, D, List.getElem_zipWith, List.getElem_ofFn, f, Fin.val_cast]
  change D.prod = ∏ l, f l
  rw [hlist, List.prod_ofFn]

/-- A wrapped output test paired with one BBF history. The selected lines
and the residual determinant can use different spatial kernels. -/
@[expose] noncomputable def nativeUVC3TestedMixedHistory
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+n)) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (j : Fin n ⊕ Fin 0)
    (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (out : (Fin n ⊕ Fin 0) → ℝ × ℝ)
    (P C : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  (referenceUV_liftSign (referenceUV_wrapImages L j out) * F (referenceUV_wrapReanchor L j out)) *
    (contractionCovarianceProduct P H *
      ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex C s H).det)

/-- A torus history is the absolutely convergent rooted image series
of histories with planar selected lines and torus residual entries. -/
theorem nativeUVC3MixedHistory_imageExpansion
    {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (ha : ∀ v, Even (a.words v).length) (hn : Even n)
    (S : Finset (ForestPair (Fin (b+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (hH : ContractionHistoryCompatible S.toList a.blackVertex a.whiteVertex H)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (hM : h ≤ M)
    (root : Fin (b+1)) (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (out : (Fin n ⊕ Fin 0) → ℝ × ℝ) :
    let C := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ x y
    let Z := {γ : Fin (b+1) → ℤ × ℤ // γ root = 0}
    let A (γ : Z) i := x i + referenceUV_imageDisplacement L (γ.val (a.blackVertex i))
    let B (γ : Z) i := y i + referenceUV_imageDisplacement L (γ.val (a.whiteVertex i))
    let O (γ : Z) k := out k + referenceUV_imageDisplacement L
      (Sum.elim (fun i => γ.val (a.owner (Fin.natAdd (q+q) i))) Fin.elim0 k)
    let P (γ : Z) := referenceUV_bandOccurrenceCovariance (fun ω u =>
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator h ω) (-u)) χ ψ (A γ) (B γ)
    let R (γ : Z) := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ (A γ) (B γ)
    let J (γ : Z) := nativeUVC3TestedMixedHistory a S H L j F (O γ) (P γ) (R γ)
    Summable (fun γ => ‖J γ‖) ∧ (∑' γ, J γ) = nativeUVC3TestedMixedHistory a S H L j F out C C := by
  intro C Z A B O P R J
  let ix (l : Fin S.toList.length) := (contractionHistoryBlack H).get
    (Fin.cast (contractionHistoryBlack_length H).symm l)
  let iy (l : Fin S.toList.length) := (contractionHistoryWhite H).get
    (Fin.cast (contractionHistoryWhite_length H).symm l)
  let src := a.blackVertex ∘ ix
  let dst := a.whiteVertex ∘ iy
  let active (l : Fin S.toList.length) := decide (χ (ix l) = ψ (iy l))
  let U (l : Fin S.toList.length) := x (ix l) - y (iy l)
  let D (γ : Z) := Matrix.of fun i k =>
    referenceDensityTorusImageSign (γ.val (a.blackVertex i) - γ.val (a.whiteVertex k)) * P γ i k
  obtain ⟨hs, hsum⟩ := nativeUVC3TreeLineImages_eq L hL M h hM S hS src dst
    (contractionHistoryCompatible_get S.toList a.blackVertex a.whiteVertex H hH)
    root (χ ∘ ix) active U
  have hC : (∏ l, if active l then -nativeUVC3FiniteShellKernel L hL M h
      ((χ ∘ ix) l) (U l) else 0) = contractionCovarianceProduct C H := by
    rw [covarianceProduct_eq_prod_slots]
    apply Finset.prod_congr rfl
    intro l _
    simp only [active, decide_eq_true_eq, Function.comp_apply, U, C,
      nativeUVC3ShellOccurrenceCovariance, Matrix.of_apply, ix, iy]
  let w := (referenceUV_liftSign (referenceUV_wrapImages L j out) * F (referenceUV_wrapReanchor L j out)) *
    ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex C s H).det
  have hJ (γ : Z) : J γ = w * contractionCovarianceProduct (D γ) H := by
    change nativeUVC3TestedMixedHistory a S H L j F (O γ) (P γ) (R γ) = _
    unfold nativeUVC3TestedMixedHistory
    rw [nativeUVC3MixedHistory_wrap_absorbs_images a ha hn S H L hL M h χ ψ x y γ.val
      j out F (P γ)]
    unfold w
    ring
  have hD (γ : Z) : contractionCovarianceProduct (D γ) H =
      ∏ l, if active l then -referenceDensityTorusImageSign (γ.val (src l) - γ.val (dst l)) *
        shellInverseFourierInterpolation (nativeUVC3ShellPropagator h ((χ ∘ ix) l))
          (-(U l + referenceUV_imageDisplacement L (γ.val (src l) - γ.val (dst l)))) else 0 := by
    rw [covarianceProduct_eq_prod_slots]
    apply Finset.prod_congr rfl
    intro l _
    have hd : A γ (ix l) - B γ (iy l) =
        U l + referenceUV_imageDisplacement L (γ.val (src l) - γ.val (dst l)) := by
      simp only [A, B, U, src, dst, Function.comp_apply, referenceUV_imageDisplacement]
      ext <;> simp <;> ring
    change D γ (ix l) (iy l) = _
    simp only [D, P, referenceUV_bandOccurrenceCovariance, Matrix.of_apply, active,
      decide_eq_true_eq, Function.comp_apply, hd, src, dst]
    split_ifs <;> simp [mul_neg, neg_mul]
  simp_rw [hD] at hJ
  constructor
  · refine (hs.mul_left ‖w‖).congr fun γ => ?_
    rw [hJ γ]
    exact (norm_mul w _).symm
  · simp_rw [hJ]
    rw [tsum_mul_left, hsum, hC]
    unfold nativeUVC3TestedMixedHistory w
    ring

end TiltedIsing.Impl.Reference
