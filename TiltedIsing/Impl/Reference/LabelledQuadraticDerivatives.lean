-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import all TiltedIsing.Impl.Reference.SelectedOrdinaryCumulantJet
import all TiltedIsing.Impl.RG.ReferencePlanarFirstOrderJetRealization
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuadraticMass
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledReadSmooth
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledTaylor
public import TiltedIsing.Impl.Reference.SelectedOrdinaryQuadraticRead
import Mathlib.Tactic

/-! # Native derivative labels of the quadratic Taylor jet -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At a pinned quadratic word, each derivative in the displacement
belongs to the moving occurrence. The first and second Taylor tests
therefore use the same ordered native word with one and two new labels. -/
theorem nativeOrdinaryPinnedPair_fderiv_iteratedFDeriv
    (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (β : Fin 2 → Bool × Bool) (d e : List (ℝ × ℝ)) :
    let F (R : List (ℝ × ℝ)) (y : ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c L T a read β ![d,R] ![0,y]
    ContDiff ℝ 2 (F e) ∧
      (∀ y v, fderiv ℝ (F e) y v = F (v :: e) y) ∧
      ∀ y v w, iteratedFDeriv ℝ 2 (F e) y ![v,w] = F (v :: w :: e) y := by
  classical
  intro F
  let V : Fin 2 → Gen (irDim c L) := ![nativeOrdinaryOccurrenceJet c L T a (β 0) d 0, 0]
  let K := nativeOrdinaryOccurrenceRead read V 1
  have hK (R : List (ℝ × ℝ)) (y : ℝ × ℝ) :
      F R y = K (nativeOrdinaryOccurrenceJet c L T a (β 1) R y) := by
    simp only [F, K, nativeOrdinaryLabelledRetainedRead, nativeOrdinaryOccurrenceRead,
      LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, AlternatingMap.coe_multilinearMap]
    apply congrArg (fun p => read (ExteriorAlgebra.ιMulti ℂ 2 p))
    funext i
    fin_cases i <;> simp [V, Function.update]
  have hSmooth (R : List (ℝ × ℝ)) : ContDiff ℝ 2 (F R) := by
    rw [show F R = (fun y => K (nativeOrdinaryOccurrenceJet c L T a (β 1) R y)) from funext (hK R)]
    simp only [nativeOrdinaryOccurrenceJet, map_sum, map_smul]
    apply ContDiff.sum
    intro p _
    by_cases hp : decide (p.2 = 1) = (β 1).1
    · simp only [ite_eq_left hp, ← retainedPhaseCLM_apply]
      exact ((contDiff_const.mul ((retainedPhaseCLM T p.1.val (β 1).2).contDiff.cexp)).mul
        contDiff_const).smul contDiff_const
    · simp only [ite_eq_right hp, zero_smul]
      exact contDiff_const
  have hFirst (R : List (ℝ × ℝ)) (y v : ℝ × ℝ) :
      fderiv ℝ (F R) y v = F (v :: R) y := by
    have hpath : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hd : HasFDerivAt (F R) (fderiv ℝ (F R) y) (y + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using
        ((hSmooth R).differentiable (by norm_num) y).hasFDerivAt
    have hj := hasDerivAt_occurrenceJet_read c L T a (β 1) K R y v 0
    simp only [← hK, zero_smul, add_zero] at hj
    have hcomp := hd.comp_hasDerivAt 0 hpath
    exact hcomp.unique (by simpa only [Function.comp_def] using hj)
  refine ⟨hSmooth e, hFirst e, fun y v w => ?_⟩
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  let ev : ((ℝ × ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ w
  have heq : ev ∘ fderiv ℝ (F e) = F (w :: e) :=
    funext fun z => hFirst e z w
  have hD : DifferentiableAt ℝ (fderiv ℝ (F e)) y :=
    ((hSmooth e).fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).differentiable
      (by norm_num) y
  have hd := (ev.hasFDerivAt.comp y hD.hasFDerivAt).fderiv
  rw [heq] at hd
  exact (congrArg (fun P : (ℝ × ℝ) →L[ℝ] ℂ => P v) hd).symm.trans (hFirst (w :: e) y v)

/-- At fixed period the second derivative of the pinned word has a
uniform bound in its displacement. The four tests on coordinate
directions suffice by bilinearity. -/
theorem nativeOrdinaryPinnedPair_secondDerivative_bounded
    (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (β : Fin 2 → Bool × Bool) (d e : List (ℝ × ℝ)) :
    let F (y : ℝ × ℝ) := nativeOrdinaryLabelledRetainedRead c L T a read β ![d,e] ![0,y]
    ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ 2 F y‖ ≤ B := by
  intro F
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let xcoord (u : ℝ × ℝ) : Fin 2 → ℝ := ![u.1,u.2]
  choose B hB using fun i j : Fin 2 =>
    (nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read β
      ![d, E i :: E j :: e]).2
  refine ⟨∑ i, ∑ j, max 0 (B i j), fun y => ?_⟩
  let Q := iteratedFDeriv ℝ 2 F y
  have hQ (v w : ℝ × ℝ) :
      Q ![v,w] = fderiv ℝ (fderiv ℝ F) y v w := iteratedFDeriv_two_apply F y ![v,w]
  have hcoord (u : ℝ × ℝ) : ∑ i, xcoord u i • E i = u := by
    simp [Fin.sum_univ_two, xcoord, E]
  have hcoord_le (u : ℝ × ℝ) (i : Fin 2) : ‖xcoord u i‖ ≤ ‖u‖ := by
    fin_cases i
    · exact norm_fst_le u
    · exact norm_snd_le u
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => le_max_left _ _)
  intro v
  rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hExpansion :
      Q ![v 0,v 1] = ∑ i, ∑ j, (xcoord (v 0) i * xcoord (v 1) j) • Q ![E i,E j] := by
    rw [hQ]
    conv_lhs => rw [← hcoord (v 0), ← hcoord (v 1)]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      Finset.smul_sum, smul_smul, hQ]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [hExpansion, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, norm_mul]
  have hQ' : ‖Q ![E i,E j]‖ ≤ max 0 (B i j) := by
    have hD := (nativeOrdinaryPinnedPair_fderiv_iteratedFDeriv c L T a read β d e).2.2
      y (E i) (E j)
    change Q ![E i,E j] = _ at hD
    rw [hD]
    exact (hB i j ![0,y]).trans (le_max_right _ _)
  calc
    _ ≤ (‖v 0‖ * ‖v 1‖) * max 0 (B i j) :=
      mul_le_mul (mul_le_mul (hcoord_le _ _) (hcoord_le _ _) (norm_nonneg _) (norm_nonneg _))
        hQ' (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The ordinary degree-two torus test splits into its signed finite
contact and slope, plus four coefficient measures with two derivatives
on the moving field. The measures are the same ones bounded by the
quadratic half-radius moment estimate. -/
theorem nativeOrdinaryPinnedPair_finiteTrim
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (β : Fin 2 → Bool × Bool)
    (hshift : ∀ (y : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ),
      nativeCenteredRetainedRead c L T a read 2 β (fun i => y i+z) =
        nativeCenteredRetainedRead c L T a read 2 β y)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let η := referenceUV_wrappedCoefficientReanchor T (.inl 0) μ
    let u (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_wrapReanchor T (.inl 0) x (.inl 1)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let coord (v : ℝ × ℝ) : Fin 2 → ℝ := ![v.1,v.2]
    let F (R : List (ℝ × ℝ)) (y : ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c L T a read β ![[],R] ![0,y]
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ x, nativeCenteredRetainedRead c L T a read 2 β (x ∘ Sum.inl) ∂[B; μ]) =
      (∫ᵛ x, (F [] 0 + F [u x] 0) ∂[B; η]) +
        ∑ i, ∑ j, ∫ᵛ y, F [E i, E j] y
          ∂[B; referencePlanar_p115_taylorJetMeasure 1 η u (fun x => coord (u x) i * coord (u x) j)] := by
  classical
  intro η u E coord F B
  have hF : (fun y => nativeCenteredRetainedRead c L T a read 2 β ![0,y]) = F [] := by
    funext y
    unfold F nativeOrdinaryLabelledRetainedRead nativeCenteredRetainedRead
    congr 1
    congr 1
    funext i
    fin_cases i <;> simp [nativeOrdinaryOccurrenceJet_nil]
  obtain ⟨hSmooth, hFirst, hSecond⟩ :=
    nativeOrdinaryPinnedPair_fderiv_iteratedFDeriv c L T a read β [] []
  obtain ⟨M, hBound⟩ := nativeOrdinaryPinnedPair_secondDerivative_bounded c L T a read β [] []
  have hTrim := selectedOrdinaryQuadraticRead_pair_eq_jet_of_translate c L T a read β hshift μ
  dsimp only at hTrim
  rw [hF] at hTrim
  change ContDiff ℝ 2 (F []) at hSmooth
  change (∀ y v, fderiv ℝ (F []) y v = F [v] y) at hFirst
  change (∀ y v w, iteratedFDeriv ℝ 2 (F []) y ![v,w] = F [v,w] y) at hSecond
  change (∀ y, ‖iteratedFDeriv ℝ 2 (F []) y‖ ≤ M) at hBound
  rw [hTrim hSmooth M hBound]
  congr 1
  · apply congrArg (fun G : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℂ => ∫ᵛ x, G x ∂[B; η])
    funext x
    exact congrArg₂ (· + ·) (congrFun hF 0) (hFirst 0 (u x))
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    let τ := referencePlanar_p115_taylorJetMeasure 1 η u (fun x => coord (u x) i * coord (u x) j)
    apply congrArg (fun G : (ℝ × ℝ) → ℂ => ∫ᵛ y, G y ∂[B; τ])
    exact funext fun y => hSecond y (E i) (E j)

end TiltedIsing.Impl.Reference.Packet7R1
