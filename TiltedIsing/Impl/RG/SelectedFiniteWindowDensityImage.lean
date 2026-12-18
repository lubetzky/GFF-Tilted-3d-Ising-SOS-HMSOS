-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLineImage
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import all TiltedIsing.Impl.RG.FiniteWindowPinnedMajorant
import all TiltedIsing.Impl.RG.ReferenceUVTorusMarkedReanchor
import TiltedIsing.Impl.Reference.C3QuarticOccupiedRowPinning
import TiltedIsing.Impl.RG.ReferenceUVTorusBareLift
import Mathlib.Tactic

/-! # Image character of the selected finite Gaussian logarithm -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann

private noncomputable def selectionMatrix (w : Window) {r f q : ℕ}
    (η : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Slots f q) (y : ReferenceUVBarePositions r q) :
    let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L) η s j
    Matrix (Fin A.contractedPairs) (Fin A.contractedPairs) ℂ :=
  let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L) η s j
  Matrix.of fun i l => if A.blackChirality i = A.whiteChirality l then
    nativeLine w (A.blackChirality i) (A.blackPosition y i - A.whitePosition y l) else 0

private theorem selectionDensity_eq_marked (w : Window) {r f q : ℕ}
    (η : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j k : Slots f q) (x y : ReferenceUVBarePositions r q) [Nonempty (Fin (r+q))] :
    let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L) η s j
    nativeWindowSelectionDensity w r η s k y =
      gaussianMarkedTreeCoefficient A.occurrences id id (A.retainedProbes x)
        (selectionMatrix w η s j y) A.monomial := by
  intro A
  have hp : nativeWindowSelectionDensity w r η s k y =
      nativeWindowSelectionDensity w r η s j y := rfl
  have hx : A.retainedProbes x = A.retainedProbes y := rfl
  rw [hp, hx]
  simpa only [nativeWindowSelectionDensity, selectionMatrix, A, Fintype.card_fin] using
    referenceUV_gaussianPartitionSeries_log_eq_markedTree A.occurrences id id
      (A.retainedProbes y) (selectionMatrix w η s j y) A.evenWords A.monomial

private theorem selectionMatrix_reanchor (w : Window) {r f q : ℕ}
    (η : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Slots f q) (x : ReferenceUVBarePositions r q) (p : Fin (2*r+q)) :
    selectionMatrix w η s j (referenceUV_reanchor p x) = selectionMatrix w η s j x := by
  apply Matrix.ext
  intro i l
  simp only [selectionMatrix, referenceUV_bareSelectedCoefficient,
    referenceUV_reanchor, sub_sub_sub_cancel_right]
  rfl

private theorem selectionDensity_add_images (w : Window) (r : ℕ) {f q : ℕ}
    (η : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j k : Slots f q) (x : ReferenceUVBarePositions r q) (a : Fin (2*r+q) → ℤ × ℤ)
    [Nonempty (Fin (r+q))] :
    nativeWindowSelectionDensity w r η s k (fun i => x i + referenceUV_imageDisplacement w.L (a i)) =
      referenceUV_liftSign (a ∘ referenceUV_bareOutputSites s) *
        nativeWindowSelectionDensity w r η s j x := by
  let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L) η s j
  let role := referenceUV_bareRole s.val
  let n := firstTreeRoleCount role .fastBlack
  have hs := (Finset.mem_filter.mp s.property).2
  let e := (firstTreeBalancedRoleEnum role hs.1).trans
    (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let site := referenceUV_bareSite ∘ e
  let b := fun i : Fin n => site (Fin.castAdd _ (Fin.castAdd n i))
  let c := fun i : Fin n => site (Fin.castAdd _ (Fin.natAdd n i))
  let B := fun i : Fin n => referenceDensityTorusImageSign (a (b i))
  let W := fun i : Fin n => referenceDensityTorusImageSign (a (c i))
  let E := referenceUV_liftSign (a ∘ referenceUV_bareOutputSites s)
  have hprod : (∏ i, B i) * (∏ i, W i) * E = 1 := by
    have hp := (Fintype.prod_equiv e _ (fun (z : JetKernelOneStepInputSlots
      (referenceUV_bareDegree r q)) => referenceDensityTorusImageSign
        (a (referenceUV_bareSite z))) (fun _ => rfl)).trans (referenceUV_bareSiteSign_prod a)
    rw [Fin.prod_univ_add, Fin.prod_univ_add] at hp
    have he : (∏ i : Fin (firstTreeRoleCount role .external),
        referenceDensityTorusImageSign (a (site (Fin.natAdd (n+n) i)))) = E := by
      apply Fintype.prod_equiv (finCongr hs.2)
      intro i
      simp only [referenceUV_bareOutputSites, Function.comp_apply, site, e,
        Equiv.trans_apply, finCongr_apply]
      rfl
    change (∏ i, B i) * (∏ i, W i) * (∏ i : Fin (firstTreeRoleCount role .external),
      referenceDensityTorusImageSign (a (site (Fin.natAdd (n+n) i)))) = 1 at hp
    rwa [he] at hp
  have hsign : (∏ i, B i) * (∏ i, W i) = E := by
    rcases referenceUV_wrapSign_one_or_neg_one (a ∘ referenceUV_bareOutputSites s) with h | h
    · rw [show E = 1 from h, mul_one] at hprod
      exact hprod.trans h.symm
    · rw [show E = -1 from h] at hprod
      rw [mul_neg, mul_one, neg_eq_iff_eq_neg] at hprod
      exact hprod.trans h.symm
  let C := selectionMatrix w η s j
  let moved := fun i => x i + referenceUV_imageDisplacement w.L (a i)
  have hC (i l : Fin n) : C moved i l = B i * C x i l * W l := by
    change (if A.blackChirality i = A.whiteChirality l then
      nativeLine w (A.blackChirality i) (moved (b i) - moved (c l)) else 0) =
      B i * (if A.blackChirality i = A.whiteChirality l then
        nativeLine w (A.blackChirality i) (x (b i) - x (c l)) else 0) * W l
    split_ifs
    · exact nativeLine_sub_add_images w _ _ _ _ _
    · simp
  rw [selectionDensity_eq_marked w η s j k x moved,
    selectionDensity_eq_marked w η s j j x x]
  simp only [gaussianMarkedTreeCoefficient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun H _ => ?_
  have h := packet7C3OccupiedMarkedDensity_mul_slotFactors A.occurrences
    (A.retainedProbes x) (A.retainedProbes x) (C x) (C moved) A.monomial S H B W 1 hC (by rw [one_mul])
  rw [mul_one] at h
  exact h.trans (congrArg (fun z => z * referenceUV_markedDensity A.occurrences id id
    (A.retainedProbes x) (C x) A.monomial S H) hsign)

private theorem selectionDensity_reanchor (w : Window) (r : ℕ) {f q : ℕ}
    (η : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j k : Slots f q) (x : ReferenceUVBarePositions r q)
    [Nonempty (Fin (r+q))] [Fact (0 < w.L)] :
    let u := referenceUV_bareOutputSites s
    nativeWindowSelectionDensity w r η s k (referenceUV_wrapReanchor w.L (u k) x) =
      referenceUV_liftSign (referenceUV_wrapImages w.L k (x ∘ u)) *
        nativeWindowSelectionDensity w r η s j x := by
  intro u
  let y := referenceUV_reanchor (u k) x
  let a := referenceUV_wrapImages w.L (u k) x
  have hp : referenceUV_wrapReanchor w.L (u k) x =
      fun i => y i + referenceUV_imageDisplacement w.L (a i) := by
    funext i
    exact referenceUV_wrapReanchor_apply_eq_add_image w.L (u k) x i
  rw [hp, selectionDensity_add_images w r η s j k y a]
  have hd : nativeWindowSelectionDensity w r η s j y =
      nativeWindowSelectionDensity w r η s j x := by
    rw [selectionDensity_eq_marked w η s j j x y,
      selectionDensity_eq_marked w η s j j x x, selectionMatrix_reanchor]
  have himage : a ∘ u = referenceUV_wrapImages w.L k (x ∘ u) := rfl
  rw [hd, himage]

private theorem orderedSelection_wrapReanchor (w : Window) (r : ℕ) {f q : ℕ}
    (η : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j k : Slots f q) (hL : 1 ≤ w.L)
    [Nonempty (Fin (r+q))] [Fact (0 < w.L)] :
    let v := referenceUV_gaussianTorusPotential w.L
    let A := referenceUV_bareSelectedCoefficient w.L v η s j
    let A' := referenceUV_bareSelectedCoefficient w.L v η s k
    (A'.measure.withDensity (nativeWindowSelectionDensity w r η s k)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor k ∘ A'.positions) =
      referenceUV_wrappedCoefficientReanchor w.L k
        ((A.measure.withDensity (nativeWindowSelectionDensity w r η s j)
          (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions)) := by
  intro v A A'
  let u := referenceUV_bareOutputSites s
  let P := fun x : ReferenceUVBarePositions r q => x ∘ u
  let e := referenceUV_wrapReanchor w.L (u k)
  let F := nativeWindowSelectionDensity w r η s j
  let F' := nativeWindowSelectionDensity w r η s k
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hv : Continuous v := (packet9_gaussianPotential_continuous_and_bound w.L w.pos).1
  have hμ : A.measure.map e = A'.measure ∧ A.measure.variation.map e = A'.measure.variation :=
    referenceUV_barePinnedMeasure_map_wrapReanchor w.L v hv (u j) (u k)
  have he := referenceUV_wrapReanchor_measurable w.L (u k)
  have hP : Measurable P := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hpj := (referenceUV_reanchor_measurable j).comp hP
  have hpk := (referenceUV_reanchor_measurable k).comp hP
  have hFcont := nativeWindowSelectionDensity_continuous w r η s j inferInstance
  have hF'cont := nativeWindowSelectionDensity_continuous w r η s k inferInstance
  have hF : A.measure.Integrable F :=
    nativeWindowPinnedIntegrable (f := f) (r := r) (q := q) w hL (u j) F hFcont
  have hF' : A'.measure.Integrable F' :=
    nativeWindowPinnedIntegrable (f := f) (r := r) (q := q) w hL (u k) F' hF'cont
  have hout : (referenceUV_reanchor k ∘ P) ∘ e =
      referenceUV_wrapReanchor w.L k ∘ (referenceUV_reanchor j ∘ P) := by
    funext x
    simp only [Function.comp_apply, wrapReanchor_reanchor]
    have hzero : e x (u k) = 0 := by
      change referenceUV_squareCellLift w.L (referenceUV_toSquareTorus w.L (x (u k)-x (u k))) = 0
      rw [sub_self]
      exact referenceUV_squareCellLift_zero w.L
    funext i
    change e x (u i) - e x (u k) = _
    rw [hzero, sub_zero]
    rfl
  have hd (x : ReferenceUVBarePositions r q) :
      (F' ∘ e) x =
      referenceUV_liftSign (referenceUV_wrapImages w.L k ((referenceUV_reanchor j ∘ P) x)) * F x := by
    simp only [Function.comp_apply, wrapImages_reanchor]
    exact selectionDensity_reanchor w r η s j k x
  change (A'.measure.withDensity F' B).map (referenceUV_reanchor k ∘ P) = _
  rw [map_withDensity_of_variation_map A.measure A'.measure e he hμ.1 hμ.2 F' hF'cont.measurable hF']
  have heq :
      ((A.measure.withDensity (F' ∘ e) B).map e).map (referenceUV_reanchor k ∘ P) =
        (A.measure.withDensity (F' ∘ e) B).map
          (referenceUV_wrapReanchor w.L k ∘ (referenceUV_reanchor j ∘ P)) := by
    ext T hT
    rw [VectorMeasure.map_apply _ hpk hT, VectorMeasure.map_apply _ he (hpk hT),
      VectorMeasure.map_apply _ ((referenceUV_wrapReanchor_measurable w.L k).comp hpj) hT]
    exact congrArg (fun g => (A.measure.withDensity (F' ∘ e) B) (g ⁻¹' T)) hout
  rw [heq]
  exact referenceUV_signedPushforward_of_density_transform w.L k A.measure F (F' ∘ e) hF _ hpj hd

/-- Re-pinning the actual ordered finite-window coefficient preserves its signed torus
measure. The pin change acts on the UV covariance at the window cutoff. -/
theorem ordered_wrapReanchor_of_vertices (w : Window) (r : ℕ) {f q : ℕ}
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (j k : Slots f q)
    (hL : 1 ≤ w.L) [Nonempty (Fin (r+q))] [Fact (0 < w.L)] :
    referenceUV_wrappedCoefficientReanchor w.L k (ordered w r η β j) =
      ordered w r η β k := by
  classical
  unfold ordered
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (orderedSelection_wrapReanchor w r η s j k hL).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
