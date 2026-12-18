-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSelections
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Integrability of the actual torus coefficient measures

The finite selected BBF densities are continuous in
the lifted position variables. Compact support of the base position
measure comes from the pinned site and the fundamental cell.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem referenceUV_continuous_covarianceProduct
    {X : Type*} [TopologicalSpace X] {m p : ℕ}
    (C : X → Matrix (Fin m) (Fin m) ℂ) (hC : ∀ i j, Continuous fun x => C x i j)
    (H : ContractionHistory m p) :
    Continuous fun x => contractionCovarianceProduct (C x) H := by
  induction p generalizing m with
  | zero => exact continuous_const
  | succ p ih =>
    cases m with
    | zero => exact nomatch H
    | succ m =>
      rcases H with ⟨i, j, H⟩
      exact (hC i j).mul (ih (fun x => (C x).submatrix i.succAbove j.succAbove)
        (fun a b => hC _ _) H)

private theorem referenceUV_continuous_spatialBand
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool) :
    Continuous (referenceUV_spatialBand L hL M h n ω) := by
  unfold referenceUV_spatialBand
  apply continuous_finsetSum
  intro j _
  unfold referenceDensityFiniteTorusShellKernel
  refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
  apply Continuous.mul _ continuous_const
  apply Complex.continuous_exp.comp
  unfold referenceDensityTorusRawFourierPhase
  fun_prop

/-- A marked coefficient is continuous jointly in position covariances
and surviving probe vectors, including at collisions. -/
theorem referenceUV_markedDensity_continuous_of_probes
    {X V : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    [Fintype V] [LinearOrder V] [Nonempty V] {m f d : ℕ}
    (a : GaussianOccurrenceFamily V (m+m+f)) (e : X → Fin f → GeneratorSpace d)
    (he : ∀ i, Continuous fun x => e x i)
    (u : Finset (Fin (2*d))) (C : X → Matrix (Fin m) (Fin m) ℂ)
    (hC : ∀ i j, Continuous fun x => C x i j)
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length) :
    Continuous (fun x => referenceUV_markedDensity a id id (e x) (C x) u S H) := by
  have hI : Continuous (fun x => ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex (C x) t H).det) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp
      (((continuous_forestInterpolation (wickSpanningTrees_isTree hS).isAcyclic _ _).comp
        (continuous_forestEdgeParameters _ _ S)).comp continuous_snd)).mul
          ((hC _ _).comp continuous_fst)
  have hCoord : Continuous (fun x => (monomialBasis d).coord u
      (ExteriorAlgebra.ιMulti ℂ f (e x))) := by
    classical
    let F := ((monomialBasis d).coord u).compMultilinearMap
      (ExteriorAlgebra.ιMulti ℂ f (M := GeneratorSpace d)).toMultilinearMap
    let b := Pi.basisFun ℂ (Fin (2*d))
    have hF (x : X) : F (e x) =
        ∑ a : Fin f → Fin (2*d), (∏ i, e x i (a i)) * F (fun i => b (a i)) := by
      have hrepr (i : Fin f) : (∑ j, e x i j • b j) = e x i := by
        simpa [b] using b.sum_repr (e x i)
      conv_lhs => rw [← funext hrepr]
      simp only [F.map_sum, F.map_smul_univ, smul_eq_mul]
    change Continuous (fun x => F (e x))
    simp_rw [hF]
    exact continuous_finsetSum _ fun a _ =>
      (continuous_finsetProd _ fun i _ => (continuous_apply (a i)).comp (he i)).mul
        continuous_const
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  exact (((continuous_const.mul (referenceUV_continuous_covarianceProduct C hC H)).mul hI).mul
    hCoord)

/-- With constant probe vectors the marked coefficient is continuous
in the positions of the contracted fields, including at collisions. -/
theorem referenceUV_markedDensity_continuous
    {X V : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    [Fintype V] [LinearOrder V] [Nonempty V] {m f d : ℕ}
    (a : GaussianOccurrenceFamily V (m+m+f)) (e : Fin f → GeneratorSpace d)
    (u : Finset (Fin (2*d))) (C : X → Matrix (Fin m) (Fin m) ℂ)
    (hC : ∀ i j, Continuous fun x => C x i j)
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length) :
    Continuous (fun x => referenceUV_markedDensity a id id e (C x) u S H) :=
  referenceUV_markedDensity_continuous_of_probes a (fun _ => e) (fun _ => continuous_const)
    u C hC S hS H

private theorem referenceUV_continuous_positionProjection
    {r q f : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Continuous (referenceUV_bareSelectedCoefficient L v χ s j).positions := by
  apply continuous_pi
  intro i
  exact continuous_apply _

private theorem referenceUV_barePinnedMeasure_integrable
    {r q : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (anchor : Fin (2*r+q)) (D : ReferenceUVBarePositions r q → ℂ) (hD : Continuous D) :
    (referenceUV_barePinnedMeasure L v anchor).Integrable D := by
  let K : Set (ReferenceUVBarePositions r q) :=
    Set.univ.pi (fun _ => Metric.closedBall 0 (L/2))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  let m (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
    if i = anchor then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
  have hm (i) : IsFiniteMeasure (m i) := by
    dsimp [m]
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hk : ∀ᵐ x ∂Measure.pi m, x ∈ K := by
    have hi (i : Fin (2*r+q)) :
        ∀ᵐ u ∂m i, u ∈ Metric.closedBall (0 : ℝ × ℝ) (L/2) := by
      dsimp [m]
      split_ifs
      · rw [ae_dirac_eq]
        change (0 : ℝ × ℝ) ∈ Metric.closedBall 0 (L/2)
        exact Metric.mem_closedBall_self (by positivity)
      · exact ae_restrict_mem Metric.isClosed_closedBall.measurableSet
    filter_upwards [Filter.eventually_all.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (hi i))]
      with x hx
    exact fun i _ => hx i
  let P := fun x : ReferenceUVBarePositions r q => ∏ i : Fin r,
    v (referenceUV_toSquareTorus L (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)))
  have hquot : Continuous (referenceUV_toSquareTorus L) :=
    ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L).comp continuous_snd)
  have hP : Continuous P := by
    apply continuous_finsetProd
    intro i _
    exact (hv.comp hquot).comp ((continuous_apply _).sub (continuous_apply _))
  have hPi : Integrable P (Measure.pi m) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hk]
    exact hP.continuousOn.integrableOn_compact hK
  change Integrable D ((Measure.pi m).withDensityᵥ P).variation
  rw [Measure.variation_withDensityᵥ hPi]
  have : IsFiniteMeasure ((Measure.pi m).withDensity fun x => ‖P x‖ₑ) :=
    ⟨by simpa [MeasureTheory.withDensity_apply] using (show (∫⁻ x, ‖P x‖ₑ ∂Measure.pi m) < ⊤ from hPi.2)⟩
  have hk' : ∀ᵐ x ∂((Measure.pi m).withDensity fun x => ‖P x‖ₑ), x ∈ K :=
    (withDensity_absolutelyContinuous _ _).ae_le hk
  rw [← Measure.restrict_eq_self_of_ae_mem hk']
  exact hD.continuousOn.integrableOn_compact hK

/-- The actual marked density is continuous on the bare position lift. -/
theorem referenceUV_bareSelectedCoefficient_markedContinuous
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    Continuous
      ((referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H) := by
  let a := referenceUV_bareSelectedCoefficient L v χ s j
  let C := fun x => referenceUV_torusOccurrenceCovariance L hL M h n
    a.blackChirality a.whiteChirality (a.blackPosition x) (a.whitePosition x)
  have hc (i k : Fin a.contractedPairs) : Continuous (fun x => C x i k) := by
    have hb : Continuous (fun x => a.blackPosition x i) := by
      dsimp only [a, referenceUV_bareSelectedCoefficient]
      apply continuous_apply
    have hw : Continuous (fun x => a.whitePosition x k) := by
      dsimp only [a, referenceUV_bareSelectedCoefficient]
      apply continuous_apply
    simp only [C, referenceUV_torusOccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · exact ((referenceUV_continuous_spatialBand L hL M h n _).comp (hb.sub hw)).neg
    · exact continuous_const
  exact referenceUV_markedDensity_continuous a.occurrences (a.retainedProbes 0)
    a.monomial C hc S hS H

/-- The finite selected BBF integrands for the bare torus action are
integrable against the pinned bare coefficient measure. -/
theorem referenceUV_bareSelectedCoefficient_marked_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    (referenceUV_bareSelectedCoefficient L v χ s j).measure.Integrable
      ((referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H) := by
  apply referenceUV_barePinnedMeasure_integrable L hL v hv
  exact referenceUV_bareSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H

/-- The torus ordered coefficient is the sum of all selected
signed BBF measures. Fixed source and external labels are kept. -/
theorem referenceUV_torusOrderedCoefficient_eq_markedTrees
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    let a := fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
      referenceUV_bareSelectedCoefficient L v χ s j
    referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M h n j =
      ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ •
      ∑ i ∈ Finset.univ.filter (fun s => referenceUV_bareRetainedWord χ s = α),
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          (a i).occurrences.blackVertex (a i).occurrences.whiteVertex,
          (((a i).measure.withDensity ((a i).markedDensity L hL M h n S H)
            (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ (a i).positions)) := by
  dsimp only
  apply referenceUV_anchoredCoefficient_eq_markedTrees
  · intro i _
    exact (referenceUV_continuous_positionProjection L v χ i j).measurable
  · intro i _ S hS H _
    exact referenceUV_bareSelectedCoefficient_marked_integrable L hL v hv χ i j M h n S hS H

end TiltedIsing.Impl.RG
