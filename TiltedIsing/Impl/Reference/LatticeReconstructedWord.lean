-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeReconstructedFourier
public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import Mathlib.Tactic

/-! # From reconstructed Fourier coordinates to native ordered words -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- All receiving Fourier tests of a signed row determine its masked
Grassmann word. Derivative and colour coefficients stay attached to
their ordered slots, including for rows with passive source positions. -/
theorem nativeSuccessorPairedJetWord_mask_eq_of_receivingFourier
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (j : ℕ) (a : ℂ)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hFourier : ∀ i : Fin f → IRPair c L,
      (∀ l, irEquiv c L (i l) ∈ lowShellModes c L j) →
      let F (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := ∏ l, Complex.exp
        (referenceDensityTorusRawFourierPhase T (i l).1.val
          (packet7C3RetainedPhaseSign (β l).2 • x (.inl l)))
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V]) =
        ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) :
    let Q := nativeReceivingLowModeProjection c L j
    Q (nativeSuccessorPairedJetWord c L T a β dirs V) =
      Q (nativeSuccessorPairedJetWord c L T a β dirs U) := by
  classical
  intro Q
  apply (basis (irDim c L)).ext_elem
  intro u
  let read := (basis (irDim c L)).coord u
  change read (Q (nativeSuccessorPairedJetWord c L T a β dirs V)) =
    read (Q (nativeSuccessorPairedJetWord c L T a β dirs U))
  let mask (i : Fin (4*irDim c L)) : ℂ := if blockMode i ∈ lowShellModes c L j then 1 else 0
  have hQ : Q = torus mask := nativeReceivingLowModeProjection_eq c L j
  let W := ∏ i ∈ u, mask i
  let Ω := (Fin f ⊕ Fin m) → ℝ × ℝ
  let args (x : Ω) (l : Fin f) := nativeOrdinaryOccurrenceJet c L T a (β l)
    ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (x (.inl l))
  let wedge := ExteriorAlgebra.ιMulti ℂ f (M := Gen (irDim c L))
  let H := (read.compAlternatingMap wedge).toMultilinearMap
  let φ (l : Fin f) (p : IRPair c L) (x : ℝ × ℝ) := Complex.exp
    (referenceDensityTorusRawFourierPhase T p.1.val (packet7C3RetainedPhaseSign (β l).2 • x))
  let J := (Finset.univ : Finset (IRPair c L)).filter (fun p => irEquiv c L p ∈ lowShellModes c L j)
  let C (l : Fin f) (p : IRPair c L) :=
    if decide (p.2 = 1) = (β l).1 then
      ((T : ℂ)^2)⁻¹ * (((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)).map
        (fun v => referenceDensityTorusRawFourierPhase T p.1.val (if (β l).2 then v else -v))).prod
    else 0
  let E (l : Fin f) (p : IRPair c L) : Gen (irDim c L) :=
    (if (β l).2 then -a⁻¹ else a⁻¹) • Pi.single (phiIdx (irEquiv c L p) (!(β l).2)) 1
  have hArg (x : Ω) (l : Fin f) :
      diagGen mask (args x l) = ∑ p ∈ J, (C l p * φ l p (x (.inl l))) • E l p := by
    simp only [args, nativeOrdinaryOccurrenceJet, map_sum, map_smul, J, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    have hs :
        diagGen mask (Pi.single (phiIdx (irEquiv c L p) (!(β l).2)) 1) =
          mask (phiIdx (irEquiv c L p) (!(β l).2)) •
            Pi.single (phiIdx (irEquiv c L p) (!(β l).2)) 1 := by
      ext k
      by_cases h : k = phiIdx (irEquiv c L p) (!(β l).2) <;>
        simp [diagGen, h]
    rw [hs]
    simp only [mask, blockMode_phi]
    by_cases h : irEquiv c L p ∈ lowShellModes c L j
    · cases hβ : (β l).2 <;>
        simp [h, hβ, packet7C3RetainedPhaseSign, C, φ, E, mul_right_comm]
    · simp [h]
  let F (i : Fin f → IRPair c L) (x : Ω) := ∏ l, φ l (i l) (x (.inl l))
  let D (i : Fin f → IRPair c L) := (∏ l, C l (i l)) * H (fun l => E l (i l))
  have hExpand (x : Ω) : W * read (wedge (args x)) =
      ∑ i ∈ Fintype.piFinset (fun _ : Fin f => J), D i * F i x := by
    change (∏ i ∈ u, mask i) * ((basis _).repr (wedge (args x))) u = _
    rw [← repr_torus mask (wedge (args x)) u, torus, ExteriorAlgebra.map_apply_ιMulti]
    change H (fun l => diagGen mask (args x l)) = _
    simp_rw [hArg]
    rw [H.map_sum_finset]
    apply Finset.sum_congr rfl
    intro i _
    rw [H.map_smul_univ, smul_eq_mul, Finset.prod_mul_distrib]
    dsimp [D, F]
    ring
  have hpair (M : VectorMeasure Ω ℂ) [IsFiniteMeasure M.variation] :
      read (Q (nativeSuccessorPairedJetWord c L T a β dirs M)) =
        ∑ i ∈ Fintype.piFinset (fun _ : Fin f => J), D i *
          ∫ᵛ x, F i x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T M] := by
    let R := referenceUV_restoreCoefficient T M
    letI : IsFiniteMeasure R.variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T M)
    have hTest (i : Fin f → IRPair c L) : R.Integrable (F i) := by
      have hm : Measurable (F i) := by
        apply Finset.measurable_prod
        intro l _
        exact (show Continuous (φ l (i l)) by
          unfold φ referenceDensityTorusRawFourierPhase
          fun_prop).measurable.comp (measurable_pi_apply _)
      apply Integrable.of_bound hm.aestronglyMeasurable 1
      filter_upwards [] with x
      simp [F, φ, referenceDensityTorusRawFourierPhase, norm_prod,
        Complex.norm_exp, Complex.mul_re]
    obtain ⟨hm, K, hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read β
      (fun i => (dirs i).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ))
    have hJ : R.Integrable (fun x => read (wedge (args x))) := by
      have hp : Measurable (fun x : Ω => x ∘ Sum.inl) :=
        Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)
      exact Integrable.of_bound (hm.comp hp).aestronglyMeasurable K
        (Filter.Eventually.of_forall fun x => hK (x ∘ Sum.inl))
    have hRead (Y : Alg (irDim c L)) : read (Q Y) = W * read Y := by
      simpa only [read, Module.Basis.coord_apply, hQ, W] using repr_torus mask Y u
    rw [hRead]
    change W * (basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs M) = _
    rw [coord_nativeSuccessorPairedJetWord]
    change W * (∫ᵛ x, read (wedge (args x)) ∂[ContinuousLinearMap.mul ℝ ℂ; R]) = _
    rw [← referenceUV_pair_const_mul R _ hJ, show (fun x => W * read (wedge (args x))) = _ from funext hExpand,
      VectorMeasure.integral_finsetSum _ (fun i _ => (hTest i).const_mul (D i))]
    exact Finset.sum_congr rfl fun i _ => referenceUV_pair_const_mul R _ (hTest i) _
  rw [hpair V, hpair U]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (D i * ·) (hFourier i fun l =>
    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hi l)).2)

/-- The signed reconstruction preserves the native ordered word on
the outgoing mask, with its colour, derivative and source labels fixed. -/
theorem nativeJetF54Row_receivingWord
    {f m : ℕ} (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius G / 2 * L)] (a : ℂ)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let c := packet7InitialRadius G
    let T := c / 2 * L
    let e := nativeUVC3PositionEquiv (packet7C3Parameters G) (c/2) (packet7C3PositionScale_pos G)
    let k := (jetF54SamplingKernel G).kernel G.shell j
    let V := nativeJetReconstructRow (e ∘ rgIntegerDisplacement)
      (fun _ x z => k (e.symm x - rgIntegerDisplacement z)) U
    IsFiniteMeasure V.variation →
    let Q := nativeReceivingLowModeProjection c L j
    Q (nativeSuccessorPairedJetWord c L T a β dirs V) =
      Q (nativeSuccessorPairedJetWord c L T a β dirs U) := by
  intro c T e k V hV Q
  letI := hV
  apply nativeSuccessorPairedJetWord_mask_eq_of_receivingFourier c L T j a β dirs U V
  intro i hi
  simpa only [c, Equiv.symm_apply_apply] using
    nativeJetF54Row_receivingFourier G j L hL (fun l => irEquiv c L (i l)) hi
      (fun l => (β l).2) U hV

/-- The corrected sampler gives the same masked word while allowing the
smaller per-occurrence row bound used for the connected series. -/
theorem nativeJetSiteCorrectedSampler_receivingWord_of_row_le
    {f m : ℕ} (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius G / 2 * L)] (a : ℂ)
    (B : ℝ≥0) (hrow : ∀ x, (∑' z,
      ‖nativeJetSiteCorrectedSampler G j nativeJetFloorSite x z‖ₑ) ≤ B)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let c := packet7InitialRadius G
    let T := c / 2 * L
    let e := nativeUVC3PositionEquiv (packet7C3Parameters G) (c/2) (packet7C3PositionScale_pos G)
    let V := nativeJetReconstructRow (e ∘ rgIntegerDisplacement)
      (fun _ x z => nativeJetSiteCorrectedSampler G j nativeJetFloorSite (e.symm x) z) U
    IsFiniteMeasure V.variation →
    let Q := nativeReceivingLowModeProjection c L j
    Q (nativeSuccessorPairedJetWord c L T a β dirs V) =
      Q (nativeSuccessorPairedJetWord c L T a β dirs U) := by
  intro c T e V hV Q
  letI := hV
  apply nativeSuccessorPairedJetWord_mask_eq_of_receivingFourier c L T j a β dirs U V
  intro i hi
  simpa only [c, Equiv.symm_apply_apply] using
    nativeJetSiteCorrectedSampler_receivingFourier_of_row_le G j L hL B hrow
      (fun l => irEquiv c L (i l)) hi (fun l => (β l).2) U hV

end TiltedIsing.Impl.Reference.Packet7R1
