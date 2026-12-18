-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryIntegral
import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarLineIntegrable
import TiltedIsing.Impl.Reference.NativeUVInputC3SingleShellResidualWinding
import TiltedIsing.Impl.RG.ReferencePlanarHistoryLineProduct
import TiltedIsing.Impl.RG.ReferencePlanarCentralTreeChart
import all TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickIntegratedHistory
import Mathlib.MeasureTheory.Integral.Pi

/-! # Absolute integrability of the actual fixed unfolded native history -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- For each fixed incoming configuration, every planar selected line
is integrated once in an oriented tree coordinate. A bounded measurable
wrapped test leaves the mixed native history integrable. -/
theorem nativeUVC3MixedHistory_integrable_of_bounded
    {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hside : 1 ≤ L)
    (M h : ℕ) (hM : h+1 ≤ M) (root : Fin (b+1))
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B₀ : ℝ) (hB₀ : ∀ u, ‖F u‖ ≤ B₀)
    (out : (Fin n ⊕ Fin 0) → ℝ × ℝ) :
    let I := {i : Fin (b+1) // i ≠ root}
    let ex (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    let A z i := x i + ex z (a.blackVertex i)
    let B z i := y i + ex z (a.whiteVertex i)
    let own := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0
    let O z i := out i + ex z (own i)
    let R z := nativeUVC3ShellOccurrenceCovariance L hL (h+1 : ℕ) M χ ψ (A z) (B z)
    let P z := referenceUV_bandOccurrenceCovariance (fun ω u =>
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) ω) (-u)) χ ψ (A z) (B z)
    Integrable (fun z => nativeUVC3TestedMixedHistory a H.1.val H.2.val L j F (O z) (P z) (R z)) := by
  classical
  intro I ex A B own O R P
  let S := H.1.val
  let hist := H.2.val
  let k := jetKernelOneStepParentLineIndex S H.1.property root
  let ib := jetKernelOneStepHistoryBlackEmbedding hist
  let iw := jetKernelOneStepHistoryWhiteEmbedding hist
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (b+1)) => e.1.1) (fun e => e.1.2) S
  let hG := (wickSpanningTrees_isTree H.1.property).connected
  let p := renormalizedAnchorParent G hG root
  let r (i : Fin (b+1)) := G.dist i root
  let d (i : I) := x (ib (k i)) - y (iw (k i))
  let fwd (i : I) := decide (a.blackVertex (ib (k i)) = i.val)
  let D (z : I → ℝ × ℝ) (i : I) := if fwd i then z i + (d i - ex z (p i))
    else ex z (p i) + (d i - z i)
  let K (i l : Fin q) (w : ℝ × ℝ) := if χ i = ψ l then
    -shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) (χ i)) (-w) else 0
  let Φ (i : I) := K (ib (k i)) (iw (k i))
  have hΦ (i : I) : Continuous (Φ i) ∧ Integrable (Φ i) := by
    unfold Φ K
    split
    · have he := nativeUVC3PlanarLine_continuous_integrable (h+1 : ℕ) (χ (ib (k i)))
      exact ⟨he.1.neg, he.2.neg⟩
    · exact ⟨continuous_const, integrable_zero _ _ _⟩
  have hline (z : I → ℝ × ℝ) : contractionCovarianceProduct (P z) hist =
      ∏ i : I, Φ i (D z i) := by
    let u : Fin (q+q+n) → ℝ × ℝ := Fin.addCases (Fin.addCases x y) (fun _ => 0)
    have hz (i : I) : ex z i.val = z i := by simp [ex, i.property]
    have hP : P z = fun i l => K i l (A z i - B z l) := by
      ext i l
      simp only [P, referenceUV_bandOccurrenceCovariance, Matrix.of_apply, K]
    rw [hP]
    simpa only [u, Fin.addCases_left, Fin.addCases_right, A, B, Φ, D, fwd, decide_eq_true_eq, d, hz,
      k, ib, iw, S, hist, G, p, hG] using
      referencePlanar_historyLine_covarianceProduct a H root u (ex z) K
  letI : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
    constructor
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq
  have hr (i : Fin (b+1)) (hi : i ≠ root) : r root < r i := by
    unfold r
    rw [SimpleGraph.dist_self]
    exact hG.pos_dist_of_ne hi
  have hD : MeasurePreserving D (volume : Measure (I → ℝ × ℝ)) volume := by
    rw [volume_pi]
    exact referencePlanar_measurePreserving_orientedTreeCoordinates volume root 0 r hr p
      (renormalizedAnchorParent_decreases G hG root) d fwd
  have hlines : Integrable (fun z => contractionCovarianceProduct (P z) hist) := by
    simp_rw [hline]
    have hf : Integrable (fun z : I → ℝ × ℝ => ∏ i, Φ i (z i)) := by
      rw [volume_pi]
      exact Integrable.fintype_prod (fun i => (hΦ i).2)
    exact hD.integrable_comp_of_integrable hf
  let Resid (z : I → ℝ × ℝ) :=
    ∫ s in Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex (R z) s hist).det
  obtain ⟨_, _, _, _, hres⟩ := nativeUVC3SingleShellResidualIntegral_sub_plane_le
  let cap : ℝ := (2700 * (2 : ℝ)^(h+1))^(q-S.toList.length)
  have hcap (z : I → ℝ × ℝ) : ‖Resid z‖ ≤ cap := by
    have he : R z = nativeUVC3OccurrenceCovarianceOn L hL h ((h+1 : ℕ) : ℤ) M χ ψ (A z) (B z) := by
      unfold R
      rw [nativeUVC3ShellOccurrenceCovariance_eq_pullback,
        nativeUVC3OccurrenceCovarianceOn_eq_pullback, show ((h+1 : ℕ) : ℤ)-1 = (h : ℤ) by omega]
    unfold Resid
    rw [he]
    exact (hres L hL hside h M hM S a.blackVertex a.whiteVertex H.1.property hist χ ψ (A z) (B z)).1
  have hR (i l : Fin q) : Continuous (fun z => R z i l) := by
    simp only [R, nativeUVC3ShellOccurrenceCovariance, Matrix.of_apply]
    split
    · unfold nativeUVC3FiniteShellKernel referenceDensityTorusRawFourierPhase A B
      have hx (v : Fin (b+1)) : Continuous (fun z => ex z v) := by
        unfold ex
        split
        · exact continuous_apply _
        · exact continuous_const
      fun_prop
    · exact continuous_const
  have hResid : Continuous Resid := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply (wickResidual_continuous H.1.property a.blackVertex a.whiteVertex hist _ _ ?_ continuous_snd).matrix_det
    exact continuous_matrix (fun i k => (hR i k).comp continuous_fst)
  let T z := referenceUV_liftSign (referenceUV_wrapImages L j (O z)) *
    F (referenceUV_wrapReanchor L j (O z))
  have hO : Measurable O := Measurable.of_eval fun i => by
    unfold O ex
    split
    · exact measurable_const.add (measurable_pi_apply _)
    · exact measurable_const
  have hT : Measurable T :=
    ((measurable_of_countable referenceUV_liftSign).comp ((referenceUV_wrapImages_measurable L j).comp hO)).mul
      (hF.comp ((referenceUV_wrapReanchor_measurable L j).comp hO))
  have hTb (z : I → ℝ × ℝ) : ‖T z‖ ≤ B₀ := by
    have hs : ‖referenceUV_liftSign (referenceUV_wrapImages L j (O z))‖ = 1 := by
      unfold referenceUV_liftSign
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ => by unfold referenceDensityTorusImageSign; split_ifs <;> simp
    simpa only [T, norm_mul, hs, one_mul] using hB₀ (referenceUV_wrapReanchor L j (O z))
  change Integrable (fun z => T z * (contractionCovarianceProduct (P z) hist * Resid z))
  have hm : Integrable (fun z => contractionCovarianceProduct (P z) hist * Resid z) :=
    hlines.mul_bdd hResid.aestronglyMeasurable (.of_forall hcap)
  simpa only [mul_comm (T _)] using hm.mul_bdd hT.aestronglyMeasurable (.of_forall hTb)

/-- Exact unfolding of an actual native history against a bounded measurable
wrapped test at a nonnegative lower scale. -/
theorem nativeUVC3MixedHistory_integral_of_bounded
    {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (ha : ∀ v, Even (a.words v).length) (hn : Even n)
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hside : 1 ≤ L)
    (M h : ℕ) (hM : h+1 ≤ M) (root : Fin (b+1))
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B₀ : ℝ) (hB₀ : ∀ u, ‖F u‖ ≤ B₀)
    (out : (Fin n ⊕ Fin 0) → ℝ × ℝ) :
    let I := {i : Fin (b+1) // i ≠ root}
    let ex (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    let A z i := x i + ex z (a.blackVertex i)
    let B z i := y i + ex z (a.whiteVertex i)
    let own := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0
    let O z i := out i + ex z (own i)
    let R z := nativeUVC3ShellOccurrenceCovariance L hL (h+1 : ℕ) M χ ψ (A z) (B z)
    let P z := referenceUV_bandOccurrenceCovariance (fun ω u =>
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) ω) (-u)) χ ψ (A z) (B z)
    let G z := nativeUVC3TestedMixedHistory a H.1.val H.2.val L j F (O z) (P z) (R z)
    let T z := nativeUVC3TestedMixedHistory a H.1.val H.2.val L j F (O z) (R z) (R z)
    (∫ z : I → ReferenceUVSquareTorus L, T (fun i => referenceUV_squareCellLift L (z i))
      ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L)))) =
      ∫ z, G z := by
  classical
  have ht : ContractionHistoryCompatible H.1.val.toList a.blackVertex a.whiteVertex H.2.val :=
    (Finset.mem_filter.mp H.2.property).2
  exact nativeUVC3MixedHistory_integral_of_integrable a ha hn H.1.val H.1.property H.2.val ht
    L hL M (h+1 : ℕ) (by omega) root χ ψ x y j F out
    (nativeUVC3MixedHistory_integrable_of_bounded a H L hL hside M h hM root χ ψ x y j F hF B₀ hB₀ out)

end TiltedIsing.Impl.Reference
