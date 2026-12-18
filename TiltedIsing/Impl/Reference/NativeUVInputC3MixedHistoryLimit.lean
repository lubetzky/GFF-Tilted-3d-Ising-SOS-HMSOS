-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryIntegrability
import TiltedIsing.Impl.RG.ReferencePlanarTestedIncrementLimit
import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarLineIntegrable
import TiltedIsing.Impl.Reference.NativeUVInputC3SingleShellResidualWinding
import TiltedIsing.Impl.RG.ReferencePlanarHistoryLineProduct
import TiltedIsing.Impl.RG.ReferencePlanarCentralTreeChart
import all TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickIntegratedHistory
import Mathlib.MeasureTheory.Integral.Pi

/-! # The fixed-history planar limit for the native UV shell -/

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The planar selected lines have an integrable product in the rooted
translation coordinates, for any fixed offsets of the incoming positions. -/
private theorem nativeUVC3PlanarSelectedLines_integrable
    {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (h : ℕ) (root : Fin (b+1)) (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    let I := {i : Fin (b+1) // i ≠ root}
    let ex (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    let A z i := x i + ex z (a.blackVertex i)
    let B z i := y i + ex z (a.whiteVertex i)
    let P z := referenceUV_bandOccurrenceCovariance (fun ω u =>
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) ω) (-u)) χ ψ (A z) (B z)
    Integrable (fun z => contractionCovarianceProduct (P z) H.2.val) := by
  classical
  intro I ex A B P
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
  change Integrable (fun z => contractionCovarianceProduct (P z) hist)
  simp_rw [hline]
  have hf : Integrable (fun z : I → ℝ × ℝ => ∏ i, Φ i (z i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun i => (hΦ i).2)
  exact hD.integrable_comp_of_integrable hf

/-- The fully planar tested history is integrable with the same selected
lines and residual Gram bound as the unfolded torus history. -/
theorem nativeUVC3PlanarMixedHistory_integrable_of_bounded
    {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L : ℝ) [Fact (0 < L)] (h : ℕ) (root : Fin (b+1))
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
    let P z := referenceUV_bandOccurrenceCovariance (fun ω u =>
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) ω) (-u)) χ ψ (A z) (B z)
    Integrable (fun z => nativeUVC3TestedMixedHistory a H.1.val H.2.val L j F (O z) (P z) (P z)) := by
  classical
  intro I ex A B own O P
  let S := H.1.val
  let hist := H.2.val
  have hlines : Integrable (fun z => contractionCovarianceProduct (P z) hist) :=
    nativeUVC3PlanarSelectedLines_integrable a H h root χ ψ x y
  let Resid (z : I → ℝ × ℝ) :=
    ∫ s in Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex (P z) s hist).det
  obtain ⟨_, _, _, _, hres⟩ := nativeUVC3SingleShellResidualIntegral_sub_plane_le
  let cap : ℝ := (2700 * (2 : ℝ)^(h+1))^(q-S.toList.length)
  have hcap (z : I → ℝ × ℝ) : ‖Resid z‖ ≤ cap :=
    (hres 1 zero_lt_one le_rfl h (h+1) le_rfl S a.blackVertex a.whiteVertex
      H.1.property hist χ ψ (A z) (B z)).2.1
  have hR (i l : Fin q) : Continuous (fun z => P z i l) := by
    simp only [P, referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
    split
    · have hx (v : Fin (b+1)) : Continuous (fun z => ex z v) := by
        unfold ex
        split
        · exact continuous_apply _
        · exact continuous_const
      exact (nativeUVC3PlanarLine_continuous_integrable (h+1 : ℕ) (χ i)).1.neg.comp
        ((continuous_const.add (hx _)).sub (continuous_const.add (hx _)))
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

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed cutoff, an unfolded history with a growing residual torus
and a fixed wrapped output test tends to the fully planar history.
The selected-line product gives an integrable bound independent of side. -/
theorem nativeUVC3MixedHistory_doubleWrap_tendsto_plane
    {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L₀ : ℝ) [Fact (0 < L₀)]
    (L : ℕ → ℝ) (hside : ∀ k, 1 ≤ L k) (hL : Tendsto L atTop atTop)
    (M h : ℕ) (hM : h+1 ≤ M) (root : Fin (b+1))
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B₀ : ℝ) (hB₀ : ∀ u, ‖F u‖ ≤ B₀)
    (out : (Fin n ⊕ Fin 0) → ℝ × ℝ) :
    let hpos (k : ℕ) := zero_lt_one.trans_le (hside k)
    letI (k : ℕ) : Fact (0 < L k) := ⟨hpos k⟩
    let I := {i : Fin (b+1) // i ≠ root}
    let ex (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    let A z i := x i + ex z (a.blackVertex i)
    let B z i := y i + ex z (a.whiteVertex i)
    let own := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0
    let O z i := out i + ex z (own i)
    let R k z := nativeUVC3ShellOccurrenceCovariance (L k) (hpos k) (h+1 : ℕ) M χ ψ (A z) (B z)
    let P z := referenceUV_bandOccurrenceCovariance (fun ω u =>
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) ω) (-u)) χ ψ (A z) (B z)
    let G u := referenceUV_liftSign (referenceUV_wrapImages L₀ j u) * F (referenceUV_wrapReanchor L₀ j u)
    Tendsto (fun k => ∫ z,
        nativeUVC3TestedMixedHistory a H.1.val H.2.val (L k) j G (O z) (P z) (R k z))
      atTop (𝓝 (∫ z, nativeUVC3TestedMixedHistory a H.1.val H.2.val L₀ j F (O z) (P z) (P z))) := by
  classical
  intro hpos I ex A B own O R P G
  letI (k : ℕ) : Fact (0 < L k) := ⟨hpos k⟩
  let S := H.1.val
  let hist := H.2.val
  let line z := contractionCovarianceProduct (P z) hist
  let cap : ℝ := (2700 * (2 : ℝ)^(h+1))^(q-S.toList.length)
  let J (D : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
    ∫ s in Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex D s hist).det
  let W (k : ℕ) (z : I → ℝ × ℝ) :=
    referenceUV_liftSign (referenceUV_wrapImages (L k) j (O z)) *
      G (referenceUV_wrapReanchor (L k) j (O z))
  have hline : Integrable line :=
    nativeUVC3PlanarSelectedLines_integrable a H h root χ ψ x y
  have hsign (u : Fin n ⊕ Fin 0 → ℤ × ℤ) : ‖referenceUV_liftSign u‖ = 1 := by
    simpa only [toReal_enorm, ENNReal.toReal_one] using congrArg ENNReal.toReal
      (referenceUV_liftSign_enorm u)
  have hG : Measurable G :=
    ((measurable_of_countable referenceUV_liftSign).comp (referenceUV_wrapImages_measurable L₀ j)).mul
      (hF.comp (referenceUV_wrapReanchor_measurable L₀ j))
  have hGb (u) : ‖G u‖ ≤ B₀ := by
    rw [show ‖G u‖ = ‖F (referenceUV_wrapReanchor L₀ j u)‖ by simp only [G, norm_mul, hsign, one_mul]]
    exact hB₀ _
  have hW (k z) : ‖W k z‖ ≤ B₀ := by
    simpa only [W, norm_mul, hsign, one_mul] using hGb (referenceUV_wrapReanchor (L k) j (O z))
  have hR (k z) : R k z = nativeUVC3OccurrenceCovarianceOn (L k) (hpos k)
      h ((h+1 : ℕ) : ℤ) M χ ψ (A z) (B z) := by
    unfold R
    rw [nativeUVC3ShellOccurrenceCovariance_eq_pullback, nativeUVC3OccurrenceCovarianceOn_eq_pullback,
      show ((h+1 : ℕ) : ℤ)-1 = (h : ℤ) by omega]
  obtain ⟨_, _, _, _, hres⟩ := nativeUVC3SingleShellResidualIntegral_sub_plane_le
  have hcap (k z) : ‖J (R k z)‖ ≤ cap := by
    rw [hR]
    exact (hres (L k) (hpos k) (hside k) h M hM S a.blackVertex a.whiteVertex
      H.1.property hist χ ψ (A z) (B z)).1
  change Tendsto (fun k => ∫ z, W k z * (line z * J (R k z))) atTop
    (𝓝 (∫ z, G (O z) * (line z * J (P z))))
  refine tendsto_integral_of_dominated_convergence (fun z => (B₀ * cap) * ‖line z‖) ?_
    (hline.norm.const_mul _) ?_ ?_
  · intro k
    exact (nativeUVC3MixedHistory_integrable_of_bounded a H (L k) (hpos k) (hside k)
      M h hM root χ ψ x y j G hG B₀ hGb out).aestronglyMeasurable
  · intro k
    filter_upwards with z
    simp only [norm_mul]
    calc
      _ ≤ B₀ * (‖line z‖ * cap) :=
        mul_le_mul (hW k z) (mul_le_mul_of_nonneg_left (hcap k z) (norm_nonneg _))
          (by positivity) ((norm_nonneg _).trans (hW k z))
      _ = _ := by ring
  · filter_upwards with z
    have hw : Tendsto (fun k => W k z) atTop (𝓝 (G (O z))) :=
      tendsto_const_nhds.congr'
        ((referencePlanar_doubleWrapTest_eventually_eq L₀ L hL j F (O z)).mono fun k hk => hk.symm)
    let l (k : ℕ) : {s : ℝ // 1 ≤ s} := ⟨L k, hside k⟩
    have hl : Tendsto l atTop atTop :=
      tendsto_atTop.mpr fun v => hL.eventually_ge_atTop v.val
    have H₀ := nativeUVC3SingleShellResidualIntegral_tendsto_plane h M hM S a.blackVertex a.whiteVertex
      H.1.property hist χ ψ (A z) (B z)
    change Tendsto (fun v : {s : ℝ // 1 ≤ s} =>
      J (nativeUVC3OccurrenceCovarianceOn v.val (zero_lt_one.trans_le v.property)
        h ((h+1 : ℕ) : ℤ) M χ ψ (A z) (B z))) atTop (𝓝 (J (P z))) at H₀
    have hj : Tendsto (fun k => J (R k z)) atTop (𝓝 (J (P z))) := by
      refine (H₀.comp hl).congr' (.of_forall fun k => ?_)
      exact congrArg J (hR k z).symm
    exact hw.mul (tendsto_const_nhds.mul hj)

end TiltedIsing.Impl.Reference
