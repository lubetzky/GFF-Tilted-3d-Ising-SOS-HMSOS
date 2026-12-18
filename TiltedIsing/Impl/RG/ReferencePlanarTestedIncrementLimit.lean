-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarShellIncrementLimit
public import TiltedIsing.Impl.RG.ReferenceUVTorusProductFourierPairing
public import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import TiltedIsing.Impl.RG.ReferencePlanarTestedHistoryTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Testing the planar shell-increment limit on a fixed torus chart -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- A bounded measurable test on a fixed signed chart is continuous in
total variation. The period used for the test is fixed independently
of the growing tori in the coefficient sequence. -/
theorem referencePlanar_wrappedPair_tendsto_of_variation
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (j : Fin f ⊕ Fin q)
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B)
    (T : ℕ → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (P : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure P.variation]
    (hvar : Tendsto (fun k => (P - T k).variation univ) atTop (𝓝 0)) :
    let mul := ContinuousLinearMap.mul ℝ ℂ
    Tendsto (fun k => ∫ᵛ x, F x ∂[mul; referenceUV_wrappedCoefficientReanchor L j (T k)])
      atTop (𝓝 (∫ᵛ x, F x ∂[mul; referenceUV_wrappedCoefficientReanchor L j P])) := by
  classical
  intro mul
  let X := (Fin f ⊕ Fin q) → ℝ × ℝ
  let G : X → ℂ := (referenceUV_positiveWrap L j).piecewise
    (F ∘ referenceUV_wrapReanchor L j) (-(F ∘ referenceUV_wrapReanchor L j))
  have hp := hF.comp (referenceUV_wrapReanchor_measurable L j)
  have hG : Measurable G := hp.piecewise (referenceUV_positiveWrap_measurable L j) hp.neg
  have hGb (x : X) : ‖G x‖ ≤ B := by
    dsimp only [G]
    by_cases hx : x ∈ referenceUV_positiveWrap L j
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      exact hB _
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      change ‖-F (referenceUV_wrapReanchor L j x)‖ ≤ B
      rw [norm_neg]
      exact hB _
  have hInt (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] : μ.Integrable G :=
    Integrable.of_bound hG.aestronglyMeasurable B (Filter.Eventually.of_forall hGb)
  have hm : ‖mul‖ₑ ≤ 1 := by
    simpa only [← ofReal_norm, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  have hlim : Tendsto (fun k => ENNReal.ofReal B * (P - T k).variation univ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B)
      hvar (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hvar.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top))] with k hk
  have hf : IsFiniteMeasure (P - T k).variation := ⟨hk⟩
  have hTk : IsFiniteMeasure (T k).variation := by
    rw [show T k = P - (P - T k) by abel]
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  rw [referenceUV_wrappedCoefficientReanchor_complexPair L j (T k) F hF B hB,
    referenceUV_wrappedCoefficientReanchor_complexPair L j P F hF B hB,
    enorm_sub_rev, ← VectorMeasure.integral_sub_vectorMeasure (hInt P) (hInt (T k))]
  calc
    _ ≤ ‖mul‖ₑ * ∫⁻ x, ‖G x‖ₑ ∂(P - T k).variation :=
      VectorMeasure.enorm_integral_le_lintegral_enorm
    _ ≤ ∫⁻ x, ‖G x‖ₑ ∂(P - T k).variation := mul_le_of_le_one_left' hm
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal B ∂(P - T k).variation := lintegral_mono fun x => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hGb x)
    _ = _ := by rw [lintegral_const]

/-- The grouped shell contractions on growing square tori converge
against the signed output test of any fixed square torus. -/
theorem referencePlanar_widthShellIncrement_wrappedPair_tendsto
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d)))
    (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q)
    (L₀ : ℝ) [Fact (0 < L₀)]
    (F : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    let T (k : ℕ) :=
      let side := referencePlanar_side k / w
      let hs := div_pos (referencePlanar_side_pos k) hw
      let L := w * side
      let hL := mul_pos hw hs
      letI : Fact (0 < L) := ⟨hL⟩
      let v := referencePlanar_widthTorusPotential side w hs hw
      (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n 1 v χ u α j -
        referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n 1 v χ u α j) +
        referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u α j
    let P := referencePlanar_widthCoefficient (r := r) w χ α (h-1) (1+n) j -
      referencePlanar_widthCoefficient (r := r) w χ α h n j
    let mul := ContinuousLinearMap.mul ℝ ℂ
    Tendsto (fun k => ∫ᵛ x, F x ∂[mul; referenceUV_wrappedCoefficientReanchor L₀ j (T k)])
      atTop (𝓝 (∫ᵛ x, F x ∂[mul; referenceUV_wrappedCoefficientReanchor L₀ j P])) := by
  intro T P mul
  have hfinite (l : ℤ) (p : ℕ) (hl : l + (p : ℤ) ≤ M) :
      IsFiniteMeasure (referencePlanar_widthCoefficient (r := r) w χ α l p j).variation := by
    let Q := referencePlanar_widthCoefficient (r := r) w χ α l p j
    let W (k : ℕ) := referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
      (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
      (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
        (div_pos (referencePlanar_side_pos k) hw) hw) χ α M l p j
    have hlim : Tendsto (fun k => (Q - W k).variation univ) atTop (𝓝 0) :=
      referencePlanar_widthCoefficient_tendsto (r := r) w hw M l p hl χ α j
    obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top))).exists
    have : IsFiniteMeasure (Q - W k).variation := ⟨hk⟩
    have : IsFiniteMeasure (W k).variation := referenceUV_torusCoefficient_finiteVariation _ _ _ χ α M l p j
    change IsFiniteMeasure Q.variation
    rw [show Q = (Q - W k) + W k from (sub_add_cancel Q (W k)).symm]
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  have : IsFiniteMeasure (referencePlanar_widthCoefficient (r := r) w χ α (h-1) (1+n) j).variation :=
    hfinite _ _ (by omega)
  have : IsFiniteMeasure (referencePlanar_widthCoefficient (r := r) w χ α h n j).variation := hfinite _ _ hM
  have : IsFiniteMeasure P.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  exact referencePlanar_wrappedPair_tendsto_of_variation L₀ j F hF B hB T P
    (referencePlanar_widthShellIncrement_contractions_tendsto (r := r) w hw M h n hM χ u α j)

/-- If every relative position is strictly inside the large torus cell,
the canonical lift agrees with the planar pin and all image indices vanish. -/
theorem referencePlanar_wrapReanchor_eq_of_close
    {I : Type*} (L : ℝ) [hL : Fact (0 < L)] (j : I) (x : I → ℝ × ℝ)
    (hx : ∀ i, ‖x i - x j‖ ≤ L/4) :
    referenceUV_wrapReanchor L j x = referenceUV_reanchor j x ∧
      referenceUV_wrapImages L j x = 0 := by
  have hc (t : ℝ) (ht : |t| ≤ L/4) : referenceUV_circleCellLift L (t : AddCircle L) = t := by
    have hmem : t ∈ Set.Ioc (-L/2) (-L/2+L) := by
      obtain ⟨hl, hr⟩ := abs_le.mp ht
      exact ⟨by linarith [hL.out], by linarith [hL.out]⟩
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := L) hmem)
  have hw : referenceUV_wrapReanchor L j x = referenceUV_reanchor j x := by
    funext i
    let y := x i - x j
    have h₁ : |y.1| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le y
    have h₂ : |y.2| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le y
    exact Prod.ext (hc y.1 (h₁.trans (hx i))) (hc y.2 (h₂.trans (hx i)))
  refine ⟨hw, ?_⟩
  funext i
  simp [referenceUV_wrapImages, hw, referenceUV_liftImageIndex, referenceUV_reanchor]

/-- The fixed-period signed output test can be applied after the growing
central chart without changing its value, eventually at each fixed
configuration. The equality holds for arbitrary tests, including ones
discontinuous at the boundary of the fixed chart. -/
theorem referencePlanar_doubleWrapTest_eventually_eq
    {f q : ℕ} (L₀ : ℝ) [Fact (0 < L₀)]
    (L : ℕ → ℝ) [∀ k, Fact (0 < L k)] (hL : Tendsto L atTop atTop)
    (j : Fin f ⊕ Fin q) (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ)
    (x : (Fin f ⊕ Fin q) → ℝ × ℝ) :
    let G (y : (Fin f ⊕ Fin q) → ℝ × ℝ) :=
      referenceUV_liftSign (referenceUV_wrapImages L₀ j y) * F (referenceUV_wrapReanchor L₀ j y)
    ∀ᶠ k in atTop,
      referenceUV_liftSign (referenceUV_wrapImages (L k) j x) *
        G (referenceUV_wrapReanchor (L k) j x) = G x := by
  intro G
  have hd (i : Fin f ⊕ Fin q) : ‖x i - x j‖ ≤ Metric.diam (Set.range x) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (Set.finite_range x).isBounded
      (Set.mem_range_self i) (Set.mem_range_self j)
  filter_upwards [hL.eventually_ge_atTop (4 * Metric.diam (Set.range x))] with k hk
  have hclose (i : Fin f ⊕ Fin q) : ‖x i - x j‖ ≤ L k / 4 :=
    (hd i).trans (by linarith)
  obtain ⟨hw, hi⟩ := referencePlanar_wrapReanchor_eq_of_close (L k) j x hclose
  have hre : referenceUV_wrapReanchor L₀ j (referenceUV_reanchor j x) =
      referenceUV_wrapReanchor L₀ j x := by
    funext i
    simp only [referenceUV_wrapReanchor, Function.comp_apply, referenceUV_relativeTorusPositions,
      referenceUV_reanchor, sub_self, sub_zero]
  have him : referenceUV_wrapImages L₀ j (referenceUV_reanchor j x) =
      referenceUV_wrapImages L₀ j x := by
    funext i
    simp only [referenceUV_wrapImages, hre, referenceUV_reanchor, sub_self, sub_zero]
  rw [hw, hi]
  change _ * (referenceUV_liftSign _ * F _) = referenceUV_liftSign _ * F _
  rw [hre, him]
  simp [referenceUV_liftSign, referenceDensityTorusImageSign]

/-- Nested signed charts converge inside an integral against an
integrable fixed density. In the planar BBF comparison the density
is the whole-plane shell history on the pinned translation chart. -/
theorem referencePlanar_doubleWrapTest_integral_tendsto
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {f q : ℕ} (L₀ : ℝ) [Fact (0 < L₀)]
    (L : ℕ → ℝ) [∀ k, Fact (0 < L k)] (hL : Tendsto L atTop atTop)
    (j : Fin f ⊕ Fin q)
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B)
    (pos : Y → (Fin f ⊕ Fin q) → ℝ × ℝ) (hp : Measurable pos)
    (D : Y → ℂ) (hD : Integrable D μ) :
    let G (y : (Fin f ⊕ Fin q) → ℝ × ℝ) :=
      referenceUV_liftSign (referenceUV_wrapImages L₀ j y) * F (referenceUV_wrapReanchor L₀ j y)
    Tendsto (fun k => ∫ y, (referenceUV_liftSign (referenceUV_wrapImages (L k) j (pos y)) *
      G (referenceUV_wrapReanchor (L k) j (pos y))) * D y ∂μ)
      atTop (𝓝 (∫ y, G (pos y) * D y ∂μ)) := by
  intro G
  have hsign (A : Fin f ⊕ Fin q → ℤ × ℤ) : ‖referenceUV_liftSign A‖ = 1 := by
    simpa only [toReal_enorm, ENNReal.toReal_one] using congrArg ENNReal.toReal
      (referenceUV_liftSign_enorm A)
  have hsm (l : ℝ) [Fact (0 < l)] :
      Measurable (fun x => referenceUV_liftSign (referenceUV_wrapImages l j x)) :=
    (measurable_of_countable referenceUV_liftSign).comp (referenceUV_wrapImages_measurable l j)
  have hG : Measurable G := (hsm L₀).mul (hF.comp (referenceUV_wrapReanchor_measurable L₀ j))
  have hGb (x : (Fin f ⊕ Fin q) → ℝ × ℝ) : ‖G x‖ ≤ B := by
    dsimp only [G]
    rw [norm_mul, hsign, one_mul]
    exact hB _
  refine tendsto_integral_of_dominated_convergence (fun y => B * ‖D y‖) ?_
    (hD.norm.const_mul B) ?_ ?_
  · intro k
    exact (((hsm (L k)).comp hp).mul
      (hG.comp ((referenceUV_wrapReanchor_measurable (L k) j).comp hp))).aestronglyMeasurable.mul
        hD.aestronglyMeasurable
  · intro k
    filter_upwards with y
    rw [norm_mul, norm_mul, hsign, one_mul]
    exact mul_le_mul_of_nonneg_right (hGb _) (norm_nonneg _)
  · filter_upwards with y
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [referencePlanar_doubleWrapTest_eventually_eq L₀ L hL j F (pos y)] with k hk
    exact (congrArg (· * D y) hk).symm

open Grassmann in
/-- The actual planar translation integral of a placed shell history
converges from the twice-wrapped test to the fixed output test. The
density stays fixed, including the residual determinant. -/
theorem referencePlanar_planarHistoryTest_doubleWrap_tendsto
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (_hOwner : ∀ i, a.owner i = (pick i).1)
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (L₀ : ℝ) [Fact (0 < L₀)] (L : ℕ → ℝ) [∀ k, Fact (0 < L k)]
    (hL : Tendsto L atTop atTop)
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B)
    (pos : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (root : Fin (r+1)) :
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    let shifted (z : I → ℝ × ℝ) (i : Fin (r+1)) (j : Fin (f i) ⊕ Fin (g i)) :=
      pos i j + Z z i
    let η := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    let G y := referenceUV_liftSign (referenceUV_wrapImages L₀ j y) * F (referenceUV_wrapReanchor L₀ j y)
    Tendsto (fun k => ∫ z, referencePlanar_planarHistoryTest a e u H.1.val H.2.val (L k)
      h χ ψ f g pick src j G (shifted z) ∂η) atTop
      (𝓝 (∫ z, referencePlanar_planarHistoryTest a e u H.1.val H.2.val L₀ h χ ψ f g pick src j F
        (shifted z) ∂η)) := by
  classical
  intro I Z shifted η G
  let v (k : Fin (q+q+n)) := pos (pick k).1 (.inl (pick k).2)
  let field (z : I → ℝ × ℝ) (k : Fin (q+q+n)) := v k + Z z (pick k).1
  let o (z : I → ℝ × ℝ) :=
    Sum.elim (fun i : Fin n => field z (Fin.natAdd (q+q) i))
      (fun i => pos (src i).1 (.inr (src i).2) + Z z (src i).1)
  let P (z : I → ℝ × ℝ) : Matrix (Fin q) (Fin q) ℂ := fun i l => if χ i = ψ l then
    -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
      (-(field z (Fin.castAdd n (Fin.castAdd q i)) - field z (Fin.castAdd n (Fin.natAdd q l)))) else 0
  let D (z : I → ℝ × ℝ) := referenceUV_markedDensity a id id e (P z) u H.1.val H.2.val
  have hZm (i : Fin (r+1)) : Measurable (fun z : I → ℝ × ℝ => Z z i) := by
    by_cases hi : i ≠ root
    · simpa only [Z, dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : I))
    · simp only [Z, dite_eq_right hi]
      exact measurable_const
  have ho : Measurable o := Measurable.of_eval fun i => by
    cases i with
    | inl i =>
        change Measurable (fun z : I → ℝ × ℝ =>
          v (Fin.natAdd (q+q) i) + Z z (pick (Fin.natAdd (q+q) i)).1)
        exact measurable_const.add (hZm _)
    | inr i =>
        change Measurable (fun z : I → ℝ × ℝ => pos (src i).1 (.inr (src i).2) + Z z (src i).1)
        exact measurable_const.add (hZm _)
  obtain ⟨_, _, _, κ, _, _, _, hκ, hTail⟩ :=
    referencePlanar_testedShellHistory_integrable_tailMass_of_weight
  have hTailI := hTail h 0 1 le_rfl hκ.le a H e u χ ψ v root 0 (fun _ => 1)
    measurable_const 1 zero_le_one
  have hD : Integrable D η := by
    have hi := (hTailI (fun z => by
      simp only [norm_one, one_mul]
      calc
        (1 : ℝ) = ∏ _ : I, (1 : ℝ) := by simp
        _ ≤ _ := by
          apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          intro i _
          simp only [referenceUV_steinerEdgeWeight, mul_zero, zero_mul, Real.exp_zero, mul_one]
          exact one_le_pow₀ (le_add_of_nonneg_right dist_nonneg))).1
    simp only [one_mul, GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex,
      _hOwner] at hi
    exact hi
  exact referencePlanar_doubleWrapTest_integral_tendsto η L₀ L hL j F hF B hB o ho D hD

end TiltedIsing.Impl.RG
