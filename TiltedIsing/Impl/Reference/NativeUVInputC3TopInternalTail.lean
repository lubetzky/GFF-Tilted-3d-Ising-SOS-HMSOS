-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSelectedPlane
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopSelectedL1
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem retainedWeight_le_full_of_long {J G : Type*} [PseudoMetricSpace G] [DecidableEq G]
    [Fintype J] {I : Type*} [Fintype I] (x : J → G) (keep : I → J) (i j : J)
    (R κ η : ℝ) (hR : R ≤ dist (x i) (x j)) (hκ : 0 ≤ κ) (hη : 0 ≤ η) :
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ (x ∘ keep)) ≤
      ENNReal.ofReal (Real.exp (-2*η*√R)) *
        ENNReal.ofReal (referenceUV_steinerTupleWeight (κ+η) x) := by
  let X := Finset.univ.image x
  let Y := Finset.univ.image (x ∘ keep)
  have hX : X.Nonempty := ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hSub : Y ⊆ X := by
    intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hℓ : √R ≤ referenceUV_steinerLength X :=
    (Real.sqrt_le_sqrt hR).trans (referenceUV_sqrt_dist_le_steinerLength
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (referenceUV_steinerWeight_mono κ hκ hX hSub).trans ?_
  change referenceUV_steinerWeight κ X ≤
    Real.exp (-2*η*√R) * referenceUV_steinerWeight (κ+η) X
  unfold referenceUV_steinerWeight
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hℓ hη]

private theorem has_far_site {m : ℕ} (x : Fin m → ℝ × ℝ) (L : ℝ)
    (hFar : ¬ ∀ i j, ‖x i-x j‖ ≤ L/4) :
    ∃ i, L/8 ≤ ‖x i‖ := by
  push Not at hFar
  obtain ⟨i,j,hij⟩ := hFar
  by_contra! h
  linarith only [h i, h j, hij, norm_sub_le (x i) (x j)]

/-- On the pinned central cell the unused spatial exponent pays for a
distant internal site, including when the retained positions are close. -/
theorem nativeUV_torusRetainedWeight_internalFar_le {m : ℕ} {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (κ η : ℝ) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (root : Fin m) (keep : I → Fin m) (x : Fin m → ℝ × ℝ)
    (hroot : x root = 0) (hcell : ∀ i, ‖x i‖ ≤ L/2)
    (hFar : ¬ ∀ i j, ‖x i-x j‖ ≤ L/4) :
    referenceUV_torusSteinerWeight L κ (x ∘ keep) ≤
      ENNReal.ofReal (Real.exp (-2*η*√(L/8))) * referenceUV_torusSteinerWeight L (κ+η) x := by
  classical
  obtain ⟨i, hi⟩ := has_far_site x L hFar
  let p (i : Fin m) := referenceUV_toSquareTorus L (x i)
  have h : L/8 ≤ dist (p i) (p root) := by
    dsimp only [p]
    rw [hroot, show referenceUV_toSquareTorus L (0 : ℝ × ℝ) = 0 by rfl, dist_zero_right,
      referencePlanar_norm_toSquareTorus L Fact.out (hcell i)]
    exact hi
  exact retainedWeight_le_full_of_long p keep i root (L/8) κ η h hκ hη

/-- The unwrapped plane term can pay the same tail factor on the whole
pinned plane while the readout is tested with the torus weight. -/
theorem nativeUV_planeRetainedWeight_internalFar_le {m : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (L : ℝ) [Fact (0 < L)] (κ η : ℝ) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (root : Fin m) (keep : I → Fin m) (x : Fin m → ℝ × ℝ)
    (hroot : x root = 0) (hFar : ¬ ∀ i j, ‖x i-x j‖ ≤ L/4) :
    referenceUV_torusSteinerWeight L κ (x ∘ keep) ≤
      ENNReal.ofReal (Real.exp (-2*η*√(L/8))) * referencePlanar_steinerWeight (κ+η) x := by
  classical
  obtain ⟨i, hi⟩ := has_far_site x L hFar
  have h : L/8 ≤ dist (x i) (x root) := by rw [hroot, dist_zero_right]; exact hi
  exact (referencePlanar_torusSteinerWeight_le_planar L κ hκ _).trans
    (retainedWeight_le_full_of_long x keep i root (L/8) κ η h hκ hη)

/-- In the pinned coefficient comparison the far part pays the reserve
against the full internal position set on each of the two carriers. -/
theorem nativeUVC3TopLiftedSelectedDensity_weighted_sub_far_le
    {r q f : ℕ} [Nonempty (Fin (r+q))] (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) (hwL : w ≤ L)
    (t : NativeUVC3TopDilation) (h M : ℕ) (κ η : ℝ)
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) :
    let keep := referenceUV_bareOutputSite s
    let μ := referencePlanar_barePinnedMeasure (keep j)
    let far : Set (ReferenceUVBarePositions r q) := {x | ¬ ∀ i k, ‖x i-x k‖ ≤ L/4}
    let T := nativeUVC3TopLiftedSelectedDensity t w L hL h M χ s j
    let P := nativeUVC3TopPlaneSelectedDensity t w h M χ s j
    (∫⁻ x in far, referenceUV_torusSteinerWeight L κ (x ∘ keep) * ‖P x-T x‖ₑ ∂μ) ≤
      ENNReal.ofReal (Real.exp (-2*η*√(L/8))) *
        ((∫⁻ x, referenceUV_torusSteinerWeight L (κ+η) x * ‖T x‖ₑ ∂μ) +
          (∫⁻ x, referencePlanar_steinerWeight (κ+η) x * ‖P x‖ₑ ∂μ)) := by
  classical
  intro keep μ far T P
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  have : Nonempty (Fin (2*r+q)) := ⟨keep j⟩
  let e := ENNReal.ofReal (Real.exp (-2*η*√(L/8)))
  let A (x : ReferenceUVBarePositions r q) := referenceUV_torusSteinerWeight L (κ+η) x * ‖T x‖ₑ
  let B (x : ReferenceUVBarePositions r q) := referencePlanar_steinerWeight (κ+η) x * ‖P x‖ₑ
  have hA : Measurable A := (referenceUV_torusSteinerWeight_measurable L (κ+η)).mul
    (liftedSelectedDensity_regular t w L hw hL hwL h M χ s j).1.enorm
  have hfar : MeasurableSet far := by
    have hClose : MeasurableSet
        (⋂ i : Fin (2*r+q), ⋂ k : Fin (2*r+q),
          {x : ReferenceUVBarePositions r q | ‖x i-x k‖ ≤ L/4}) :=
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
        measurableSet_le ((measurable_pi_apply i).sub (measurable_pi_apply k)).norm measurable_const
    have he : far = (⋂ i : Fin (2*r+q), ⋂ k : Fin (2*r+q),
        {x : ReferenceUVBarePositions r q | ‖x i-x k‖ ≤ L/4})ᶜ := by
      ext x
      simp only [far, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iInter]
    rw [he]
    exact hClose.compl
  have hroot : ∀ᵐ x ∂μ.restrict far, x (keep j) = 0 :=
    ae_mono Measure.restrict_le_self (referencePlanar_pinnedPi_ae_root (keep j))
  calc
    _ ≤ ∫⁻ x in far, e * A x + e * B x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hroot, ae_restrict_mem hfar] with x hr hx
      let W := referenceUV_torusSteinerWeight L κ (x ∘ keep)
      have hP : W * ‖P x‖ₑ ≤ e * B x :=
        (mul_le_mul' (nativeUV_planeRetainedWeight_internalFar_le L κ η hκ hη
          (keep j) keep x hr hx) le_rfl).trans_eq (mul_assoc _ _ _)
      have hT : W * ‖T x‖ₑ ≤ e * A x := by
        by_cases hcell : x ∈ referencePlanar_centralConfigs L (keep j)
        · have hc (i) : ‖x i‖ ≤ L/2 := by
            by_cases hi : i = keep j
            · rw [hi, hr, norm_zero]
              positivity
            · have hi' := hcell i (Set.mem_univ i)
              simpa only [ite_eq_right hi, mem_closedBall_zero_iff] using hi'
          exact (mul_le_mul' (nativeUV_torusRetainedWeight_internalFar_le L κ η hκ hη
            (keep j) keep x hr hc hx) le_rfl).trans_eq (mul_assoc _ _ _)
        · have hz : T x = 0 := Set.indicator_of_notMem hcell _
          simp [hz, A]
      change W * ‖P x-T x‖ₑ ≤ e * A x + e * B x
      refine (mul_le_mul' le_rfl enorm_sub_le).trans ?_
      rw [mul_add, add_comm (W * ‖P x‖ₑ)]
      exact add_le_add hT hP
    _ ≤ ∫⁻ x, e * A x + e * B x ∂μ :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      have hEA : Measurable (fun x => e*A x) := measurable_const.mul hA
      rw [lintegral_add_left hEA (fun x => e*B x), lintegral_const_mul _ hA,
        lintegral_const_mul' e B ENNReal.ofReal_ne_top, ← mul_add]

end TiltedIsing.Impl.Reference
