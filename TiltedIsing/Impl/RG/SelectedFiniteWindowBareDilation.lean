-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPinnedDilation
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedWidthScalar

/-! # Dilation of the Gaussian-weighted finite-window pinned measure -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference

/-- The Gaussian-weighted pinned measure of the window at width one maps
to the actual canonical pinned measure at width `s`. Each bare potential
insertion contributes the inverse of one of the Haar Jacobian factors. -/
theorem finiteWindow_barePinnedMeasure_map_smul {r q : ℕ} (L s : ℝ)
    (hL : 1 ≤ L) (hs : 0 < s) (hR : 1 ≤ s*L) (a : Fin (2*r+q)) :
    let hL₀ : 0 < L := zero_lt_one.trans_le hL
    (referenceUV_barePinnedMeasure L (referenceUV_gaussianTorusPotential L) a).map
      (MeasurableEquiv.smul₀ s hs.ne') =
      ((s ^ 2) ^ r * (s⁻¹ ^ 2) ^ (2*r+q-1)) •
        referenceUV_barePinnedMeasure (s*L) (nativeUVTorusPotential (s*L) s
          (mul_pos hs hL₀) hs) a := by
  classical
  intro hL₀
  let R := s*L
  let e : ReferenceUVBarePositions r q ≃ᵐ ReferenceUVBarePositions r q :=
    MeasurableEquiv.smul₀ s hs.ne'
  let ν (T : ℝ) (i : Fin (2*r+q)) := if i = a then Measure.dirac (0 : ℝ × ℝ)
    else volume.restrict (Metric.closedBall 0 (T / 2))
  let v := nativeUVTorusPotential R s (mul_pos hs hL₀) hs
  let p (x : ReferenceUVBarePositions r q) (i : Fin r) :=
    x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)
  let F (x : ReferenceUVBarePositions r q) :=
    ∏ i, referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L (p x i))
  let G (x : ReferenceUVBarePositions r q) := ∏ i, v (referenceUV_toSquareTorus R (p x i))
  let J := ENNReal.ofReal (s⁻¹ ^ 2) ^ (2*r+q-1)
  have hmap : (Measure.pi (ν L)).map e = J • Measure.pi (ν R) :=
    finiteWindow_pinnedHaar_map_smul L s hs a
  have hJ : J ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hJreal : J.toReal = (s⁻¹ ^ 2) ^ (2*r+q-1) := by
    simp only [J, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hFG : F = ((s ^ 2) ^ r : ℝ) • (G ∘ e) := by
    funext x
    have hscale : p (e x) = fun i => s • p x i := by
      funext i
      exact (smul_sub s _ _).symm
    have hG : G (e x) = (((s⁻¹ ^ 2 : ℝ) : ℂ) ^ r) * F x := by
      simp only [G, hscale, v, R, finiteWindow_gaussianPotential_dilate L s hL₀ hs,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, F]
    have hmul : ((s ^ 2) ^ r : ℂ) * (((s : ℂ)⁻¹ ^ 2) ^ r) = 1 := by
      rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'),
        one_pow, one_pow]
    simp only [Pi.smul_apply, Function.comp_apply, hG, Complex.real_smul,
      Complex.ofReal_pow, Complex.ofReal_inv, ← mul_assoc, hmul, one_mul]
  have hFinite (i : Fin (2*r+q)) : IsFiniteMeasure (ν R i) := by
    unfold ν
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  obtain ⟨A, B, D, _, _, _, hv⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  let : Fact (0 < R) := ⟨mul_pos hs hL₀⟩
  have hV := hv R Fact.out hR
  have hGR : Integrable G (Measure.pi (ν R)) :=
    barePotentialProduct_integrable _ v hV.continuous A hV.supNorm (ν R)
  have hi : Integrable G ((Measure.pi (ν L)).map e) := by
    rw [hmap]
    exact hGR.smul_measure hJ
  have hPush := referencePlanar_weightedPushforward_of_integrable (Measure.pi (ν L)) e
    e.measurable id measurable_id G hi
  change ((Measure.pi (ν L)).withDensityᵥ F).map e =
    _ • (Measure.pi (ν R)).withDensityᵥ G
  rw [hFG, withDensityᵥ_smul, VectorMeasure.map_smul]
  change _ • ((Measure.pi (ν L)).withDensityᵥ (G ∘ e)).map (id ∘ e) = _
  rw [hPush, VectorMeasure.map_id, hmap,
    referencePlanar_withDensity_smul_measure _ _ _ hJ hGR, smul_smul, hJreal]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
