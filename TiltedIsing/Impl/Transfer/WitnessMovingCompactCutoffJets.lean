-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastGevrey
import Mathlib.Tactic

/-! # Shared moving-cutoff Gevrey constants (§5.4.3 [`sec:physical-matching`]; §5.5.2 [`sec:finite-volume-sources`]) -/

public section

namespace TiltedIsing.Impl.Transfer

open Filter RG
open scoped ContDiff Topology

private theorem movingCutoff_periodicJet_le {f : ℝ × ℝ → ℂ} (p : ℝ × ℝ)
    (A B R : ℝ) (hA : 0 < A) (hB : 0 < B) (hR : 0 ≤ R) (hRπ : R < Real.pi)
    (hzero : ∀ q, R < momentumNorm q → f q = 0)
    (hjet : ∀ n q, ‖iteratedFDeriv ℝ n f q‖ ≤ A * B ^ n * (Nat.factorial n : ℝ)^2)
    (n : ℕ) (k : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun q => f (physicalTorusChartDifference q p)) k‖ ≤
      A * B ^ n * (Nat.factorial n : ℝ)^2 := by
  by_cases h :
    physicalChartFloorCoordinate1 p k = (⌊physicalChartFloorCoordinate1 p k⌋ : ℤ) ∨
      physicalChartFloorCoordinate2 p k = (⌊physicalChartFloorCoordinate2 p k⌋ : ℤ)
  · have hz := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam R hR hRπ hzero k p h
    rw [(hz.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    simp
    positivity
  · push Not at h
    obtain ⟨m,j,_,ht⟩ := physicalTorusChartDifference_eventually_affine k p h.1 h.2
    let v := p + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (j : ℝ))
    have heq : (fun q => f (physicalTorusChartDifference q p)) =ᶠ[𝓝 k]
        (fun q => f (q - v)) := by
      filter_upwards [ht] with q hq
      rw [hq, show q - p - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (j : ℝ)) = q - v by
        dsimp [v]; abel]
    rw [(heq.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, iteratedFDeriv_comp_sub]
    exact hjet n (k-v)

/-- The common source profile and a positive common lower scale give uniform
Gevrey bounds for the full periodic moving cutoff. The upper bounds on the
local matrix and its rescaling follow from the fast-family scale cap. -/
theorem witnessMovingCutoff_gevrey_uniform {ι : Type*} (family : ι → DressedDispersionSourceFastFamily)
    (s : ℝ) (hs : 0 < s) (hscale : ∀ i, s ≤ (family i).s₀.1)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ)
    (hprofile : ∀ i, (family i).source.chart.chi = χ) :
    UniformGevreyTwoFamily
      (Σ i : ι, DressedSourceParameter (family i).toSmall.s₀.1 (family i).toSmall.bStar) ℂ
      (fun iz k => (physicalDispersionCutoff (sourceFastSetup (family iz.1) iz.2) k : ℂ)) := by
  let I := Σ i : ι, DressedSourceParameter (family i).toSmall.s₀.1 (family i).toSmall.bStar
  let P (iz : I) := sourceFastSetup (family iz.1) iz.2
  let L (iz : I) := ((family iz.1).s₀.1⁻¹ : ℝ) • dressedChartMatrixApplyCLM
    (dressedDispersionFamilyCoordinateMatrix (family iz.1).source.chart (family iz.1).s₀ iz.2.val)
  have hle (i : ι) :
      let C := dressedSourceChartControl (family i).source
      (family i).s₀.1 ≤ C.scaleBound ∧ (family i).bStar ≤ C.scaleBound ∧
        C.matrixBound ≤ 1 / (8 * s) := by
    let F := family i
    let C := dressedSourceChartControl F.source
    have hα := dressedSourceFastScale_spec F.source
    have hS := dressedDispersionSourceSmallScale_spec F.source
    have hE := dressedSourceContinuityEpsilon_spec F.source
    have h := hα.2.1.trans (hS.2.1.trans hE.2.1)
    refine ⟨F.s₀_small.trans h, F.bStar_small.trans h, ?_⟩
    have hp := (dressedSourcePointEstimate F.source).pointBound_pos
    have hcap := (hscale i).trans (F.s₀_small.trans hα.2.2.2.1)
    have hden : 0 < 8 * C.matrixBound * ((dressedSourcePointEstimate F.source).pointBound + 1) :=
      mul_pos (mul_pos (by norm_num) C.matrixBound_pos) (by linarith)
    have hm : s * (8 * C.matrixBound * ((dressedSourcePointEstimate F.source).pointBound + 1)) ≤ 1 :=
      (le_div_iff₀ hden).mp (by simpa only [one_div] using hcap)
    apply (le_div_iff₀ (by positivity : 0 < 8 * s)).mpr
    nlinarith [mul_nonneg (mul_nonneg hs.le C.matrixBound_pos.le) hp.le]
  have hL (iz : I) : ‖L iz‖ ≤ 2 * (1 / (8 * s)) / s := by
    let F := family iz.1
    let C := dressedSourceChartControl F.source
    obtain ⟨hsC,hbC,hK⟩ := hle iz.1
    have hentry := C.coordinateEntriesBound F.s₀.1 F.s₀.property hsC
      F.bStar F.bStar_pos hbC iz.2.val iz.2.property
    have hmatrix := dressedChartMatrixApplyCLM_opNorm_le _ _ C.matrixBound_pos.le hentry
    dsimp only [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr F.s₀.property.le)]
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
        (hmatrix.trans (mul_le_mul_of_nonneg_left hK (by norm_num))) F.s₀.property.le |>.trans
      (div_le_div_of_nonneg_left (by positivity) hs (hscale iz.1))
  obtain ⟨A,B,hA,hB,hsm,hjet⟩ := uniformGevreyTwo_comp_linearMap
    (fun q => (χ q : ℂ)) (isGevreyTwo_ofReal hχ) L _ (by positivity) hL
  have hlocal (iz : I) :
      (fun q => (physicalDispersionAdaptedCutoff (P iz) q : ℂ)) = fun q => (χ (L iz q) : ℂ) := by
    funext q
    let F := family iz.1
    change (physicalDispersionAdaptedCutoff
      (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily (F.toSmall.sourceParameter iz.2))
        q : ℂ) = _
    rw [dressedDispersionSourceFamilySetup_cutoff_eq]
    congr 1
    change F.source.chart.chi _ = χ _
    rw [show F.source.chart.chi = χ from hprofile iz.1]
    congr 1
    simp only [L, ContinuousLinearMap.smul_apply, dressedChartMatrixApplyCLM_apply]
    ext <;> simp [div_eq_mul_inv, smul_eq_mul, mul_comm, F,
      DressedDispersionSourceFastFamily.toSmall, DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceFamilySmall.sourceParameter]
  refine ⟨2*A,B,by positivity,hB,?_,?_⟩
  · intro iz
    obtain ⟨_,_,_,_,hsmooth,_⟩ := (family iz.1).physicalCutoff_uniformGevreyTwo
    exact hsmooth iz.2
  · intro iz n k
    let F := family iz.1
    let C := dressedSourceChartControl F.source
    let R := C.matrixBound * F.s₀.1
    have hR : 0 ≤ R := mul_nonneg C.matrixBound_pos.le F.s₀.property.le
    have hRπ : R < Real.pi := by
      have he := F.s₀_small.trans ((dressedSourceFastScale_spec F.source).2.1.trans
        ((dressedDispersionSourceSmallScale_spec F.source).2.1.trans
          (dressedSourceContinuityEpsilon_support_scale F.source)))
      have hden : 0 < C.matrixBound + 1 := by have := C.matrixBound_pos; linarith
      have he' := (le_div_iff₀ hden).mp he
      dsimp [R]
      nlinarith [F.s₀.property]
    let f := fun q => (physicalDispersionAdaptedCutoff (P iz) q : ℂ)
    have hzero (q : ℝ × ℝ) (hq : R < momentumNorm q) : f q = 0 := by
      by_contra hf
      have hnon : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ iz.2.val q ≠ 0 := by
        have heq := dressedDispersionSourceFamilySetup_cutoff_eq F.toSmall.toSourceFamily
          (F.toSmall.sourceParameter iz.2) q
        change physicalDispersionAdaptedCutoff (P iz) q =
          dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ iz.2.val q at heq
        rw [← heq]
        intro hz
        apply hf
        change (physicalDispersionAdaptedCutoff (P iz) q : ℂ) = 0
        exact_mod_cast hz
      exact (not_lt_of_ge (C.plusSupport F.s₀.1 F.s₀.property (hle iz.1).1
        F.bStar F.bStar_pos (hle iz.1).2.1 iz.2.val iz.2.property q hnon)) hq
    let fPlus := fun q => f (physicalTorusChartDifference q (physicalDispersionPlusCenter (P iz)))
    let fMinus := fun q => f (physicalTorusChartDifference q (physicalDispersionMinusCenter (P iz)))
    have hfSmooth : ContDiff ℝ ∞ f := by
      rw [show f = _ from hlocal iz]
      exact hsm iz
    have hfJet (n : ℕ) (q : ℝ × ℝ) :
        ‖iteratedFDeriv ℝ n f q‖ ≤ A * B ^ n * (Nat.factorial n : ℝ)^2 := by
      rw [show f = _ from hlocal iz]
      exact hjet iz n q
    have hf : IsGevreyTwo f := ⟨hfSmooth,A,B,hA,hB,hfJet⟩
    have hplus := isGevreyTwo_comp_physicalTorusChartDifference hf R hR hRπ hzero
      (physicalDispersionPlusCenter (P iz))
    have hminus := isGevreyTwo_comp_physicalTorusChartDifference hf R hR hRπ hzero
      (physicalDispersionMinusCenter (P iz))
    have hj (p : ℝ × ℝ) := movingCutoff_periodicJet_le p A B R hA hB hR hRπ hzero hfJet n k
    have hadd : (fun q => (physicalDispersionCutoff (P iz) q : ℂ)) = fPlus + fMinus := by
      funext q
      simp [fPlus, fMinus, f, physicalDispersionCutoff, physicalDispersionPlusCenter,
        physicalDispersionMinusCenter, Complex.equivRealProd]
    change ‖iteratedFDeriv ℝ n (fun q => (physicalDispersionCutoff (P iz) q : ℂ)) k‖ ≤ _
    rw [hadd]
    rw [iteratedFDeriv_add (hplus.1.of_le (by simp)) (hminus.1.of_le (by simp))]
    exact (norm_add_le _ _).trans
      ((add_le_add (hj _) (hj _)).trans_eq (by ring))

end TiltedIsing.Impl.Transfer
