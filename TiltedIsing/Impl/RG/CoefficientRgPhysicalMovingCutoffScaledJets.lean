-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformBareSymbolClearance
public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastGevrey

import Mathlib.Tactic

/-! # Gevrey bounds tracking the moving cutoff scale -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff Topology

private theorem uniformGevreyTwo_periodicChartDifference
    {ι : Type*} (f : ι → ℝ × ℝ → ℂ) (p : ι → ℝ × ℝ)
    (C B : ℝ) (R : ι → ℝ) (hC : 0 < C) (hB : 0 < B) (hR : ∀ i, 0 ≤ R i)
    (hRpi : ∀ i, R i < Real.pi)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (f i))
    (hbound : ∀ i n q,
      ‖iteratedFDeriv ℝ n (f i) q‖ ≤ C * B ^ n * (Nat.factorial n : ℝ) ^ 2)
    (hzero : ∀ i q, R i < momentumNorm q → f i q = 0) :
    (∀ i, ContDiff ℝ ∞ (fun k => f i (physicalTorusChartDifference k (p i)))) ∧
      ∀ i n k, ‖iteratedFDeriv ℝ n (fun z => f i (physicalTorusChartDifference z (p i))) k‖ ≤
        C * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro i
    let W : ℝ × ℝ → ℂ := fun k => f i (physicalTorusChartDifference k (p i))
    change ContDiff ℝ ∞ W
    have hWAt : ∀ k, ContDiffAt ℝ ∞ W k := by
      intro k
      by_cases h₁ : physicalChartFloorCoordinate1 (p i) k =
          (⌊physicalChartFloorCoordinate1 (p i) k⌋ : ℤ)
      · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
          (f := f i) (R i) (hR i) (hRpi i) (hzero i) k (p i) (Or.inl h₁)
        exact contDiff_const.contDiffAt.congr_of_eventuallyEq hzeroNear
      · by_cases h₂ : physicalChartFloorCoordinate2 (p i) k =
            (⌊physicalChartFloorCoordinate2 (p i) k⌋ : ℤ)
        · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
            (f := f i) (R i) (hR i) (hRpi i) (hzero i) k (p i) (Or.inr h₂)
          exact contDiff_const.contDiffAt.congr_of_eventuallyEq hzeroNear
        · obtain ⟨m, n, _, hwrap⟩ :=
            physicalTorusChartDifference_eventually_affine k (p i) h₁ h₂
          let G : ℝ × ℝ → ℂ := fun z => f i
            (z - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))
          have hG : ContDiff ℝ ∞ G := by
            exact (hsmooth i).comp (by fun_prop)
          have hW_eq_G : W =ᶠ[𝓝 k] G := by
            filter_upwards [hwrap] with z hz
            exact congrArg (f i) hz
          exact hG.contDiffAt.congr_of_eventuallyEq hW_eq_G
    exact contDiff_iff_contDiffAt.2 hWAt
  · intro i N k
    let W : ℝ × ℝ → ℂ := fun z => f i (physicalTorusChartDifference z (p i))
    change ‖iteratedFDeriv ℝ N W k‖ ≤ C * B ^ N * (Nat.factorial N : ℝ) ^ 2
    by_cases h₁ : physicalChartFloorCoordinate1 (p i) k =
        (⌊physicalChartFloorCoordinate1 (p i) k⌋ : ℤ)
    · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
        (f := f i) (R i) (hR i) (hRpi i) (hzero i) k (p i) (Or.inl h₁)
      have hderivEq := (hzeroNear.iteratedFDeriv (𝕜 := ℝ) N).self_of_nhds
      rw [hderivEq]
      simp
      positivity
    · by_cases h₂ : physicalChartFloorCoordinate2 (p i) k =
          (⌊physicalChartFloorCoordinate2 (p i) k⌋ : ℤ)
      · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
          (f := f i) (R i) (hR i) (hRpi i) (hzero i) k (p i) (Or.inr h₂)
        have hderivEq := (hzeroNear.iteratedFDeriv (𝕜 := ℝ) N).self_of_nhds
        rw [hderivEq]
        simp
        positivity
      · obtain ⟨m, n, hpoint, hwrap⟩ :=
          physicalTorusChartDifference_eventually_affine k (p i) h₁ h₂
        let G : ℝ × ℝ → ℂ := fun z => f i
          (z - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))
        have hW_eq_G : W =ᶠ[𝓝 k] G := by
          filter_upwards [hwrap] with z hz
          exact congrArg (f i) hz
        have hderivEq := (hW_eq_G.iteratedFDeriv (𝕜 := ℝ) N).self_of_nhds
        rw [hderivEq]
        have htranslate : iteratedFDeriv ℝ N G k = iteratedFDeriv ℝ N (f i)
            (k - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) := by
          have hG_eq : G = fun z => f i
              (z - (p i + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))) := by
            funext z
            dsimp [G]
            congr 1
            simp only [sub_eq_add_neg]
            abel
          rw [hG_eq]
          have harg : k - (p i + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) =
              k - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
            simp only [sub_eq_add_neg]
            abel
          rw [← harg]
          exact iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := f i) N
            (p i + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) k
        rw [htranslate]
        exact hbound i N (k - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))

private theorem fastAdaptedCutoff_eq (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.s₀.val F.bStar) (q : ℝ × ℝ) :
    physicalDispersionAdaptedCutoff (sourceFastSetup F y) q =
      dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.val q := by
  change physicalDispersionAdaptedCutoff
    (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily (F.toSmall.sourceParameter y)) q = _
  rw [dressedDispersionSourceFamilySetup_cutoff_eq F.toSmall.toSourceFamily
    (F.toSmall.sourceParameter y) q]
  rfl

private theorem fastAdaptedCutoff_support (F : DressedDispersionSourceFastFamily) :
    ∃ R : ℝ, 0 ≤ R ∧ R < Real.pi ∧
      ∀ y q, R < momentumNorm q →
        (physicalDispersionAdaptedCutoff (sourceFastSetup F y) q : ℂ) = 0 := by
  let S := F.toSmall
  let Cchart := dressedSourceChartControl F.source
  let R : ℝ := Cchart.matrixBound * S.s₀.1
  refine ⟨R, ?_, ?_, ?_⟩
  ·
    dsimp [R]
    exact mul_nonneg Cchart.matrixBound_pos.le S.s₀.property.le
  ·
    have heps := dressedSourceContinuityEpsilon_spec F.source
    have hscale := dressedSourceContinuityEpsilon_support_scale F.source
    have hs₀ : S.s₀.1 ≤ Real.pi / (Cchart.matrixBound + 1) := by
      calc
        S.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := S.s₀_small
        _ ≤ dressedSourceContinuityEpsilon F.source :=
          (dressedDispersionSourceSmallScale_spec F.source).2.1
        _ ≤ Real.pi / (Cchart.matrixBound + 1) := hscale
    have hden : 0 < Cchart.matrixBound + 1 := by
      have hK := Cchart.matrixBound_pos
      linarith
    have hfrac : Cchart.matrixBound / (Cchart.matrixBound + 1) < 1 := by
      rw [div_lt_one hden]
      linarith [Cchart.matrixBound_pos]
    have hmul : Cchart.matrixBound * S.s₀.1 ≤
        Cchart.matrixBound * (Real.pi / (Cchart.matrixBound + 1)) :=
      mul_le_mul_of_nonneg_left hs₀ Cchart.matrixBound_pos.le
    dsimp [R]
    calc
      Cchart.matrixBound * S.s₀.1 ≤
          Cchart.matrixBound * (Real.pi / (Cchart.matrixBound + 1)) := hmul
      _ = Real.pi * (Cchart.matrixBound / (Cchart.matrixBound + 1)) := by ring
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left hfrac Real.pi_pos
      _ = Real.pi := by ring
  ·
    intro y q hq
    by_contra hnonzero
    have hlocal : physicalDispersionAdaptedCutoff (sourceFastSetup F y) q ≠ 0 := by
      intro hz
      apply hnonzero
      simp [hz]
    have hε := dressedDispersionSourceSmallScale_spec F.source
    have hsChart : S.s₀.1 ≤ Cchart.scaleBound := by
      calc
        S.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := S.s₀_small
        _ ≤ dressedSourceContinuityEpsilon F.source := hε.2.1
        _ ≤ dressedSourceChartEpsilon F.source :=
          (dressedSourceContinuityEpsilon_spec F.source).2.1
        _ = Cchart.scaleBound := rfl
    have hbChart : S.bStar ≤ Cchart.scaleBound := by
      calc
        S.bStar ≤ dressedDispersionSourceSmallScale F.source := S.bStar_small
        _ ≤ dressedSourceContinuityEpsilon F.source := hε.2.1
        _ ≤ dressedSourceChartEpsilon F.source :=
          (dressedSourceContinuityEpsilon_spec F.source).2.1
        _ = Cchart.scaleBound := rfl
    have hcutChart : dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ y.1 q ≠ 0 := by
      exact fun hz => hlocal ((fastAdaptedCutoff_eq F y q).trans hz)
    have hsupport := Cchart.plusSupport S.s₀.1 S.s₀.property hsChart
      S.bStar S.bStar_pos hbChart y.1 y.2 q hcutChart
    exact (not_lt_of_ge (by simpa [R] using hsupport)) hq

/-- One Gevrey pair for the source profile controls every moving physical
cutoff. The jet growth is proportional to (1+T), where (T) bounds the
rescaled chart matrices. The pair precedes (T) and all chosen scales
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem coefficientRgMovingCutoff_GevreyTwo_with_chartBounds :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ {ι : Type*} (F : ι → DressedDispersionSourceFastFamily) {T : ℝ},
        0 ≤ T →
        (∀ i, (F i).source.chart.chi = honeycombShellCutoff) →
        (∀ i, 2 * (dressedSourceChartControl (F i).source).matrixBound /
          (F i).s₀.val ≤ T) →
        (∀ i (y : DressedSourceParameter (F i).s₀.val (F i).bStar),
          ContDiff ℝ ∞ (fun q => (physicalDispersionCutoff (sourceFastSetup (F i) y) q : ℂ))) ∧
        ∀ i (y : DressedSourceParameter (F i).s₀.val (F i).bStar) n q,
          ‖iteratedFDeriv ℝ n
            (fun k => (physicalDispersionCutoff (sourceFastSetup (F i) y) k : ℂ)) q‖ ≤
            C * (R * (T + 1)) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨hχsmooth, C, R, hC, hR, hχjet⟩ :=
    isGevreyTwo_ofReal honeycombShellCutoff_gevreyTwo
  refine ⟨2 * C, R, by positivity, hR, ?_⟩
  intro ι F T hT hprofile hchart
  classical
  let I := (i : ι) × DressedSourceParameter (F i).s₀.val (F i).bStar
  let S (p : I) := (F p.1).toSmall
  let P (p : I) := sourceFastSetup (F p.1) p.2
  let M (p : I) := dressedDispersionFamilyCoordinateMatrix
    (S p).source.chart (S p).s₀ p.2.val
  let L (p : I) := ((S p).s₀.val⁻¹ : ℝ) • dressedChartMatrixApplyCLM (M p)
  have hL (p : I) : ‖L p‖ ≤ T := by
    let C := dressedSourceChartControl (S p).source
    have hs : (S p).s₀.val ≤ C.scaleBound :=
      (S p).s₀_small.trans ((dressedDispersionSourceSmallScale_spec _).2.1.trans
        (dressedSourceContinuityEpsilon_spec _).2.1)
    have hb : (S p).bStar ≤ C.scaleBound :=
      (S p).bStar_small.trans ((dressedDispersionSourceSmallScale_spec _).2.1.trans
        (dressedSourceContinuityEpsilon_spec _).2.1)
    have hm := dressedChartMatrixApplyCLM_opNorm_le (M p) C.matrixBound
      C.matrixBound_pos.le (C.coordinateEntriesBound (S p).s₀.val (S p).s₀.property hs
        (S p).bStar (S p).bStar_pos hb p.2.val p.2.property)
    calc
      ‖L p‖ ≤ (S p).s₀.val⁻¹ * (2 * C.matrixBound) := by
        simpa only [L, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (S p).s₀.property.le)] using
          mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (S p).s₀.property.le)
      _ = 2 * C.matrixBound / (S p).s₀.val := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ T := hchart p.1
  let f (p : I) (q : ℝ × ℝ) := (physicalDispersionAdaptedCutoff (P p) q : ℂ)
  have hf : f = fun p q => (honeycombShellCutoff (L p q) : ℂ) := by
    funext p q
    change (physicalDispersionAdaptedCutoff (sourceFastSetup (F p.1) p.2) q : ℂ) = _
    rw [fastAdaptedCutoff_eq, dressedDispersionFamilyAdaptedCutoff, hprofile p.1]
    congr 2
    change ((dressedChartMatrixApply (M p) q).1 / (S p).s₀.val,
      (dressedChartMatrixApply (M p) q).2 / (S p).s₀.val) =
        ((S p).s₀.val⁻¹ : ℝ) • dressedChartMatrixApplyCLM (M p) q
    rw [dressedChartMatrixApplyCLM_apply]
    ext <;> simp [div_eq_mul_inv, smul_eq_mul] <;> ring
  let B := R * (T + 1)
  have hB : 0 < B := mul_pos hR (by positivity)
  have hsm (p : I) : ContDiff ℝ ∞ (f p) := by
    rw [hf]
    exact ContDiff.comp_continuousLinearMap (g := L p) hχsmooth
  have hjet (p : I) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ n (f p) q‖ ≤ C * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    rw [hf]
    change ‖iteratedFDeriv ℝ n ((fun q => (honeycombShellCutoff q : ℂ)) ∘ L p) q‖ ≤ _
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right (L p)
      (hχsmooth.of_le (by simp)) q le_rfl]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n (fun q => (honeycombShellCutoff q : ℂ)) (L p q)‖ *
          ∏ _k : Fin n, ‖L p‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hpow : ‖L p‖ ^ n ≤ (T + 1) ^ n :=
          pow_le_pow_left₀ (norm_nonneg _) ((hL p).trans (by linarith)) _
        calc
          _ ≤ (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) * (T + 1) ^ n :=
            mul_le_mul (hχjet n (L p q)) hpow (by positivity) (by positivity)
          _ = _ := by dsimp [B]; rw [mul_pow]; ring
  choose R hR hRpi hsupp using fun i => fastAdaptedCutoff_support (F i)
  let plus (p : I) := physicalDispersionPlusCenter (P p)
  let minus (p : I) := physicalDispersionMinusCenter (P p)
  obtain ⟨hplus, hbplus⟩ := uniformGevreyTwo_periodicChartDifference f plus C B
    (fun p => R p.1) hC hB (fun p => hR p.1) (fun p => hRpi p.1) hsm hjet
    (fun p q hq => hsupp p.1 p.2 q hq)
  obtain ⟨hminus, hbminus⟩ := uniformGevreyTwo_periodicChartDifference f minus C B
    (fun p => R p.1) hC hB (fun p => hR p.1) (fun p => hRpi p.1) hsm hjet
    (fun p q hq => hsupp p.1 p.2 q hq)
  have heq (p : I) : (fun k => (physicalDispersionCutoff (P p) k : ℂ)) =
      (fun k => f p (physicalTorusChartDifference k (plus p))) +
      (fun k => f p (physicalTorusChartDifference k (minus p))) := by
    funext k
    simp [physicalDispersionCutoff, plus, minus, f,
      physicalDispersionPlusCenter, physicalDispersionMinusCenter,
      physicalDispersionPoint, physicalDispersionPlusPoint]
  refine ⟨?_, ?_⟩
  · intro i y
    let p : I := ⟨i, y⟩
    change ContDiff ℝ ∞ (fun k => (physicalDispersionCutoff (P p) k : ℂ))
    rw [heq p]
    exact (hplus p).add (hminus p)
  · intro i y n k
    let p : I := ⟨i, y⟩
    change ‖iteratedFDeriv ℝ n (fun q => (physicalDispersionCutoff (P p) q : ℂ)) k‖ ≤ _
    rw [heq p, iteratedFDeriv_add ((hplus p).of_le (by simp)) ((hminus p).of_le (by simp))]
    exact (norm_add_le _ _).trans ((add_le_add (hbplus p n k) (hbminus p n k)).trans_eq (by ring))

end TiltedIsing.Impl.RG
