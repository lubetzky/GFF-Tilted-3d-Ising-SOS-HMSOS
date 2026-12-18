-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantSelected
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedShells
import TiltedIsing.Impl.RG.DressedDispersionSourceGevrey
import TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization
import Mathlib.Tactic

/-! # Common differentiated bounds on the physical dispersion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Filter
open scoped ContDiff Topology

private theorem stoppedDeterminant_affineCutoffJets
    {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hjet : ∀ n q, ‖iteratedFDeriv ℝ n f q‖ ≤ A * B ^ n * (Nat.factorial n : ℝ) ^ 2)
    (hzero : ∀ q, 1 < momentumNorm q → f q = 0)
    (c : ℂ) (L : (ℝ × ℝ) →L[ℝ] ℂ) (hc : ‖c‖ ≤ 1) (hL : ‖L‖ ≤ 2)
    (p : ℝ × ℝ) :
    let g := fun k => f (physicalTorusChartDifference k p) *
      (c + L (physicalTorusChartDifference k p))
    ContDiff ℝ ∞ g ∧ ∀ n k, ‖iteratedFDeriv ℝ n g k‖ ≤
      (8 * A) * (4 * max B 1) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  intro g
  let a : ℝ × ℝ → ℂ := fun q => c + L q
  let v : ℝ × ℝ → ℂ := fun q => f q * a q
  let M := fun n : ℕ => (8 * A) * (4 * max B 1) ^ n * (Nat.factorial n : ℝ) ^ 2
  have hd : fderiv ℝ a = fun _ => L := by
    funext q
    exact (L.hasFDerivAt.const_add c : HasFDerivAt a L q).fderiv
  have ha : ContDiff ℝ ∞ a := contDiff_const.add L.contDiff
  have ha₀ (q : ℝ × ℝ) : ‖a q‖ ≤ 2 * (1 + momentumNorm q) := by
    have hq : ‖L q‖ ≤ 2 * momentumNorm q := (L.le_opNorm q).trans
      (mul_le_mul hL (momentumProductNorm_le _) (norm_nonneg _) (by norm_num))
    calc
      ‖a q‖ ≤ ‖c‖ + ‖L q‖ := norm_add_le _ _
      _ ≤ 1 + 2 * momentumNorm q := add_le_add hc hq
      _ ≤ _ := by linarith
  have ha₁ (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ 1 a q‖ ≤ 2 := by
    rw [norm_iteratedFDeriv_one, hd]
    exact hL
  have ha₂ (n : ℕ) (hn : 1 < n) (q : ℝ × ℝ) : iteratedFDeriv ℝ n a q = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [iteratedFDeriv_succ_eq_comp_right, hd]
    simp [iteratedFDeriv_const_of_ne (by omega : m ≠ 0)]
  have hv : ContDiff ℝ ∞ v ∧ ∀ n q, ‖iteratedFDeriv ℝ n v q‖ ≤ M n := by
    simpa only [v, M, show (2 * A * max (2 * (1 + 1)) 2) = 8 * A by norm_num; ring] using
      isGevreyTwo_mul_of_supported_affine_explicit hf A B hA hB hjet ha 2 1
        (by norm_num) (by norm_num) ha₀ ha₁ ha₂ hzero
  have hz (q : ℝ × ℝ) (hq : 1 < momentumNorm q) : v q = 0 := by simp [v, hzero q hq]
  have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hgev : IsGevreyTwo v := ⟨hv.1, 8 * A, 4 * max B 1, by positivity, by positivity, hv.2⟩
  refine ⟨(isGevreyTwo_comp_physicalTorusChartDifference hgev 1 (by norm_num) hπ hz p).1, ?_⟩
  intro n k
  change ‖iteratedFDeriv ℝ n (fun k => v (physicalTorusChartDifference k p)) k‖ ≤ M n
  by_cases h :
    physicalChartFloorCoordinate1 p k = (⌊physicalChartFloorCoordinate1 p k⌋ : ℤ) ∨
    physicalChartFloorCoordinate2 p k = (⌊physicalChartFloorCoordinate2 p k⌋ : ℤ)
  · have he := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
      1 (by norm_num) hπ hz k p h
    rw [(he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
    simpa using (show 0 ≤ M n by dsimp [M]; positivity)
  · obtain ⟨l, m, _, he⟩ := physicalTorusChartDifference_eventually_affine k p
      (fun h₁ => h (Or.inl h₁)) (fun h₂ => h (Or.inr h₂))
    let t := p + (2 * Real.pi * (l : ℝ), 2 * Real.pi * (m : ℝ))
    have hloc : (fun k => v (physicalTorusChartDifference k p)) =ᶠ[𝓝 k]
        (fun k => v (k - t)) := by
      filter_upwards [he] with u hu
      rw [hu, show u - p - (2 * Real.pi * (l : ℝ), 2 * Real.pi * (m : ℝ)) = u - t by
        dsimp [t]; abel]
    rw [(hloc.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds, iteratedFDeriv_comp_sub]
    exact hv.2 n (k - t)

/-- Control the two localized corrections on the entire periodic chart. -/
private theorem rgDressedFourierDispersion_jetCorrection_of_scaleFloor
    {I : Type*} (F : I → DressedDispersionSourceExactZeroFamily)
    (s : ℝ) (hs : 0 < s) (hscale : ∀ i, s ≤ (F i).s₀.1)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ)
    (hprofile : ∀ i, (F i).source.chart.chi = χ)
    : ∃ J B : ℝ, 0 < J ∧ 0 < B ∧
      ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar) k (n : ℕ),
        ‖iteratedFDeriv ℝ n (physicalDressedDispersion ((F i).physicalSetup z)) k‖ ≤
          ‖iteratedFDeriv ℝ n ((F i).physicalSetup z).mu k‖ +
            J * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  let Y := Σ i : I, DressedSourceParameter (F i).s₀.1 (F i).bStar
  let P (y : Y) := (F y.1).physicalSetup y.2
  let C (i : I) := dressedSourceChartControl (F i).source
  let L (y : Y) := ((F y.1).s₀.1⁻¹ : ℝ) • dressedChartMatrixApplyCLM
    (dressedDispersionFamilyCoordinateMatrix (F y.1).source.chart (F y.1).s₀ y.2.val)
  have hC (i : I) :
      (F i).s₀.1 ≤ (C i).scaleBound ∧ (F i).bStar ≤ (C i).scaleBound ∧
        (C i).matrixBound * (F i).s₀.1 ≤ 1 / 8 := by
    let E := F i
    let G := dressedSourcePointEstimate E.source
    have hcap := dressedSourceFastScale_spec E.source
    have hsmall := (dressedDispersionSourceSmallScale_spec E.source).2.1.trans
      (dressedSourceContinuityEpsilon_spec E.source).2.1
    refine ⟨E.toSmall.s₀_small.trans hsmall, E.toSmall.bStar_small.trans hsmall, ?_⟩
    have hden : 0 < 8 * (C i).matrixBound * (G.pointBound + 1) :=
      mul_pos (mul_pos (by norm_num) (C i).matrixBound_pos) (by linarith [G.pointBound_pos])
    have hscaleFast : E.s₀.val ≤ dressedSourceFastScale E.source := E.toFast.s₀_small
    have hprod := (le_div_iff₀ hden).mp
      (show E.s₀.1 ≤ 1 / _ by
        simpa only [one_div, C, G, E] using hscaleFast.trans hcap.2.2.2.1)
    nlinarith only [hprod, mul_nonneg (mul_nonneg (C i).matrixBound_pos.le E.s₀.property.le)
      G.pointBound_pos.le]
  have hL (y : Y) : ‖L y‖ ≤ 2 * (1 / (8 * s)) / s := by
    let E := F y.1
    have hM : (C y.1).matrixBound ≤ 1 / (8 * s) := by
      apply (le_div_iff₀ (by positivity : 0 < 8 * s)).2
      have hprod := mul_le_mul_of_nonneg_left (hscale y.1) (C y.1).matrixBound_pos.le
      nlinarith only [hprod, (hC y.1).2.2]
    have hentries := (C y.1).coordinateEntriesBound E.s₀.1 E.s₀.property (hC y.1).1
      E.bStar E.bStar_pos (hC y.1).2.1 y.2.val y.2.property
    have hmatrix := dressedChartMatrixApplyCLM_opNorm_le _ _ (C y.1).matrixBound_pos.le hentries
    dsimp only [L]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr E.s₀.property.le),
      mul_comm, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right (hmatrix.trans
      (mul_le_mul_of_nonneg_left hM (by norm_num))) E.s₀.property.le).trans
      (div_le_div_of_nonneg_left (by positivity) hs (hscale y.1))
  obtain ⟨A,B,hA,hB,hsm,hjet⟩ := uniformGevreyTwo_comp_linearMap
    (fun q => (χ q : ℂ)) (isGevreyTwo_ofReal hχ) L _ (by positivity) hL
  let B₀ := 4 * max B 1
  refine ⟨16 * A, B₀, by positivity, by positivity, ?_⟩
  intro i z k n
  let y : Y := ⟨i,z⟩
  let E := F i
  let U := P y
  let f := fun q => (physicalDispersionAdaptedCutoff U q : ℂ)
  have hformula (q : ℝ × ℝ) :
      physicalDispersionAdaptedCutoff U q =
        dressedDispersionFamilyAdaptedCutoff E.source.chart E.s₀ z.val q :=
    dressedDispersionSourceFamilySetup_cutoff_eq E.toSmall.toSourceFamily z q
  have hfEq : f = fun q => (χ (L y q) : ℂ) := by
    funext q
    change (physicalDispersionAdaptedCutoff U q : ℂ) = _
    rw [hformula]
    congr 1
    change E.source.chart.chi _ = χ _
    rw [show E.source.chart.chi = χ from hprofile i]
    congr 1
    simp only [L, smul_apply, dressedChartMatrixApplyCLM_apply]
    ext <;> simp [div_eq_mul_inv, smul_eq_mul, mul_comm, y, E]
  have hfZero (q : ℝ × ℝ) (hq : 1 < momentumNorm q) : f q = 0 := by
    by_contra h
    have hcut : dressedDispersionFamilyAdaptedCutoff E.source.chart E.s₀ z.val q ≠ 0 := by
      intro hz
      apply h
      simp [f, hformula, hz]
    have hsup := (C i).plusSupport E.s₀.1 E.s₀.property (hC i).1
      E.bStar E.bStar_pos (hC i).2.1 z.val z.property q hcut
    linarith only [hsup, (hC i).2.2, hq]
  let c₀ : ℂ := (U.s0.1 : ℂ) * U.y.1
  let D₀ := physicalDispersionJetPlusLinearCLM U
  have hyBound : physicalChartParameterNorm U.y ≤ 1 := by
    have h := (dressedDispersionSourceSmallScale_spec E.source).2.2.1
    exact z.property.trans (by
      calc
        E.bStar * E.s₀.1 ≤ 1 * E.s₀.1 :=
          mul_le_mul_of_nonneg_right (E.toSmall.bStar_small.trans h) E.s₀.property.le
        _ ≤ 1 := by
          rw [one_mul]
          exact E.toSmall.s₀_small.trans h)
  have hcomp (v : ℂ) (hv : ‖v‖ ^ 2 ≤ ‖U.y.1‖ ^ 2 + ‖U.y.2.1‖ ^ 2 + ‖U.y.2.2‖ ^ 2) :
      ‖v‖ ≤ 1 :=
    ((Real.sqrt_sq (norm_nonneg v)).symm.le.trans (Real.sqrt_le_sqrt hv)).trans hyBound
  have hcoeff₀ := hcomp U.y.1 (by nlinarith [sq_nonneg ‖U.y.2.1‖, sq_nonneg ‖U.y.2.2‖])
  have hcoeff₁ := hcomp U.y.2.1 (by nlinarith [sq_nonneg ‖U.y.1‖, sq_nonneg ‖U.y.2.2‖])
  have hcoeff₂ := hcomp U.y.2.2 (by nlinarith [sq_nonneg ‖U.y.1‖, sq_nonneg ‖U.y.2.1‖])
  have hc₀ : ‖c₀‖ ≤ 1 := by
    rw [show c₀ = _ from rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg U.s0.property.le]
    have hs₁ : U.s0.1 ≤ 1 :=
      E.toSmall.s₀_small.trans (dressedDispersionSourceSmallScale_spec E.source).2.2.1
    exact (mul_le_mul_of_nonneg_right hs₁ (norm_nonneg U.y.1)).trans
      (by simpa only [one_mul] using hcoeff₀)
  have hD₀ : ‖D₀‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro q
    rw [show D₀ q = _ from physicalDispersionJetPlusLinearCLM_apply U q]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real]
    calc
      _ ≤ 1 * ‖q‖ + 1 * ‖q‖ :=
        add_le_add (mul_le_mul hcoeff₁ (norm_fst_le q) (norm_nonneg _) (by norm_num))
          (mul_le_mul hcoeff₂ (norm_snd_le q) (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  let D₁ := Complex.conjLIE.toContinuousLinearMap.comp (D₀.comp sourceNegId)
  have hD₁ : ‖D₁‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro q
    change ‖(Complex.conjLIE : ℂ → ℂ) (D₀ (-q))‖ ≤ _
    rw [Complex.conjLIE_apply, Complex.norm_conj]
    exact (D₀.le_opNorm (-q)).trans (by rw [norm_neg]; gcongr)
  have hpEq (q : ℝ × ℝ) : physicalDispersionJetPlus U q = c₀ + D₀ q := by
    simp [c₀, D₀, physicalDispersionJetPlus, physicalDispersionJetPlusLinearCLM_apply, add_assoc]
  have hmEq (q : ℝ × ℝ) : physicalDispersionJetMinus U q = star c₀ + D₁ q := by
    rw [physicalDispersionJetMinus, show (-q.1, -q.2) = -q by rfl, hpEq, star_add]
    rfl
  have hcorr (c : ℂ) (D : (ℝ × ℝ) →L[ℝ] ℂ) (hc : ‖c‖ ≤ 1) (hD : ‖D‖ ≤ 2)
      (p : ℝ × ℝ) :
      let g := fun k => f (physicalTorusChartDifference k p) *
        (c + D (physicalTorusChartDifference k p))
      ContDiff ℝ ∞ g ∧ ‖iteratedFDeriv ℝ n g k‖ ≤
        (8 * A) * B₀ ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    have h := stoppedDeterminant_affineCutoffJets (f := f) (hfEq ▸ hsm y)
      A B hA hB (fun j q => by simpa only [hfEq] using hjet y j q) hfZero c D hc hD p
    exact ⟨h.1, h.2 n k⟩
  obtain ⟨hp,hp'⟩ := hcorr c₀ D₀ hc₀ hD₀ (physicalDispersionPlusCenter U)
  obtain ⟨hm,hm'⟩ := hcorr (star c₀) D₁ (by simpa only [norm_star] using hc₀) hD₁
    (physicalDispersionMinusCenter U)
  have hbareSm : ContDiff ℝ ∞ U.mu := E.source.bareMomentumGevreyTwo.1
  let fp := fun k => f (physicalTorusChartDifference k (physicalDispersionPlusCenter U)) *
    (c₀ + D₀ (physicalTorusChartDifference k (physicalDispersionPlusCenter U)))
  let fm := fun k => f (physicalTorusChartDifference k (physicalDispersionMinusCenter U)) *
    (star c₀ + D₁ (physicalTorusChartDifference k (physicalDispersionMinusCenter U)))
  have hdisp : physicalDressedDispersion U = (U.mu - fp) - fm := by
    funext k
    change physicalDressedDispersion U k = U.mu k - fp k - fm k
    dsimp only [fp, fm]
    rw [← hpEq, ← hmEq]
    rfl
  change ‖iteratedFDeriv ℝ n (physicalDressedDispersion U) k‖ ≤ _
  have hfp : ContDiff ℝ ∞ fp := hp
  have hfm : ContDiff ℝ ∞ fm := hm
  have hbDiff := (hbareSm.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt (x := k)
  have hpDiff := (hfp.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt (x := k)
  have hmDiff := (hfm.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt (x := k)
  rw [hdisp, iteratedFDeriv_sub_apply (f := U.mu - fp) (g := fm) (hbDiff.sub hpDiff) hmDiff,
    iteratedFDeriv_sub_apply (f := U.mu) (g := fp) hbDiff hpDiff]
  calc
    _ ≤ (‖iteratedFDeriv ℝ n U.mu k‖ + ‖iteratedFDeriv ℝ n fp k‖) +
        ‖iteratedFDeriv ℝ n fm k‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (‖iteratedFDeriv ℝ n U.mu k‖ + (8 * A) * B₀ ^ n * (Nat.factorial n : ℝ) ^ 2) +
          (8 * A) * B₀ ^ n * (Nat.factorial n : ℝ) ^ 2 :=
      add_le_add (add_le_add le_rfl hp') hm'
    _ = _ := by ring

/-- Compact Gevrey bounds for the dressed dispersion at every derivative order.
The fixed profile and attained outer-scale floor control both localized
affine corrections, including across periodic chart seams. -/
theorem rgDressedFourierDispersion_gevrey_of_scaleFloor_and_bareJets
    {I : Type*} (F : I → DressedDispersionSourceExactZeroFamily)
    (s : ℝ) (hs : 0 < s) (hscale : ∀ i, s ≤ (F i).s₀.1)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ)
    (hprofile : ∀ i, (F i).source.chart.chi = χ)
    (N R : ℝ) (hN : 0 < N) (hR : 0 < R)
    (hbare : ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar) n k,
      ‖iteratedFDeriv ℝ n ((F i).physicalSetup z).mu k‖ ≤
        N * R ^ n * (Nat.factorial n : ℝ) ^ 2) :
    ∃ J B : ℝ, 0 < J ∧ 0 < B ∧
      ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar) k (n : ℕ),
        ‖iteratedFDeriv ℝ n (physicalDressedDispersion ((F i).physicalSetup z)) k‖ ≤
          J * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hcorr⟩ :=
    rgDressedFourierDispersion_jetCorrection_of_scaleFloor F s hs hscale χ hχ hprofile
  let B₀ := max R B
  refine ⟨N + A, B₀, by positivity, hR.trans_le (le_max_left _ _), ?_⟩
  intro i z k n
  calc
    _ ≤ ‖iteratedFDeriv ℝ n ((F i).physicalSetup z).mu k‖ +
          A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := hcorr i z k n
    _ ≤ N * R ^ n * (Nat.factorial n : ℝ) ^ 2 +
          A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := add_le_add (hbare i z n k) le_rfl
    _ ≤ N * B₀ ^ n * (Nat.factorial n : ℝ) ^ 2 +
          A * B₀ ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by ring

/-- A common positive outer scale, the common Gevrey cutoff profile and
bare jets through order three give common dressed jets through order three
on the whole matched chart. The scale cap controls the chart matrix and
confines both compensations to a ball strictly inside the periodic chart
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem rgDressedFourierDispersion_jets_of_scaleFloor_and_bareJets
    {I : Type*} (F : I → DressedDispersionSourceExactZeroFamily)
    (s : ℝ) (hs : 0 < s) (hscale : ∀ i, s ≤ (F i).s₀.1)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ)
    (hprofile : ∀ i, (F i).source.chart.chi = χ)
    (N : ℝ) (hN : 0 < N)
    (hbare : ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar) n k, n ≤ 3 →
      ‖iteratedFDeriv ℝ n ((F i).physicalSetup z).mu k‖ ≤ N) :
    ∃ J > 0, ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar) k (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (physicalDressedDispersion ((F i).physicalSetup z)) k‖ ≤ J := by
  obtain ⟨A, B, hA, hB, hcorr⟩ :=
    rgDressedFourierDispersion_jetCorrection_of_scaleFloor F s hs hscale χ hχ hprofile
  let B₀ := max B 1
  refine ⟨N + A * B₀ ^ 3 * (6 : ℝ)^2, by positivity, ?_⟩
  intro i z k n hn
  have hpow : B ^ n ≤ B₀ ^ 3 :=
    (pow_le_pow_left₀ hB.le (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) hn)
  have hfac : (Nat.factorial n : ℝ) ≤ 6 := by
    exact_mod_cast (Nat.factorial_le hn : n.factorial ≤ 6)
  refine (hcorr i z k n).trans ?_
  gcongr
  exact hbare i z n k hn

end TiltedIsing.Impl.Transfer

