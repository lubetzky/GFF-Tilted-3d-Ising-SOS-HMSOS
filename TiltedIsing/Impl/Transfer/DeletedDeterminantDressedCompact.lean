-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
import TiltedIsing.Impl.RG.DressedDispersionSourceFastCovariance
import Mathlib.Tactic

/-! # Uniform lower comparison for the matched dispersion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set Topology

private theorem dressedSourceParameter_compactSpace (s b : ℝ) :
    CompactSpace (DressedSourceParameter s b) := by
  apply isCompact_iff_compactSpace.mp
  let S : Set PhysicalChartParameter := {y | physicalChartParameterNorm y ≤ b * s}
  have hn : Continuous physicalChartParameterNorm := by
    unfold physicalChartParameterNorm
    fun_prop
  have hclosed : IsClosed S := isClosed_le hn continuous_const
  apply (isCompact_closedBall (0 : PhysicalChartParameter) (b * s)).of_isClosed_subset hclosed
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have h (v : ℂ) (hv : ‖v‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) :
      ‖v‖ ≤ b * s := by
    apply le_trans _ hy
    unfold physicalChartParameterNorm
    rw [← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt hv
  change max ‖y.1‖ (max ‖y.2.1‖ ‖y.2.2‖) ≤ b * s
  exact max_le (h y.1 (by nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖])) (max_le
    (h y.2.1 (by nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖])) (h y.2.2 (by nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖])))

private theorem dressedDispersion_centers_continuous
    (F : DressedDispersionSourceExactZeroFamily) :
    Continuous (fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionPlusCenter (F.physicalSetup y)) ∧
    Continuous (fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionMinusCenter (F.physicalSetup y)) := by
  have hplus : Continuous (fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionPlusCenter (F.physicalSetup y)) := by
    exact Complex.lipschitz_equivRealProd.continuous.comp
      (dressedDispersionSourceFamily_plusPoint_continuous F.toSmall.toSourceFamily)
  refine ⟨hplus, (continuous_neg.comp hplus).congr fun y => ?_⟩
  simp [physicalDispersionMinusCenter, physicalDispersionPlusCenter, physicalDispersionPoint,
    physicalDispersionPlusPoint]

/-- The physical dressed symbol is jointly continuous before projection onto the Fourier
torus. The two cutoff corrections extend continuously across the chart seams since their
common support radius is strictly less than π (§5.4.3 [`sec:physical-matching`]). -/
theorem rgPhysicalDressedDispersion_jointContinuous (F : DressedDispersionSourceExactZeroFamily) :
    Continuous (fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      physicalDressedDispersion (F.physicalSetup z.1) z.2) := by
  let Y := DressedSourceParameter F.s₀.1 F.bStar
  let P : Y → PhysicalDispersionSetup := F.physicalSetup
  let C := dressedSourceChartControl F.source
  let R := C.matrixBound * F.s₀.1
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hs := F.toSmall.s₀_small.trans (dressedDispersionSourceSmallScale_spec F.source).2.1
  have hb := F.toSmall.bStar_small.trans (dressedDispersionSourceSmallScale_spec F.source).2.1
  have hR : 0 ≤ R := mul_nonneg C.matrixBound_pos.le F.s₀.property.le
  have hRpi : R < Real.pi := by
    have hscale := hs.trans (dressedSourceContinuityEpsilon_support_scale F.source)
    have hden : 0 < C.matrixBound + 1 := by linarith [C.matrixBound_pos]
    have h := (le_div_iff₀ hden).mp hscale
    change F.s₀.1 * (C.matrixBound + 1) ≤ Real.pi at h
    dsimp [R]
    nlinarith [F.s₀.property]
  let cut (z : Y × (ℝ × ℝ)) : ℂ := physicalDispersionAdaptedCutoff (P z.1) z.2
  have hcut : Continuous cut :=
    Complex.ofRealCLM.continuous.comp F.toSmall.adaptedCutoff_jointContinuous
  let jet (z : Y × (ℝ × ℝ)) := physicalDispersionJetPlus (P z.1) z.2
  have hjet : Continuous jet := by
    change Continuous (fun z : Y × (ℝ × ℝ) =>
      (F.s₀.1 : ℂ) * z.1.val.1 + z.1.val.2.1 * (z.2.1 : ℂ) + z.1.val.2.2 * (z.2.2 : ℂ))
    have hy : Continuous (fun z : Y × (ℝ × ℝ) => (z.1.val : PhysicalChartParameter)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.mul hy.fst).add
      (hy.snd.fst.mul (Complex.continuous_ofReal.comp continuous_snd.fst))).add
      (hy.snd.snd.mul (Complex.continuous_ofReal.comp continuous_snd.snd))
  let reflect (z : Y × (ℝ × ℝ)) : Y × (ℝ × ℝ) := (z.1, -z.2)
  have hreflect : Continuous reflect := continuous_fst.prodMk (continuous_neg.comp continuous_snd)
  let jetMinus (z : Y × (ℝ × ℝ)) := physicalDispersionJetMinus (P z.1) z.2
  have hjetMinus : Continuous jetMinus := continuous_star.comp (hjet.comp hreflect)
  have hzero (y : Y) (q : ℝ × ℝ) (hq : R < momentumNorm q) : cut (y, q) = 0 := by
    change (physicalDispersionAdaptedCutoff (P y) q : ℂ) = 0
    by_contra h
    have hne : physicalDispersionAdaptedCutoff (P y) q ≠ 0 := by
      intro he
      exact h (by simp [he])
    have hchart : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q ≠ 0 := by
      have he := dressedDispersionSourceFamilySetup_cutoff_eq F.toSmall.toSourceFamily y q
      exact fun hz => hne (he.trans hz)
    exact (not_le_of_gt hq) (C.plusSupport F.s₀.1 F.s₀.property (hs.trans hε.2.1)
      F.bStar F.bStar_pos (hb.trans hε.2.1) y.1 y.2 q hchart)
  obtain ⟨hp, hm⟩ := dressedDispersion_centers_continuous F
  have hp' := continuous_periodizedLocalCorrection_of_support _ hp
    (fun z => cut z * jet z) (hcut.mul hjet) R hR hRpi
    (fun y q hq => by rw [hzero y q hq, zero_mul])
  have hm' := continuous_periodizedLocalCorrection_of_support _ hm
    (fun z => cut z * jetMinus z) (hcut.mul hjetMinus) R hR hRpi
    (fun y q hq => by rw [hzero y q hq, zero_mul])
  have hbare : Continuous (fun z : Y × (ℝ × ℝ) => (P z.1).mu z.2) :=
    F.source.bareMomentumGevreyTwo.1.continuous.comp continuous_snd
  exact (hbare.sub hp').sub hm'

private theorem rgFourierProjection_openQuotientMap : IsOpenQuotientMap rgFourierProjection := by
  let Q := AddCircle (2 * Real.pi)
  have hop : IsOpenMap (fun x : ℝ => (x : Q)) := QuotientAddGroup.isOpenMap_coe
  have hcont : Continuous (fun x : ℝ => (x : Q)) := continuous_quotient_mk'
  exact ⟨rgFourierProjection_surjective, hcont.prodMap hcont, hop.prodMap hop⟩

/-- Joint continuity of the moving matched symbol on the Fourier torus
(§5.4.3 [`sec:physical-matching`]). -/
theorem rgDressedFourierDispersion_jointContinuous (F : DressedDispersionSourceExactZeroFamily) :
    Continuous (fun z : DressedSourceParameter F.s₀.1 F.bStar × FourierTorus =>
      rgDressedFourierDispersion (F.physicalSetup z.1) z.2) := by
  apply (IsOpenQuotientMap.id.prodMap rgFourierProjection_openQuotientMap).isQuotientMap.continuous_iff.mpr
  apply (rgPhysicalDressedDispersion_jointContinuous F).congr
  intro z
  change physicalDressedDispersion (F.physicalSetup z.1) z.2 =
    rgDressedFourierDispersion (F.physicalSetup z.1) (rgFourierProjection z.2)
  exact (rgDressedFourierDispersion_projection _ _).symm

/-- The lower comparison to the nearer zero holds with one constant throughout the source
parameter ball of a fixed matched family. Compactness pays the region outside the two
uniform simple-zero neighborhoods (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedFourierDispersion_globalLower_uniform (F : DressedDispersionSourceExactZeroFamily) :
    ∃ c : ℝ, 0 < c ∧ ∀ (y : DressedSourceParameter F.s₀.1 F.bStar) (q : FourierTorus),
      let P := F.physicalSetup y
      let p₁ := rgFourierProjection (physicalDispersionPlusCenter P)
      let p₂ := rgFourierProjection (physicalDispersionMinusCenter P)
      c * min (dist q p₁) (dist q p₂) ≤ ‖rgDressedFourierDispersion P q‖ := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let Y := DressedSourceParameter F.s₀.1 F.bStar
  let : CompactSpace Y := dressedSourceParameter_compactSpace F.s₀.1 F.bStar
  let D (z : Y × FourierTorus) := rgDressedFourierDispersion (F.physicalSetup z.1) z.2
  let p₁ (y : Y) := rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup y))
  let p₂ (y : Y) := rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup y))
  let g (z : Y × FourierTorus) := min (dist z.2 (p₁ z.1)) (dist z.2 (p₂ z.1))
  obtain ⟨hp₁, hp₂⟩ := dressedDispersion_centers_continuous F
  have hproj := rgFourierProjection_openQuotientMap.continuous
  have hg : Continuous g :=
    (continuous_snd.dist (hproj.comp (hp₁.comp continuous_fst))).min
      (continuous_snd.dist (hproj.comp (hp₂.comp continuous_fst)))
  have hg₀ (z : Y × FourierTorus) : 0 ≤ g z := le_min dist_nonneg dist_nonneg
  obtain ⟨r,c,hr,hc,hloc⟩ := rgDressedFourierDispersion_localLower F
  have hnear (z : Y × FourierTorus) (hz : g z < r) : c * g z ≤ ‖D z‖ := by
    rcases le_total (dist z.2 (p₁ z.1)) (dist z.2 (p₂ z.1)) with h | h
    · dsimp only [g] at hz ⊢
      rw [min_eq_left h] at hz ⊢
      exact hloc z.1 z.2 (p₁ z.1) (Or.inl rfl) hz
    · dsimp only [g] at hz ⊢
      rw [min_eq_right h] at hz ⊢
      exact hloc z.1 z.2 (p₂ z.1) (Or.inr rfl) hz
  let S := {z | r ≤ g z}
  by_cases hS : S.Nonempty
  · have hSc : IsCompact S := (isClosed_le continuous_const hg).isCompact
    have hD : Continuous D := rgDressedFourierDispersion_jointContinuous F
    obtain ⟨z₀, hz₀, hmin⟩ := hSc.exists_isMinOn hS hD.norm.continuousOn
    have hne : D z₀ ≠ 0 := by
      intro hz
      change r ≤ g z₀ at hz₀
      rcases (rgDressedFourierDispersion_zero_iff F z₀.1 z₀.2).mp hz with h | h
      · change z₀.2 = p₁ z₀.1 at h
        have hzero : g z₀ = 0 := by simp [g, h]
        exact hr.not_ge (hzero ▸ hz₀)
      · change z₀.2 = p₂ z₀.1 at h
        have hzero : g z₀ = 0 := by simp [g, h]
        exact hr.not_ge (hzero ▸ hz₀)
    obtain ⟨zmax, _, hmax⟩ :=
      (isCompact_univ : IsCompact (univ : Set (Y × FourierTorus))).exists_isMaxOn
        ⟨z₀, trivial⟩ hg.continuousOn
    let L := g zmax + 1
    have hL : 0 < L := by dsimp [L]; linarith [hg₀ zmax]
    let a := min c (‖D z₀‖ / L)
    refine ⟨a, lt_min hc (div_pos (norm_pos_iff.mpr hne) hL), fun y q => ?_⟩
    let z := (y,q)
    change a * g z ≤ ‖D z‖
    by_cases hz : z ∈ S
    · calc
        a * g z ≤ (‖D z₀‖ / L) * g z :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (hg₀ z)
        _ ≤ (‖D z₀‖ / L) * L :=
          mul_le_mul_of_nonneg_left ((hmax (mem_univ z)).trans (by dsimp [L]; linarith))
            (div_nonneg (norm_nonneg _) hL.le)
        _ = ‖D z₀‖ := div_mul_cancel₀ _ hL.ne'
        _ ≤ ‖D z‖ := hmin hz
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hg₀ z)).trans (hnear z (lt_of_not_ge hz))
  · exact ⟨c, hc, fun y q => hnear (y,q) (lt_of_not_ge fun h => hS ⟨(y,q), h⟩)⟩

end TiltedIsing.Impl.Transfer
