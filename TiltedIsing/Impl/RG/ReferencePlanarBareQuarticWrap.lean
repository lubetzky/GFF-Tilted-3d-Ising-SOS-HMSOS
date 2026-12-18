-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarBareGaussianFold
public import TiltedIsing.Impl.RG.ReferencePlanarBareQuarticMass
import TiltedIsing.Impl.RG.ReferenceUVTorusBareLift
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledTracePinning
import all TiltedIsing.Impl.RG.ReferencePlanarBareQuarticMass
import Mathlib.Tactic

/-! # Bare quartic folding before weighted variation -/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem bareQuarticSiteSign_eq_one
    (s : ↥(referenceUV_bareSelections 1 0 4)) (j : Fin 4 ⊕ Fin 0) (a : Fin 2 → ℤ × ℤ) :
    referenceUV_liftSign (a ∘ referenceUV_bareOutputSite s) = 1 := by
  let role := referenceUV_bareRole s.val
  have hs := (Finset.mem_filter.mp s.property).2
  let m := firstTreeRoleCount role .fastBlack
  let en := (firstTreeBalancedRoleEnum role hs.1).trans
    (jetKernelOneStepInputEnum (referenceUV_bareDegree 1 0)).symm
  have hc : 2*m + 4 = 4 :=
    referenceUV_bareSelectedCoefficient_count 1 (fun _ => 0) Fin.elim0 s j
  have hm : m = 0 := by omega
  have hp := (Fintype.prod_equiv en
      (fun z => referenceDensityTorusImageSign (a (referenceUV_bareSite (en z))))
      (fun z => referenceDensityTorusImageSign (a (referenceUV_bareSite z)))
      (fun _ => rfl)).trans (referenceUV_bareSiteSign_prod (r := 1) (q := 0) a)
  rw [Fin.prod_univ_add, Fin.prod_univ_add] at hp
  have he : (∏ i : Fin (firstTreeRoleCount role .external),
      referenceDensityTorusImageSign (a (referenceUV_bareSite (en (Fin.natAdd (m+m) i))))) =
      referenceUV_liftSign (a ∘ referenceUV_bareOutputSite s) := by
    apply Fintype.prod_equiv (finCongr hs.2)
    intro i
    simp only [referenceUV_bareRetainedSlot, Function.comp_apply, en,
      Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rfl
  let B (i : Fin m) := referenceDensityTorusImageSign (a (referenceUV_bareSite (en (Fin.castAdd _ (Fin.castAdd m i)))))
  let W (i : Fin m) := referenceDensityTorusImageSign (a (referenceUV_bareSite (en (Fin.castAdd _ (Fin.natAdd m i)))))
  have hOne (g : Fin m → ℂ) : ∏ i, g i = 1 := by
    letI : IsEmpty (Fin m) := ⟨fun i => by have hi := i.isLt; omega⟩
    simp
  change (∏ i, B i) * (∏ i, W i) * _ = 1 at hp
  rw [hOne, hOne, one_mul, he] at hp
  simpa only [one_mul] using hp

/-- Every image sign on a fully retained bare quartic insertion is
paired with the same sign from the other leg of its density. -/
theorem referencePlanar_p115_bareQuartic_positiveWrap
    (L : ℝ) [Fact (0 < L)] (s : ↥(referenceUV_bareSelections 1 0 4))
    (j : Fin 4 ⊕ Fin 0) (x : ReferenceUVBarePositions 1 0) :
    x ∘ referenceUV_bareOutputSite s ∈ referenceUV_positiveWrap L j := by
  let site := referenceUV_bareOutputSite s
  let a (i : Fin 2) := referenceUV_liftImageIndex L (x i - x (site j))
    (referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i - x (site j))))
  change referenceUV_liftSign (a ∘ site) = 1
  exact bareQuarticSiteSign_eq_one s j a

private theorem pinnedPair_integral (m : Measure (ℝ × ℝ)) [SigmaFinite m]
    (a : Fin 2) (F : (Fin 2 → ℝ × ℝ) → ℂ) (hF : Measurable F) :
    (∫ x, F x ∂(Measure.pi fun i => if i = a then Measure.dirac 0 else m)) =
      ∫ z, F (fun i => if i = a then 0 else z) ∂m := by
  fin_cases a
  · have hm : (fun i : Fin 2 => if i = (0 : Fin 2) then Measure.dirac 0 else m) =
        ![Measure.dirac 0, m] := by funext i; fin_cases i <;> rfl
    change (∫ x, F x ∂(Measure.pi fun i => if i = (0 : Fin 2) then Measure.dirac 0 else m)) = _
    rw [hm]
    let f (z : (ℝ × ℝ) × (ℝ × ℝ)) := F (MeasurableEquiv.finTwoArrow.symm z)
    have hf : Measurable f := hF.comp MeasurableEquiv.finTwoArrow.symm.measurable
    calc
      _ = ∫ z, f z ∂(Measure.dirac 0).prod m := by
        simpa only [f, MeasurableEquiv.symm_apply_apply] using
          (measurePreserving_finTwoArrow_vec (Measure.dirac 0) m).integral_comp' f
      _ = _ := by
        have hmap : Measurable (Prod.mk (0 : ℝ × ℝ) : (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) :=
          measurable_const.prodMk measurable_id
        rw [Measure.dirac_prod, integral_map hmap.aemeasurable hf.aestronglyMeasurable]
        congr 1
        dsimp only [f]
        funext z
        apply congrArg F
        funext i
        fin_cases i <;> rfl
  · have hm : (fun i : Fin 2 => if i = (1 : Fin 2) then Measure.dirac 0 else m) =
        ![m, Measure.dirac 0] := by funext i; fin_cases i <;> rfl
    change (∫ x, F x ∂(Measure.pi fun i => if i = (1 : Fin 2) then Measure.dirac 0 else m)) = _
    rw [hm]
    let f (z : (ℝ × ℝ) × (ℝ × ℝ)) := F (MeasurableEquiv.finTwoArrow.symm z)
    have hf : Measurable f := hF.comp MeasurableEquiv.finTwoArrow.symm.measurable
    calc
      _ = ∫ z, f z ∂m.prod (Measure.dirac 0) := by
        simpa only [f, MeasurableEquiv.symm_apply_apply] using
          (measurePreserving_finTwoArrow_vec m (Measure.dirac 0)).integral_comp' f
      _ = _ := by
        have hmap : Measurable (fun x : ℝ × ℝ => (x, (0 : ℝ × ℝ))) :=
          measurable_id.prodMk measurable_const
        rw [Measure.prod_dirac, integral_map hmap.aemeasurable hf.aestronglyMeasurable]
        congr 1
        dsimp only [f]
        funext z
        apply congrArg F
        funext i
        fin_cases i <;> rfl

private theorem bareQuartic_pair_integral (L : ℝ) [Fact (0 < L)]
    (m : Measure (ℝ × ℝ)) [SigmaFinite m]
    (s : ↥(referenceUV_bareSelections 1 0 4)) (j : Fin 4 ⊕ Fin 0)
    (S : Set ((Fin 4 ⊕ Fin 0) → ℝ × ℝ)) (hS : MeasurableSet S)
    (V : ℝ × ℝ → ℂ) (hV : Measurable V) (heven : ∀ x, V (-x) = V x)
    (c : ℂ) :
    let site := referenceUV_bareOutputSite s
    let a := site j
    let F (z : ReferenceUVSquareTorus L) :=
      S.indicator (fun _ => c)
        (fun i => if site i = a then 0 else referenceUV_squareCellLift L z)
    (∫ x : Fin 2 → ℝ × ℝ,
      ((referenceUV_wrapReanchor L j ∘ (fun x => x ∘ site)) ⁻¹' S).indicator
        (fun x => V (x 0-x 1) * c) x
        ∂(Measure.pi fun i => if i = a then Measure.dirac 0 else m)) =
      ∫ z, V z * F (referenceUV_toSquareTorus L z) ∂m := by
  classical
  intro site a F
  let out := referenceUV_wrapReanchor L j ∘ (fun x : Fin 2 → ℝ × ℝ => x ∘ site)
  have hout : Measurable out := (referenceUV_wrapReanchor_measurable L j).comp
    (Measurable.of_eval fun i => measurable_pi_apply (site i))
  have hi : Measurable ((out ⁻¹' S).indicator (fun x => V (x 0-x 1) * c)) :=
    ((hV.comp ((measurable_pi_apply (0 : Fin 2)).sub (measurable_pi_apply (1 : Fin 2)))).mul_const c).indicator (hout hS)
  change (∫ x, (out ⁻¹' S).indicator (fun x => V (x 0-x 1) * c) x
      ∂(Measure.pi fun i => if i = a then Measure.dirac 0 else m)) = _
  rw [pinnedPair_integral m a _ hi]
  apply integral_congr_ae
  filter_upwards with z
  let x (i : Fin 2) := if i = a then 0 else z
  have hpoint : out x =
      (fun i => if site i = a then 0 else referenceUV_squareCellLift L (referenceUV_toSquareTorus L z)) := by
    funext i
    change referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x (site i)-x a)) = _
    by_cases h : site i = a
    · rw [h, sub_self, ite_eq_left rfl]
      have hz : referenceUV_toSquareTorus L (0 : ℝ × ℝ) = 0 := by
        simp [referenceUV_toSquareTorus]
      rw [hz, referenceUV_squareCellLift_zero]
    · simp [x, h]
  have hv : V (x 0-x 1) = V z := by
    have htwo : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases htwo a with h | h <;> simp [x, h, heven]
  change (out ⁻¹' S).indicator (fun x => V (x 0-x 1) * c) x = _
  rw [indicator_apply, hv]
  change (if out x ∈ S then V z * c else 0) = _
  rw [hpoint]
  simp only [F, indicator_apply]
  split_ifs <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- The wrapped contribution of a fully retained bare selection is the
same on the square torus and on the plane. The argument tests measurable
sets, so it includes the collision measures of each density pair. -/
theorem referencePlanar_p115_bareQuartic_selected_wrap_eq
    (w R : ℝ) (hw : 0 < w) (hR : 0 < R) (hR₁ : 1 ≤ R)
    (M : ℕ) (h : ℤ) (N : ℕ) (hM : h+(N : ℤ) ≤ M)
    (s : ↥(referenceUV_bareSelections 1 0 4)) (j : Fin 4 ⊕ Fin 0) :
    let L := w*R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    wrap ((referenceUV_bareSelectedCoefficient L
        (referencePlanar_widthTorusPotential R w hR hw) Fin.elim0 s j).anchoredLog L hL M h N j) =
      wrap (referencePlanar_widthSelectedLog w Fin.elim0 s j h N) := by
  classical
  intro L hL wrap
  letI : Fact (0 < R) := ⟨hR⟩
  letI : Fact (0 < L) := ⟨hL⟩
  have hwL : w ≤ L := by simpa [L] using mul_le_mul_of_nonneg_left hR₁ hw.le
  rw [referencePlanar_widthAnchoredLog_eq_lifted w R hw hR hR₁ M h N]
  let site := referenceUV_bareOutputSite s
  let a := site j
  let pin := referencePlanar_barePinnedMeasure a
  let W := referenceUV_wrapReanchor L j
  let out (x : Fin 2 → ℝ × ℝ) := x ∘ site
  let c := bareQuarticConstant s j
  let T := referencePlanar_widthLiftedDensity w L hL M h N Fin.elim0 s j
  let P := referencePlanar_widthSelectedDensity w Fin.elim0 s j h N
  have hW := referenceUV_wrapReanchor_measurable L j
  have hout : Measurable out := Measurable.of_eval fun i => measurable_pi_apply (site i)
  let pos := referenceUV_positiveWrap L j
  have hpos := referenceUV_positiveWrap_measurable L j
  have hpre : out ⁻¹' pos = univ := Set.eq_univ_of_forall
    (referencePlanar_p115_bareQuartic_positiveWrap L s j)
  have ht := referencePlanar_widthLiftedDensity_integrable w L hw hL hwL M h N Fin.elim0 s j
  have hp := (referencePlanar_widthSelection_tendsto w hw M h N hM Fin.elim0 s j).1
  let μT := pin.withDensityᵥ T
  let μP := pin.withDensityᵥ P
  change wrap (μT.map (referenceUV_reanchor j ∘ out)) =
    wrap (μP.map (referenceUV_reanchor j ∘ out))
  have hcompose (μ : VectorMeasure (Fin 2 → ℝ × ℝ) ℂ) :
      μ.map (referenceUV_reanchor j ∘ out) = (μ.map out).map (referenceUV_reanchor j) := by
    ext S hS
    have hr : Measurable (referenceUV_reanchor j :
        ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) → ((Fin 4 ⊕ Fin 0) → ℝ × ℝ)) :=
      referenceUV_reanchor_measurable j
    rw [VectorMeasure.map_apply _ (hr.comp hout) hS, VectorMeasure.map_apply _ hr hS,
      VectorMeasure.map_apply _ hout (hr hS)]
    rfl
  simp only [hcompose]
  simp only [wrap, referenceUV_wrappedCoefficientReanchor_map_reanchor]
  ext S hS
  have hmap (μ : VectorMeasure (Fin 2 → ℝ × ℝ) ℂ) :
      (referenceUV_wrappedCoefficientReanchor L j (μ.map out)) S = μ ((W ∘ out) ⁻¹' S) := by
    change (((μ.map out).restrict pos - (μ.map out).restrict posᶜ).map W) S = _
    rw [VectorMeasure.map_apply _ hW hS, sub_apply,
      VectorMeasure.restrict_apply _ hpos (hW hS),
      VectorMeasure.restrict_apply _ hpos.compl (hW hS),
      VectorMeasure.map_apply _ hout ((hW hS).inter hpos),
      VectorMeasure.map_apply _ hout ((hW hS).inter hpos.compl)]
    dsimp only [pos] at hpre
    simp only [W, Set.preimage_inter, Set.preimage_compl, hpre, Set.inter_univ, Set.compl_univ,
      Set.inter_empty, VectorMeasure.empty, sub_zero, Set.preimage_comp]
  rw [hmap, hmap]
  have hs' := (hW.comp hout) hS
  rw [withDensityᵥ_apply ht hs', withDensityᵥ_apply hp hs',
    ← integral_indicator hs', ← integral_indicator hs']
  let central := referencePlanar_centralConfigs L a
  have hcset : MeasurableSet central := by
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet
  have hb (V : ℝ × ℝ → ℂ) (x : Fin 2 → ℝ × ℝ) :
      referencePlanar_barePotential (r := 1) (q := 0) V x = V (x 0-x 1) := by
    simp [referencePlanar_barePotential, referenceUV_barePair]
  let V := referencePlanar_widthPeriodicLift w L
  let U := referencePlanar_widthPotential w
  have heT : T = central.indicator (fun x => V (x 0-x 1) * c) := by
    unfold T referencePlanar_widthLiftedDensity
    simp only [bareQuarticBandLogDensity_eq_constant, hb, V, c, central, a, site]
  have heP : P = fun x => U (x 0-x 1) * c := by
    unfold P referencePlanar_widthSelectedDensity
    simp only [bareQuarticBandLogDensity_eq_constant, hb, U, c]
  change (∫ x, ((W ∘ out) ⁻¹' S).indicator T x ∂pin) =
    (∫ x, ((W ∘ out) ⁻¹' S).indicator P x ∂pin)
  rw [heT, heP]
  let A := (W ∘ out) ⁻¹' S
  let fn (x : Fin 2 → ℝ × ℝ) := V (x 0-x 1) * c
  have heind : A.indicator (central.indicator fn) = central.indicator (A.indicator fn) := by
    funext x
    by_cases hA : x ∈ A <;> by_cases hC : x ∈ central <;> simp [hA, hC]
  change (∫ x, A.indicator (central.indicator fn) x ∂pin) = _
  rw [heind, integral_indicator hcset]
  change (∫ x, ((W ∘ out) ⁻¹' S).indicator (fun x => V (x 0-x 1) * c) x
      ∂(referencePlanar_barePinnedMeasure a).restrict (referencePlanar_centralConfigs L a)) = _
  rw [← referencePlanar_torusPinned_eq_restrict]
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hVr : V = referencePlanar_widthTorusPotential R w hR hw ∘ referenceUV_toSquareTorus L :=
    (referencePlanar_widthTorusPotential_lift R w hR hw).symm
  have hVm : Measurable V := by
    rw [hVr]
    exact (hpot R hR hR₁).continuous.measurable.comp (referenceUV_toSquareTorus_measurable _)
  have hVe (x : ℝ × ℝ) : V (-x) = V x := by
    rw [hVr]
    have hn : referenceUV_toSquareTorus L (-x) = -referenceUV_toSquareTorus L x := by
      simp [referenceUV_toSquareTorus]
    simp only [Function.comp_apply, hn, (hpot R hR hR₁).even]
  have hUm : Measurable U := by
    have he : U = fun x : ℝ × ℝ =>
        (((w^2)⁻¹ * Real.pi⁻¹ * Real.exp (-((x.1^2+x.2^2)/w^2)) : ℝ) : ℂ) := by
      funext x
      exact referencePlanar_dilatedGaussian_formula w x
    rw [he]
    fun_prop
  have hUe (x : ℝ × ℝ) : U (-x) = U x := by
    simp [U, referencePlanar_widthPotential, referencePlanar_dilatedGaussian_formula]
  let m := (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (L/2))
  let F (z : ReferenceUVSquareTorus L) :=
    S.indicator (fun _ => c) (fun i => if site i = a then 0 else referenceUV_squareCellLift L z)
  have hF : Measurable F := by
    apply (measurable_const.indicator hS).comp
    apply Measurable.of_eval
    intro i
    by_cases h : site i = a
    · simp [h]
    · simpa only [ite_eq_right h] using referenceUV_squareCellLift_measurable L
  have hFb (z : ReferenceUVSquareTorus L) : ‖F z‖ ≤ ‖c‖ := by
    unfold F
    rw [indicator_apply]
    split_ifs <;> simp
  change (∫ x, ((W ∘ out) ⁻¹' S).indicator (fun x => V (x 0-x 1) * c) x
      ∂(Measure.pi fun i => if i = a then Measure.dirac 0 else m)) =
    (∫ x, ((W ∘ out) ⁻¹' S).indicator (fun x => U (x 0-x 1) * c) x ∂pin)
  rw [bareQuartic_pair_integral L m s j S hS V hVm hVe c,
    show pin = Measure.pi (fun i => if i = a then Measure.dirac 0 else volume) from rfl,
    bareQuartic_pair_integral L volume s j S hS U hUm hUe c]
  exact referencePlanar_p115_bareGaussian_integral_fold w L hw hwL F hF _ hFb

end TiltedIsing.Impl.RG
