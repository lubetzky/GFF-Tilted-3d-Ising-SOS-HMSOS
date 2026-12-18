-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointMixing
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointEstimates
public import TiltedIsing.Impl.Probability.JointLimit
import Mathlib.Probability.Kernel.CondDistrib

/-! # Finite kernel approximation on translated chart coordinates

A finite family of translated chart queries is a measurable readout of
one finite family of complete lists. Total variation contracts through
this readout, so the source approximation applies to the translation
action in Lemma 6.7 [`lem:joint-limit`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory ProbabilityTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical Topology TiltedIsing.Impl.Transfer
noncomputable section

local notation "ShiftGroup" => Multiplicative HexCoord
local notation "Sites" => Finset HexVertex × HexCoord
local notation "Edges" => HexVertex × HexVertex
local notation "Record" => (Sites → HmsosCommonMarkedList) × (Edges → Bool)
local notation "Raw" => HmsosCommonDecoration × (Edges → Bool)

/-- Convert the physical translation to sorting coordinates. -/
def hmsosJointChartShift (z : HexCoord) : HexCoord := (z.2 - z.1, -z.1)
/-- The complete-list window read by a site in its translated chart. -/
def hmsosJointChartWindow (i : Sites) : Finset HexVertex :=
  i.1.image (translateHex (hmsosJointChartShift i.2))

/-- Reindex and translate one complete-list field into all chart coordinates. -/
def hmsosJointChartRead (s : HmsosCommonDecoration) (i : Sites) : HmsosCommonMarkedList :=
  hmsosCommonMarkedSpatialShift (hmsosJointChartShift i.2) (s (hmsosJointChartWindow i))

private theorem hmsosJointChartRead_measurable : Measurable hmsosJointChartRead :=
  Measurable.of_eval fun i => (measurable_of_countable
    (hmsosCommonMarkedSpatialShift (hmsosJointChartShift i.2))).comp (measurable_pi_apply _)

/-- The translated chart record, retaining the same reference coordinates. -/
def hmsosJointChartMap : Raw → Record :=
  Prod.map hmsosJointChartRead id

theorem hmsosJointChartMap_measurable : Measurable hmsosJointChartMap :=
  (hmsosJointChartRead_measurable.comp measurable_fst).prodMk measurable_snd

/-- The finite chart readout restricted to the needed source lists. -/
def hmsosJointChartVector (S : Finset Sites) (s : S.image hmsosJointChartWindow → HmsosCommonMarkedList)
    (i : S) : HmsosCommonMarkedList :=
  hmsosCommonMarkedSpatialShift (hmsosJointChartShift i.val.2)
    (s ⟨hmsosJointChartWindow i.val, Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩)

private theorem hmsosJointChartVector_measurable (S : Finset Sites) : Measurable (hmsosJointChartVector S) :=
  measurable_of_countable _

private theorem chartConditional_ae (P : Measure Raw) [IsProbabilityMeasure P]
    (S : Finset Sites) :
    letI : IsProbabilityMeasure (P.map hmsosJointChartMap) :=
      (Measure.isProbabilityMeasure_map_iff hmsosJointChartMap_measurable.aemeasurable).2 inferInstance
    jointLimitConditional (P.map hmsosJointChartMap) S =ᵐ[P.map Prod.snd]
      (jointLimitConditional P (S.image hmsosJointChartWindow)).map (hmsosJointChartVector S) := by
  let : IsProbabilityMeasure (P.map hmsosJointChartMap) :=
    (Measure.isProbabilityMeasure_map_iff hmsosJointChartMap_measurable.aemeasurable).2 inferInstance
  let A := S.image hmsosJointChartWindow
  let X : Raw → (Edges → Bool) := Prod.snd
  let Y : Raw → (A → HmsosCommonMarkedList) := A.restrict ∘ Prod.fst
  let Z : Record → (S → HmsosCommonMarkedList) := S.restrict ∘ Prod.fst
  have hY : Measurable Y := (Finset.measurable_restrict A).comp measurable_fst
  have hZ : Measurable Z := (Finset.measurable_restrict S).comp measurable_fst
  have he : Z ∘ hmsosJointChartMap = hmsosJointChartVector S ∘ Y := by rfl
  have hb : (Prod.snd : Record → _) ∘ hmsosJointChartMap = X := rfl
  change condDistrib Z Prod.snd (P.map hmsosJointChartMap) =ᵐ[P.map X]
    (condDistrib Y X P).map (hmsosJointChartVector S)
  have h₁ := condDistrib_map (ν := P) measurable_snd.aemeasurable hZ.aemeasurable
    hmsosJointChartMap_measurable.aemeasurable
  rw [hb, he] at h₁
  exact h₁.trans (condDistrib_comp measurable_snd.aemeasurable hY.aemeasurable
    (hmsosJointChartVector_measurable S))

/-- Pass the joint-limit hypotheses to the site record used by the
geometric translation group. The reference process is unchanged. -/
def hmsosJointSiteHypotheses
    (D : JointLimitHypotheses Edges (Finset HexVertex) Bool HmsosCommonMarkedList) :
    JointLimitHypotheses Edges Sites Bool HmsosCommonMarkedList where
  P k := (D.P k).map hmsosJointChartMap
  probability k :=
    (Measure.isProbabilityMeasure_map_iff hmsosJointChartMap_measurable.aemeasurable).2 (D.probability k)
  baseLimit := D.baseLimit
  baseProbability := D.baseProbability
  baseConverges C η := by
    let E : Set Record := {p | ∀ i ∈ C, p.2 i = η i}
    have hE : MeasurableSet E := by
      have he : E = (C.restrict ∘ (Prod.snd : Record → _)) ⁻¹' {C.restrict η} := by
        ext p
        exact ⟨fun hp => funext (fun x : C => hp x.val x.property),
          fun hp i hi => congrFun hp ⟨i,hi⟩⟩
      rw [he]
      exact (measurableSet_singleton _).preimage
        ((Finset.measurable_restrict C).comp measurable_snd)
    change Tendsto (fun n => ((D.P n).map hmsosJointChartMap) E) atTop _
    simp_rw [Measure.map_apply hmsosJointChartMap_measurable hE]
    exact D.baseConverges C η
  B S r := D.B (S.image hmsosJointChartWindow) r
  K S r := (D.K (S.image hmsosJointChartWindow) r).map (hmsosJointChartVector S)
  markov S r := by
    let := D.markov (S.image hmsosJointChartWindow) r
    exact Kernel.IsMarkovKernel.map _ (hmsosJointChartVector_measurable S)
  delta S r := D.delta (S.image hmsosJointChartWindow) r
  delta_zero S := D.delta_zero (S.image hmsosJointChartWindow)
  annealed S r ε hε := by
    let A := S.image hmsosJointChartWindow
    let B := D.B A r
    let K := D.K A r
    let := D.markov A r
    let t := hmsosJointChartVector S
    have ht := hmsosJointChartVector_measurable S
    filter_upwards [D.annealed A r ε hε] with k hk
    let P := D.P k
    let : IsProbabilityMeasure P := D.probability k
    let Q := P.map hmsosJointChartMap
    let : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff hmsosJointChartMap_measurable.aemeasurable).2 inferInstance
    let J := jointLimitConditional Q S
    let L := K.map t
    let v x := jointLimitTV (J x) (L (B.restrict x))
    have hv : Measurable v := by
      unfold v jointLimitTV
      exact Measurable.tsum fun u =>
        (((Kernel.measurable_coe J (measurableSet_singleton u)).ennreal_toReal).sub
          (((Kernel.measurable_coe L (measurableSet_singleton u)).comp
            (Finset.measurable_restrict B)).ennreal_toReal)).abs
    have ha := ae_of_ae_map measurable_snd.aemeasurable (chartConditional_ae P S)
    change (∫ p : Record, (v ∘ Prod.snd) p ∂P.map hmsosJointChartMap) ≤ _
    rw [integral_map_of_stronglyMeasurable hmsosJointChartMap_measurable
      (hv.comp measurable_snd).stronglyMeasurable]
    let F (p : Raw) := jointLimitTV (jointLimitConditional P A p.2) (K (B.restrict p.2))
    have hF : Measurable F := by
      unfold F jointLimitTV
      exact Measurable.tsum fun u =>
        ((((Kernel.measurable_coe _ (measurableSet_singleton u)).comp
          measurable_snd).ennreal_toReal).sub
          (((Kernel.measurable_coe K (measurableSet_singleton u)).comp
            ((Finset.measurable_restrict B).comp measurable_snd)).ennreal_toReal)).abs
    have hle : ∀ᵐ p : Raw ∂P, v (hmsosJointChartMap p).2 ≤ F p := by
      filter_upwards [ha] with p hp
      change jointLimitTV (J p.2) (L (B.restrict p.2)) ≤ F p
      change J p.2 = ((jointLimitConditional P A).map t) p.2 at hp
      rw [hp, Kernel.map_apply _ ht, show L = K.map t from rfl, Kernel.map_apply _ ht]
      simpa only [Measure.deterministic_comp_eq_map] using
        jointLimitTV_kernel_contraction (jointLimitConditional P A p.2) (K (B.restrict p.2))
          (Kernel.deterministic t ht)
    have hint : Integrable F P := by
      apply Integrable.mono' (integrable_const (2 : ℝ)) hF.aestronglyMeasurable
      filter_upwards with p
      let M := jointLimitConditional P A p.2
      let N := K (B.restrict p.2)
      change ‖jointLimitTV M N‖ ≤ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
      have hmass (μ : Measure (A → HmsosCommonMarkedList)) [IsProbabilityMeasure μ] :
          HasSum (fun x => μ.real {x}) 1 := by
        have h := ENNReal.hasSum_toReal μ.toPMF.tsum_coe_ne_top
        rw [← ENNReal.tsum_toReal_eq (fun x => μ.toPMF.apply_ne_top x), μ.toPMF.tsum_coe] at h
        simpa [Measure.real, Measure.toPMF_apply] using h
      calc
        _ ≤ ∑' x, (M.real {x} + N.real {x}) := by
          apply ((hmass M).summable.sub (hmass N).summable).abs.tsum_le_tsum
          · intro x
            have hM : 0 ≤ M.real {x} := measureReal_nonneg
            have hN : 0 ≤ N.real {x} := measureReal_nonneg
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · exact (hmass M).summable.add (hmass N).summable
        _ = 2 := by simpa only [one_add_one_eq_two] using ((hmass M).add (hmass N)).tsum_eq
    exact (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => tsum_nonneg fun _ => abs_nonneg _) hint hle).trans hk

/-- Mapping to the site record is exactly the map used in the finite
and limiting stationarity formulas. -/
theorem hmsosJointSiteHypotheses_map (D : JointLimitHypotheses Edges
    (Finset HexVertex) Bool HmsosCommonMarkedList) (k : ℕ) :
    (hmsosJointSiteHypotheses D).P k = (D.P k).map
      (hmsosJointLimitSiteRecord ∘ Prod.swap) := rfl

private theorem hmsosJointChartWindow_translate (z : HexCoord) (i : Sites) :
    hmsosJointChartWindow (i.1, i.2 + z) = (hmsosJointChartWindow i).image (translateHex (hmsosJointChartShift z)) := by
  unfold hmsosJointChartWindow
  rw [Finset.image_image]
  apply Finset.image_congr
  intro v _
  apply Prod.ext
  · apply Prod.ext <;> simp [hmsosJointChartShift, translateHex, Prod.add_def] <;> ring
  · rfl

private theorem chartSurfaceConditional_ae (P : Measure Raw) [IsProbabilityMeasure P] :
    letI : IsProbabilityMeasure (P.map hmsosJointChartMap) :=
      (Measure.isProbabilityMeasure_map_iff hmsosJointChartMap_measurable.aemeasurable).2 inferInstance
    jointLimitSurfaceConditional (P.map hmsosJointChartMap) =ᵐ[P.map Prod.snd]
      (jointLimitSurfaceConditional P).map hmsosJointChartRead := by
  have hm : (Prod.snd : Record → _) ∘ hmsosJointChartMap = (Prod.snd : Raw → _) := rfl
  have hf : (Prod.fst : Record → _) ∘ hmsosJointChartMap = hmsosJointChartRead ∘ (Prod.fst : Raw → _) := rfl
  unfold jointLimitSurfaceConditional
  have h₁ := condDistrib_map (ν := P) measurable_snd.aemeasurable measurable_fst.aemeasurable
    hmsosJointChartMap_measurable.aemeasurable
  rw [hm, hf] at h₁
  exact h₁.trans (condDistrib_comp measurable_snd.aemeasurable measurable_fst.aemeasurable
    hmsosJointChartRead_measurable)

private theorem restrict_cast {W W' : Finset (Finset HexVertex)} (h : W = W')
    (s : HmsosCommonDecoration) : h.symm ▸ (W'.restrict s) = W.restrict s := by
  cases h
  rfl

/-- The covariance tests of Lemma 6.7 [`lem:joint-limit`] read two separated vectors
of actual complete lists. Pulling back a bounded cylinder preserves its bound. -/
theorem hmsosJointSiteConditionalMixing_of_estimate
    (D : JointLimitHypotheses Edges (Finset HexVertex) Bool HmsosCommonMarkedList)
    (h : ∀ (U V : Finset (Finset HexVertex)) (M N ε : ℝ), 0 ≤ M → 0 ≤ N → 0 < ε →
      ∀ᶠ z : HexCoord in cofinite, ∀ᶠ k in atTop,
        let Vz := V.image (fun A => A.image (translateHex z))
        letI := D.probability k
        ∀ (f : (U → HmsosCommonMarkedList) → ℝ) (g : (Vz → HmsosCommonMarkedList) → ℝ),
          (∀ X, |f X| ≤ M) → (∀ X, |g X| ≤ N) →
          (∫ p : Raw, |jointLimitCovariance (jointLimitSurfaceConditional (D.P k) p.2)
            (fun X => f (U.restrict X)) (fun X => g (Vz.restrict X))| ∂D.P k) ≤ ε) :
    JointLimitConditionalMixing (G := ShiftGroup) (hmsosJointSiteHypotheses D) := by
  intro f g ε hε
  let U := f.window.image hmsosJointChartWindow
  let V := g.window.image hmsosJointChartWindow
  have hi : Function.Injective (hmsosJointChartShift ∘ (Multiplicative.toAdd : ShiftGroup → HexCoord)) := by
    intro x y he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    apply Multiplicative.toAdd.injective
    change x.toAdd.2 - x.toAdd.1 = y.toAdd.2 - y.toAdd.1 at h₁
    change -x.toAdd.1 = -y.toAdd.1 at h₂
    exact Prod.ext (by omega) (by omega)
  have he := (hi.tendsto_cofinite.eventually (h U V f.bound g.bound ε
    f.bound_nonneg g.bound_nonneg hε))
  filter_upwards [he] with z hz
  let g' := g.reindex (fun i => z⁻¹ • i)
  have hV : g'.window.image hmsosJointChartWindow = V.image (fun A => A.image (translateHex (hmsosJointChartShift z.toAdd))) := by
    have hstep (i : Sites) : hmsosJointChartWindow (z⁻¹ • i) =
        (hmsosJointChartWindow i).image (translateHex (hmsosJointChartShift z.toAdd)) := by
      change hmsosJointChartWindow (i.1, i.2 - (z⁻¹).toAdd) = _
      change hmsosJointChartWindow (i.1, i.2 - (-z.toAdd)) = _
      rw [sub_neg_eq_add]
      exact hmsosJointChartWindow_translate z.toAdd i
    ext W
    simp only [g', V, JointLimitCylinder.reindex, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨i,hi,rfl⟩,hW⟩
      exact ⟨hmsosJointChartWindow i, ⟨i,hi,rfl⟩, (hstep i).symm.trans hW⟩
    · rintro ⟨_, ⟨i,hi,rfl⟩,hW⟩
      exact ⟨z⁻¹ • i, ⟨i,hi,rfl⟩, (hstep i).trans hW⟩
  filter_upwards [hz] with k hk
  dsimp only at hk
  let P := D.P k
  let : IsProbabilityMeasure P := D.probability k
  let Q := P.map hmsosJointChartMap
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hmsosJointChartMap_measurable.aemeasurable).2 inferInstance
  have ha := ae_of_ae_map measurable_snd.aemeasurable (chartSurfaceConditional_ae P)
  let u (p : Record) := |jointLimitCovariance (jointLimitSurfaceConditional Q p.2) f.eval g'.eval|
  have hu : Measurable u := by
    let K := jointLimitSurfaceConditional Q
    have hf := (f.measurable_eval.stronglyMeasurable.integral_kernel (κ := K)).measurable
    have hg := (g'.measurable_eval.stronglyMeasurable.integral_kernel (κ := K)).measurable
    have hfg := ((f.measurable_eval.mul g'.measurable_eval).stronglyMeasurable.integral_kernel
      (κ := K)).measurable
    exact (continuous_abs.measurable.comp (hfg.sub (hf.mul hg))).comp measurable_snd
  change (∫ p : Record, u p ∂Q) ≤ ε
  rw [integral_map_of_stronglyMeasurable hmsosJointChartMap_measurable hu.stronglyMeasurable]
  have hh : (fun p : Raw => u (hmsosJointChartMap p)) =ᵐ[P] fun p =>
      |jointLimitCovariance (jointLimitSurfaceConditional P p.2) (f.eval ∘ hmsosJointChartRead)
        (g'.eval ∘ hmsosJointChartRead)| := by
    filter_upwards [ha] with p hp
    unfold u
    change |jointLimitCovariance (jointLimitSurfaceConditional Q p.2) f.eval g'.eval| = _
    rw [hp, Kernel.map_apply _ hmsosJointChartRead_measurable, jointLimit_covariance_map _
      hmsosJointChartRead hmsosJointChartRead_measurable _ _ f.measurable_eval g'.measurable_eval]
  rw [integral_congr_ae hh]
  let f₀ (s : U → HmsosCommonMarkedList) := f.value (hmsosJointChartVector f.window s)
  let Vz := V.image (fun A => A.image (translateHex (hmsosJointChartShift z.toAdd)))
  let g₀ (s : Vz → HmsosCommonMarkedList) :=
    g'.value (hmsosJointChartVector g'.window (hV.symm ▸ s))
  have hfe : f.eval ∘ hmsosJointChartRead = fun s => f₀ (U.restrict s) := rfl
  have hge : g'.eval ∘ hmsosJointChartRead = fun s => g₀ (Vz.restrict s) := by
    funext s
    have hgV : hV.symm ▸ (Vz.restrict s) = (g'.window.image hmsosJointChartWindow).restrict s :=
      restrict_cast hV s
    change g'.value (hmsosJointChartVector g'.window
        ((g'.window.image hmsosJointChartWindow).restrict s)) = g₀ (Vz.restrict s)
    unfold g₀
    rw [hgV]
  rw [hfe, hge]
  exact hk f₀ g₀ (fun _ => f.bounded _) (fun _ => g'.bounded _)

/-- Weak convergence of the original marked laws gives every finite-atom
limit on the translated chart record. -/
theorem hmsosJointSite_locally_of_tendsto
    (P : ℕ → ProbabilityMeasure HmsosCommonDiagonalData)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (h : Tendsto P atTop (𝓝 Q)) :
    jointLimitLocally (fun k => (P k : Measure _).map hmsosJointLimitSiteRecord)
      ((Q : Measure _).map hmsosJointLimitSiteRecord) := by
  intro S C u
  let t := jointLimitProjection S C ∘ hmsosJointLimitSiteRecord
  have ht : Measurable t := (jointLimitProjection_measurable S C).comp
    hmsosJointLimitSiteRecord_measurable
  let E : Set HmsosCommonDiagonalData := t ⁻¹' {u}
  have hE : IsClopen E := by
    have hc : Continuous t := by
      apply Continuous.prodMk
      · apply continuous_pi
        intro i
        exact (continuous_of_discreteTopology :
          Continuous (hmsosCommonMarkedSpatialShift (hmsosJointChartShift i.val.2))).comp
          ((continuous_apply (hmsosJointChartWindow i.val)).comp continuous_snd)
      · exact continuous_pi fun j => (continuous_apply j.val).comp continuous_fst
    exact (isClopen_discrete _).preimage hc
  have hE' : MeasurableSet E := ht (measurableSet_singleton _)
  have he (R : ProbabilityMeasure HmsosCommonDiagonalData) :
      jointLimitWindowLaw ((R : Measure _).map hmsosJointLimitSiteRecord) S C {u} =
        (R : Measure _) E := by
    unfold jointLimitWindowLaw
    rw [Measure.map_map (jointLimitProjection_measurable S C)
      hmsosJointLimitSiteRecord_measurable, Measure.map_apply ht (measurableSet_singleton _)]
  simp_rw [he]
  have hconv := ENNReal.continuous_coe.continuousAt.tendsto.comp
    (physicalPalm_tendsto_measure_clopen h E hE)
  convert hconv using 1
  · funext k
    exact (ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ _).symm
  · rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

end
end TiltedIsing.Impl.Transfer
end
