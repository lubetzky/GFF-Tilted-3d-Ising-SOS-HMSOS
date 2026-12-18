-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeCalibration
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeCalibration

/-! # Variation convergence of the expanding signed wrapping map -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 TwoBlock

private theorem wrap_eq_reanchor_of_small_relative {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (o : Slots f q) (x : Pos f q)
    (h : ∀ j, ‖x j-x o‖ < L/2) :
    referenceUV_wrapReanchor L o x = referenceUV_reanchor o x ∧
    x ∈ referenceUV_positiveWrap L o := by
  have hLift (u : ℝ) (hu : |u| < L/2) :
      referenceUV_circleCellLift L (u : AddCircle L) = u := by
    have hmem : u ∈ Ioc (-L/2) (-L/2+L) := by
      have hh := abs_lt.mp hu
      exact ⟨by linarith,by linarith⟩
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := L) hmem)
  have hWrap : referenceUV_wrapReanchor L o x = referenceUV_reanchor o x := by
    funext j
    change referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x j-x o)) = x j-x o
    exact Prod.ext (hLift _ ((norm_fst_le (x j-x o)).trans_lt (h j)))
      (hLift _ ((norm_snd_le (x j-x o)).trans_lt (h j)))
  refine ⟨hWrap,?_⟩
  have him : referenceUV_wrapImages L o x = 0 := by
    funext j
    unfold referenceUV_wrapImages
    rw [hWrap]
    simp [referenceUV_reanchor,referenceUV_liftImageIndex]
  simp [referenceUV_positiveWrap,him,referenceUV_liftSign,referenceDensityTorusImageSign]

private theorem wrap_restrict_eq_map_of_box {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (o : Slots f q) (μ : VM f q) (b : ℝ) (hb : b < L/2) :
    let E : Set (Pos f q) := {x | ∀ j, ‖x j-x o‖ ≤ b}
    referenceUV_wrappedCoefficientReanchor L o (μ.restrict E) =
      (μ.restrict E).map (referenceUV_reanchor o) := by
  intro E
  let P := referenceUV_positiveWrap L o
  let F := referenceUV_wrapReanchor L o
  let G : Pos f q → Pos f q := referenceUV_reanchor o
  have hE : MeasurableSet E := by
    rw [show E = ⋂ j : Slots f q, {x : Pos f q | ‖x j-x o‖ ≤ b} by ext x; simp [E]]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (((measurable_pi_apply j).sub (measurable_pi_apply o)).norm) measurable_const
  have hP : MeasurableSet P := referenceUV_positiveWrap_measurable L o
  have hF : Measurable F := referenceUV_wrapReanchor_measurable L o
  have hG : Measurable G := referenceUV_reanchor_measurable o
  have hEq (x) (hx : x ∈ E) : F x = G x ∧ x ∈ P :=
    wrap_eq_reanchor_of_small_relative L o x (fun j => (hx j).trans_lt hb)
  ext A hA
  change (((μ.restrict E).restrict P - (μ.restrict E).restrict Pᶜ).map F) A =
    ((μ.restrict E).map G) A
  rw [VectorMeasure.map_apply _ hF hA,VectorMeasure.map_apply _ hG hA,VectorMeasure.sub_apply]
  rw [VectorMeasure.restrict_apply _ hP (hF hA),
    VectorMeasure.restrict_apply _ hP.compl (hF hA)]
  rw [VectorMeasure.restrict_apply _ hE ((hF hA).inter hP),
    VectorMeasure.restrict_apply _ hE ((hF hA).inter hP.compl),
    VectorMeasure.restrict_apply _ hE (hG hA)]
  have hA₁ : F ⁻¹' A ∩ P ∩ E = G ⁻¹' A ∩ E := by
    ext x
    constructor
    · rintro ⟨⟨hF, _⟩,hx⟩
      refine ⟨?_,hx⟩
      change F x ∈ A at hF
      change G x ∈ A
      rwa [← (hEq x hx).1]
    · rintro ⟨hG,hx⟩
      refine ⟨⟨?_,(hEq x hx).2⟩,hx⟩
      change G x ∈ A at hG
      change F x ∈ A
      rwa [(hEq x hx).1]
  have hA₂ : F ⁻¹' A ∩ Pᶜ ∩ E = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨_,hN⟩,hx⟩
    exact hN (hEq x hx).2
  rw [hA₁,hA₂,VectorMeasure.empty,sub_zero]

/-- At expanding periods a fixed finite signed coefficient wraps in
variation to its ordinary planar reanchoring. This includes atoms and
requires no position density. -/
theorem finiteWindow_wrappedCoefficient_tendsto_reanchor
    {ι : Type*} {l : Filter ι} {f q : ℕ} (L : ι → ℝ)
    (hL : ∀ i, 0 < L i) (hLarge : Tendsto L l atTop)
    (o : Slots f q) (μ : VM f q) [IsFiniteMeasure μ.variation] :
    Tendsto (fun i =>
      let : Fact (0 < L i) := ⟨hL i⟩
      VectorMeasure.etvDist (referenceUV_wrappedCoefficientReanchor (L i) o μ)
        (μ.map (referenceUV_reanchor o))) l (𝓝 0) := by
  classical
  let E (b : ℝ) : Set (Pos f q) := {x | ∀ j, ‖x j-x o‖ ≤ b}
  have hE (b : ℝ) : MeasurableSet (E b) := by
    rw [show E b = ⋂ j : Slots f q, {x : Pos f q | ‖x j-x o‖ ≤ b} by ext x; simp [E]]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (((measurable_pi_apply j).sub (measurable_pi_apply o)).norm) measurable_const
  have hEmpty : (⋂ b : ℝ, (E b)ᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    let b := ∑ j : Slots f q, ‖x j-x o‖
    exact mem_iInter.mp hx b (fun j => Finset.single_le_sum
      (fun k _ => norm_nonneg (x k-x o)) (Finset.mem_univ j))
  have hTail : Tendsto (fun b => μ.variation (E b)ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ.variation)
      (fun b => (hE b).compl.nullMeasurableSet)
      (fun a b hab x hx h => hx (fun j => (h j).trans hab))
      ⟨0,(measure_lt_top μ.variation (E 0)ᶜ).ne⟩
    change Tendsto (fun b => μ.variation (E b)ᶜ) atTop (𝓝 (μ.variation (⋂ b : ℝ, (E b)ᶜ))) at h
    simpa only [hEmpty,measure_empty] using h
  let b (i : ι) := L i/4
  have hb : Tendsto b l atTop := hLarge.atTop_div_const (by norm_num)
  have hTwo := ENNReal.Tendsto.const_mul (hTail.comp hb) (a := 2) (Or.inr (by norm_num))
  rw [mul_zero] at hTwo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTwo (fun _ => zero_le) fun i => ?_
  let : Fact (0 < L i) := ⟨hL i⟩
  let W := referenceUV_wrappedCoefficientReanchor (L i) o
  let G := VectorMeasure.mapGm (M := ℂ) (referenceUV_reanchor o : Pos f q → Pos f q)
  let ν := μ.restrict (E (b i))
  let τ := μ.restrict (E (b i))ᶜ
  have hEq : W ν = G ν := wrap_restrict_eq_map_of_box (L i) o μ (b i) (by unfold b; linarith [hL i])
  have hSplit : ν + τ = μ := VectorMeasure.restrict_add_restrict_compl (hE _)
  have hDiff : W μ - G μ = W τ - G τ := by rw [← hSplit,map_add,map_add,hEq]; abel
  have hτ : τ.variation univ = μ.variation (E (b i))ᶜ := by
    unfold τ
    rw [VectorMeasure.variation_restrict (hE _).compl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  change (W μ-G μ).variation univ ≤ 2 * μ.variation (E (b i))ᶜ
  rw [hDiff,two_mul,← hτ]
  refine (VectorMeasure.variation_sub_le univ).trans ?_
  rw [Measure.add_apply]
  apply add_le_add
  · exact (referenceUV_wrappedCoefficientReanchor_variation_le (L i) o τ univ).trans_eq
      (by rw [Measure.map_apply (referenceUV_wrapReanchor_measurable (L i) o) MeasurableSet.univ,preimage_univ])
  · exact (VectorMeasure.variation_map_le univ).trans_eq
      (by rw [Measure.map_apply (referenceUV_reanchor_measurable o) MeasurableSet.univ,preimage_univ])

/-- If the signed native wrapped rows and the lifted rows have
variation limits along one exhaustion, the native limiting measure
is the planar reanchoring of the lifted limit. -/
theorem finiteWindow_nativeLimit_eq_reanchor_of_wrappedCoefficient_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {f q : ℕ}
    (L : ι → ℝ) (hL : ∀ i, 0 < L i) (hLarge : Tendsto L l atTop)
    (o : Slots f q) (U : ι → VM f q) (V W : VM f q)
    [IsFiniteMeasure V.variation]
    (hU : Tendsto (fun i => VectorMeasure.etvDist (U i) V) l (𝓝 0))
    (hW : Tendsto (fun i =>
      let : Fact (0 < L i) := ⟨hL i⟩
      VectorMeasure.etvDist (referenceUV_wrappedCoefficientReanchor (L i) o (U i)) W) l (𝓝 0)) :
    W = V.map (referenceUV_reanchor o) := by
  have hV := finiteWindow_wrappedCoefficient_tendsto_reanchor L hL hLarge o V
  have h := (hW.add hU).add hV
  simp only [zero_add] at h
  apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
  refine le_antisymm (ge_of_tendsto h (Eventually.of_forall fun i => ?_)) zero_le
  let : Fact (0 < L i) := ⟨hL i⟩
  let a := referenceUV_wrappedCoefficientReanchor (L i) o (U i)
  let b := referenceUV_wrappedCoefficientReanchor (L i) o V
  let c := V.map (referenceUV_reanchor o)
  have hb : VectorMeasure.etvDist a b ≤ VectorMeasure.etvDist (U i) V := by
    simpa only [a,b,one_smul,enorm_one,one_mul] using etvDist_wrap_smul_le (L i) o 1 (U i) V
  change VectorMeasure.etvDist W c ≤
    (VectorMeasure.etvDist a W + VectorMeasure.etvDist (U i) V) + VectorMeasure.etvDist b c
  rw [VectorMeasure.etvDist_comm a W,add_assoc]
  exact (VectorMeasure.etvDist_triangle W a c).trans
    (add_le_add le_rfl ((VectorMeasure.etvDist_triangle a b c).trans (add_le_add hb le_rfl)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
