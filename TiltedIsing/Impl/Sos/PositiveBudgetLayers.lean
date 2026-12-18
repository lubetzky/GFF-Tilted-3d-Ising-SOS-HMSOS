-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveBudgetFamilyBound
public import TiltedIsing.Impl.Sos.PositiveBudgetWindowBounds

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

/-- Sum an injectively encoded collection of actual layers by the full quotient activity gas.
This only discards the retained candidate restrictions, and does not discard any weights. -/
theorem sosBudget_layerSum_le_axisGas
    {ι : Type*} {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (σ : Cube → Bool)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (t : ℝ) (weight : ι → ENNReal)
    (enc : ι → {F : Finset (SosAxisQuotientDefectCode i h) //
      sosQuotientAxisFamilySeparated F ∧ ∀ c ∈ F,
        sosBudgetAxisFootprint n Θ₁ Θ₂ i σ
          (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h c.state) ⊆ W})
    (hinj : Function.Injective enc)
    (hw : ∀ a, weight a = ∏ c ∈ (enc a).1,
      ENNReal.ofReal (quotientFiberBoltzmannWeight t
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h c.state)) :
    (∑' a, weight a) ≤
      ∑ F ∈ (sosBudgetAxisSupports n Θ₁ Θ₂ i σ W).powerset.filter
          QuotientActualSupportsCompatible,
        ∏ D ∈ F, quotientDefectActivity t (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
          h (D : Set _) := by
  classical
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let S := sosBudgetAxisSupports n Θ₁ Θ₂ i σ W
  let allowed : Set (TransverseQuotientSites Q) → Prop := fun D =>
    sosBudgetAxisFootprint n Θ₁ Θ₂ i σ D ⊆ W
  have hv (c : SosAxisQuotientDefectCode i h)
      (hc : allowed (quotientFiberDefectSupport Q h c.state)) :
      quotientFiberDefectSupportFinset Q h c.state ∈ S := by
    letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
    letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
    apply Finset.mem_filter.mpr
    rw [quotientFiberDefectSupportFinset_coe_eq]
    refine ⟨?_, hc⟩
    apply (mem_quotientBudgetSupports Q Finset.univ _).mpr
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := c.supportNonempty
      exact ⟨v, by simpa [quotientFiberDefectSupportFinset] using hv⟩
    · rw [quotientFiberDefectSupportFinset_coe_eq]
      exact c.supportConnected
  calc
    _ = ∑' a, ∏ c ∈ (enc a).1,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h c.state) := tsum_congr hw
    _ ≤ ∑' F : {F : Finset (SosAxisQuotientDefectCode i h) //
        sosQuotientAxisFamilySeparated F ∧
        ∀ c ∈ F, allowed (quotientFiberDefectSupport Q h c.state)},
        ∏ c ∈ F.1, ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h c.state) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj
        (fun F => ∏ c ∈ F.1, ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h c.state))
    _ ≤ _ := sosBudget_quotientFamilySum_le_activityGas h t S allowed hv

/-- Conditional inner histories have the first-fiber window bound, with the intermediate
replacement area `|W| + E₁` and constants independent of the reference and all periods. -/
theorem sosBudget_actualLayerBounds :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ (t : ℝ), t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1)
        (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
          (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
            (sosOuterSurfaceReference φ hφ)))),
      ((∑' O : {O : SosOuterHistoryLayer φ hφ // sosOuterHistoryLayerAllowed φ hφ O W},
        ENNReal.ofReal (Real.exp (-t *
          ((TiltedIsing.isingEnergy n O.1.intermediate : ℝ) - TiltedIsing.isingEnergy n φ.1)))) ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.ncard : ℝ)))) ∧
      ∀ O : SosOuterHistoryLayer φ hφ, sosOuterHistoryLayerAllowed φ hφ O W →
        (∑' I : SosInnerHistoryLayer O,
          if sosInnerHistoryLayerAllowed φ hφ W O I then
            ENNReal.ofReal (Real.exp (-t *
              ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
                TiltedIsing.isingEnergy n O.intermediate))) else 0) ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) *
            ((W.ncard : ℝ) +
              ((TiltedIsing.isingEnergy n O.intermediate : ℝ) -
                TiltedIsing.isingEnergy n φ.1)))) := by
  obtain ⟨C, t₀, hC, hbound⟩ := sosBudget_axisSupportGas_bound
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ W
  classical
  let P := sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W
  have hP : P.Finite := (interfaceQuotientFaces_finite_area n Θ₁ Θ₂
    (Classical.choose φ.2) φ.1 (Classical.choose_spec φ.2)).1.subset
      (sosOuterPhysicalWindow_subset_reference (sosOuterSurfaceReference φ hφ) W)
  constructor
  · let A := {O : SosOuterHistoryLayer φ hφ // sosOuterHistoryLayerAllowed φ hφ O W}
    let enc (O : A) : {F : Finset (SosAxisQuotientDefectCode 0 (sosOuterLayerQuotientHeight φ)) //
        sosQuotientAxisFamilySeparated F ∧ ∀ c ∈ F,
          sosBudgetAxisFootprint n Θ₁ Θ₂ 0 φ.1
            (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
              (sosOuterLayerQuotientHeight φ) c.state) ⊆ P} := by
      refine ⟨(sosBudgetOuterQuotientFamily O.1).1,
        (sosBudgetOuterQuotientFamily O.1).2, ?_⟩
      have hall := (sosOuterLayerAllowed_iff_quotientFamilyFootprints φ hφ O.1
        (sosOuterLayerEmptyInner O.1) W).mp O.2
      intro c hc
      exact (sosOuterPhysicalFootprint_window_iff (sosOuterSurfaceReference φ hφ)
        (axisReferenceFootprint 0 φ.1
          (nbhd2 (axisSupportLift 0 (axisQuotientSetToAxisSupport 0
            (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
              (sosOuterLayerQuotientHeight φ) c.state)))))
        (by intro q hq; exact hq.1) W).mp (hall c hc)
    have hinj : Function.Injective enc := by
      intro O R he
      have hraw := congrArg Subtype.val he
      have hf : sosBudgetOuterQuotientFamily O.1 = sosBudgetOuterQuotientFamily R.1 :=
        Subtype.ext hraw
      exact Subtype.ext (sosBudgetOuterQuotientFamily_injective hf)
    have hsum := sosBudget_layerSum_le_axisGas (sosOuterLayerQuotientHeight φ)
      φ.1 P t _ enc hinj (fun O =>
        sosOuterLayer_weight_eq_quotientFamilyProduct O.1 (sosOuterLayerEmptyInner O.1) t)
    have hb := hbound t n Θ₁ Θ₂ 0 (sosOuterLayerQuotientHeight φ) φ.1
      (sosOuterLayerQuotientHeight_reference φ hφ) ht P hP
    simpa only [P, sosOuterPhysicalWindow_ncard] using hsum.trans hb
  · intro O houter
    let H := sosTwoStepHistoryAssemble O (sosOuterLayerEmptyInner O)
    have harea := sosPositiveBudget_intermediateReplacementWindow_area_from_outerPlaquettes
      H W (by intro a; exact houter a)
    let B := interfaceReplacementPatch n Θ₁ Θ₂ O.intermediate φ.1 P
    let A := {I : SosInnerHistoryLayer O // sosInnerHistoryLayerAllowed φ hφ W O I}
    let enc (I : A) : {F : Finset (SosAxisQuotientDefectCode 1 (sosInnerLayerQuotientHeight O)) //
        sosQuotientAxisFamilySeparated F ∧ ∀ c ∈ F,
          sosBudgetAxisFootprint n Θ₁ Θ₂ 1 O.intermediate
            (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
              (sosInnerLayerQuotientHeight O) c.state) ⊆ B} := by
      refine ⟨(sosBudgetInnerQuotientFamily O I.1).1,
        (sosBudgetInnerQuotientFamily O I.1).2, ?_⟩
      exact (sosInnerLayerAllowed_iff_quotientFamilyWindow O I.1 W houter).mp I.2
    have hinj : Function.Injective enc := by
      intro I J he
      have hraw := congrArg Subtype.val he
      have hf : sosBudgetInnerQuotientFamily O I.1 = sosBudgetInnerQuotientFamily O J.1 :=
        Subtype.ext hraw
      exact Subtype.ext (sosBudgetInnerQuotientFamily_injective O hf)
    have hsum := sosBudget_layerSum_le_axisGas (sosInnerLayerQuotientHeight O)
      O.intermediate B t _ enc hinj (fun I =>
        sosInnerLayer_weight_eq_quotientFamilyProduct O I.1 t)
    have hb := hbound t n Θ₁ Θ₂ 1 (sosInnerLayerQuotientHeight O) O.intermediate
      (sosInnerLayerQuotientHeight_reference O) ht B harea.1
    have hres : (∑' I : SosInnerHistoryLayer O,
        if sosInnerHistoryLayerAllowed φ hφ W O I then
          ENNReal.ofReal (Real.exp (-t *
            ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
              TiltedIsing.isingEnergy n O.intermediate))) else 0) =
        ∑' I : A, ENNReal.ofReal (Real.exp (-t *
          ((TiltedIsing.isingEnergy n I.1.finalSurface : ℝ) -
            TiltedIsing.isingEnergy n O.intermediate))) := by
      let f : SosInnerHistoryLayer O → ENNReal := fun I =>
        ENNReal.ofReal (Real.exp (-t *
          ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
            TiltedIsing.isingEnergy n O.intermediate)))
      change (∑' I, if sosInnerHistoryLayerAllowed φ hφ W O I then f I else 0) =
        ∑' I : A, f I.1
      exact (tsum_subtype {I | sosInnerHistoryLayerAllowed φ hφ W O I} f).symm
    rw [hres]
    have hcard : (B.ncard : ℝ) = W.ncard +
        ((TiltedIsing.isingEnergy n O.intermediate : ℝ) - TiltedIsing.isingEnergy n φ.1) :=
      harea.2
    exact (hsum.trans hb).trans_eq (by rw [hcard])

end TiltedIsing.Impl.Sos

end
