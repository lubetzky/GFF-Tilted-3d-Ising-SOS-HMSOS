-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryWindows
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAxisBudget
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces

/-! # Successive summation of the revised lower stages

The intermediate patch is the replacement window of the proof of Proposition 3.25 [`prop:interface-positive-budget`],
with the interface lift-first restriction on both lower steps.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {φ : Cube → Bool}
  {hφ : IsMonotoneSurface φ}

/-- The inner layers over a fixed outer layer, summed with the carried-footprint restriction. -/
private theorem cylLiftFirstInnerLayers_bound (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    (hperφ : CylPeriodic P φ) (hendsφ : HasVerticalEnds φ)
    (W : Finset (CylOrientedFace P)) (hWφ : (W : Set (CylOrientedFace P)) ⊆ cylFaces P φ)
    (a₁ : Prop) (u ε₁ : ℝ) (O : CylOuterLayer P φ)
    (hrem : cylFaces P φ \ cylFaces P O.intermediate ⊆ (W : Set _))
    (hEn : a₁ → CylFamilyEnergyAdd P 1 O.intermediate)
    (hIn : ∀ B : Finset (CylOrientedFace P),
      (∑' F : {F : Finset (CylAxisDefect P 1 O.intermediate) //
          CylLiftFirstAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight u O.intermediate d) ≤
        ENNReal.ofReal (Real.exp (ε₁ * B.card))) :
    (∑' I : CylInnerLayer O,
      if (CylLiftFirstAxisFamilyAllowed 1 O.intermediate (cylInnerWindow P φ O.intermediate W)
          I.innerDefects ∧ (¬ a₁ → I.innerDefects = ∅)) then
        ENNReal.ofReal (Real.exp (-u * ((cylEnergy P I.finalSurface : ℝ) -
          cylEnergy P O.intermediate))) else 0) ≤
      ENNReal.ofReal (Real.exp (ε₁ * ((W.card : ℝ) +
        ((cylEnergy P O.intermediate : ℝ) - cylEnergy P φ)))) := by
  obtain ⟨hfinW, hcard⟩ := cylInnerWindow_finite_card hinj hfin O.intermediatePeriodic.1
    O.intermediatePeriodic.2 hperφ hendsφ (W : Set _) hWφ hrem
  let B : Finset (CylOrientedFace P) := hfinW.toFinset
  have hBcoe : (B : Set (CylOrientedFace P)) = cylInnerWindow P φ O.intermediate W :=
    hfinW.coe_toFinset
  have hBcard : (B.card : ℝ) = (W.card : ℝ) +
      ((cylEnergy P O.intermediate : ℝ) - cylEnergy P φ) := by
    rw [← Set.ncard_coe_finset B, hBcoe, hcard, Set.ncard_coe_finset]
  let c : CylInnerLayer O → Prop := fun I =>
    CylLiftFirstAxisFamilyAllowed 1 O.intermediate (cylInnerWindow P φ O.intermediate W)
      I.innerDefects ∧ (¬ a₁ → I.innerDefects = ∅)
  let f : CylInnerLayer O → ℝ≥0∞ := fun I => ENNReal.ofReal (Real.exp (-u *
    ((cylEnergy P I.finalSurface : ℝ) - cylEnergy P O.intermediate)))
  have hsub : (∑' I, if c I then f I else 0) = ∑' I : {I // c I}, f I.1 := by
    have := tsum_subtype {I | c I} f
    simp only [Set.indicator, Set.mem_setOf_eq] at this
    exact this.symm
  rw [hsub]
  let ι : {I : CylInnerLayer O // c I} → {F : Finset (CylAxisDefect P 1 O.intermediate) //
      CylLiftFirstAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)} :=
    fun I => ⟨I.1.innerDefects, by rw [hBcoe]; exact I.2⟩
  have hι : Function.Injective ι := by
    intro I J h
    exact Subtype.ext (CylInnerLayer.ext_of_defects (congrArg Subtype.val h))
  have hw : ∀ I : {I : CylInnerLayer O // c I},
      f I.1 = ∏ d ∈ (ι I).1, cylAxisWeight u O.intermediate d := by
    intro I
    have hE := cylFamilyEnergyAdd_or_empty a₁ hEn I.1.innerDefects I.1.innerSeparated
      I.1.innerSupportsNonempty (fun ha d hd => (I.2.1.1 d hd).2) I.2.2
    have := cylFamilyWeight_eq u I.1.innerDefects I.1.innerSeparated hE
    rw [← this]
    change ENNReal.ofReal (Real.exp (-u * ((cylEnergy P I.1.finalSurface : ℝ) -
      cylEnergy P O.intermediate))) = _
    rw [I.1.finalIsPatch]
  calc (∑' I : {I // c I}, f I.1)
      = ∑' I : {I // c I}, ∏ d ∈ (ι I).1, cylAxisWeight u O.intermediate d := tsum_congr hw
    _ ≤ ∑' F : {F : Finset (CylAxisDefect P 1 O.intermediate) //
          CylLiftFirstAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight u O.intermediate d :=
      ENNReal.tsum_comp_le_tsum_of_injective hι
        (fun F => ∏ d ∈ F.1, cylAxisWeight u O.intermediate d)
    _ ≤ ENNReal.ofReal (Real.exp (ε₁ * B.card)) := hIn B
    _ = _ := by rw [hBcard]

theorem cylLiftFirstOuterLayer_removed (O : CylOuterLayer P φ) {W : Set (CylOrientedFace P)}
    (hO : ∀ a ∈ O.outerDefects,
      cylOrientedFace P '' cylLiftFirstFaces P 0 φ a.support ⊆
        W) :
    cylFaces P φ \ cylFaces P O.intermediate ⊆ W := by
  rintro _ ⟨⟨r, hr, rfl⟩, hnot⟩
  have hrn : r ∉ orientedReferenceFaces O.intermediate := fun hh => hnot ⟨r, hh, rfl⟩
  have hr' : r ∈ orientedReferenceFaces φ \
      orientedReferenceFaces (combineCylAxisDefectFamily P 0 φ O.outerDefects O.outerSeparated) := by
    rw [← O.intermediateIsPatch]
    exact ⟨hr, hrn⟩
  obtain ⟨a, ha, hremove⟩ := combineCylAxisDefectFamily_removed_face
    O.outerDefects O.outerSeparated r hr'
  exact hO a ha ⟨r, cylLiftFirstDefectRemovedFaces_subset a hremove, rfl⟩

/-- The outer layers allowed by the window, the sector conventions and the inner ends. -/
def CylLiftFirstOuterAllowed (a₀ a₁ : Prop) (W : Set (CylOrientedFace P)) (O : CylOuterLayer P φ) : Prop :=
  (CylLiftFirstAxisFamilyAllowed 0 φ W O.outerDefects ∧ (¬ a₀ → O.outerDefects = ∅)) ∧
    (a₁ → HasFiberEnds 1 O.intermediate)

private theorem cylLiftFirstOuterLayers_bound (W : Finset (CylOrientedFace P)) (a₀ a₁ : Prop) (u' ε₂ : ℝ)
    (hEn : a₀ → CylFamilyEnergyAdd P 0 φ)
    (hOut : (∑' F : {F : Finset (CylAxisDefect P 0 φ) //
        CylLiftFirstAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight u' φ d) ≤ ENNReal.ofReal (Real.exp (ε₂ * W.card))) :
    (∑' O : {O : CylOuterLayer P φ // CylLiftFirstOuterAllowed a₀ a₁ (W : Set _) O},
        ENNReal.ofReal (Real.exp (-u' * ((cylEnergy P O.1.intermediate : ℝ) - cylEnergy P φ)))) ≤
      ENNReal.ofReal (Real.exp (ε₂ * W.card)) := by
  let ι : {O : CylOuterLayer P φ // CylLiftFirstOuterAllowed a₀ a₁ (W : Set _) O} →
      {F : Finset (CylAxisDefect P 0 φ) //
        CylLiftFirstAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)} :=
    fun O => ⟨O.1.outerDefects, O.2.1⟩
  have hι : Function.Injective ι := by
    intro O O' h
    exact Subtype.ext (CylOuterLayer.ext_of_defects (congrArg Subtype.val h))
  have hw : ∀ O : {O : CylOuterLayer P φ // CylLiftFirstOuterAllowed a₀ a₁ (W : Set _) O},
      ENNReal.ofReal (Real.exp (-u' * ((cylEnergy P O.1.intermediate : ℝ) - cylEnergy P φ))) =
        ∏ d ∈ (ι O).1, cylAxisWeight u' φ d := by
    intro O
    have hE := cylFamilyEnergyAdd_or_empty a₀ hEn O.1.outerDefects O.1.outerSeparated
      O.1.outerSupportsNonempty (fun ha d hd => (O.2.1.1.1 d hd).2) O.2.1.2
    have := cylFamilyWeight_eq u' O.1.outerDefects O.1.outerSeparated hE
    rw [← this]
    rw [O.1.intermediateIsPatch]
  calc (∑' O : {O : CylOuterLayer P φ // CylLiftFirstOuterAllowed a₀ a₁ (W : Set _) O},
        ENNReal.ofReal (Real.exp (-u' * ((cylEnergy P O.1.intermediate : ℝ) - cylEnergy P φ))))
      = ∑' O, ∏ d ∈ (ι O).1, cylAxisWeight u' φ d := tsum_congr hw
    _ ≤ ∑' F : {F : Finset (CylAxisDefect P 0 φ) //
        CylLiftFirstAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight u' φ d :=
      ENNReal.tsum_comp_le_tsum_of_injective hι (fun F => ∏ d ∈ F.1, cylAxisWeight u' φ d)
    _ ≤ _ := hOut

private theorem CylLowerAdmissible.liftFirstOuterAllowed {a₀ a₁ : Prop} {W : Set (CylOrientedFace P)}
    {h : CylTwoStepHistory P φ hφ} (hadm : CylLowerAdmissible a₀ a₁ h)
    (hW : CylLiftFirstLowerFootprintsIn h W) (hperφ : CylPeriodic P φ) :
    CylLiftFirstOuterAllowed a₀ a₁ W h.outerLayer := by
  refine ⟨⟨⟨fun d hd => ⟨h.outerSupportsNonempty d hd, ?_⟩, h.outerSeparated,
    fun d hd => ((cylLiftFirstLowerFootprintsIn_iff h W hperφ).mp hW).1 ⟨d, hd⟩⟩, hadm.1⟩, fun ha => (hadm.2.2.2 ha).1⟩
  by_cases ha₀ : a₀
  · exact hadm.2.1 ha₀ d hd
  · have hd' : d ∈ h.outerDefects := hd
    have := hadm.1 ha₀
    exact absurd hd' (by rw [this]; exact Finset.notMem_empty _)

private theorem CylLowerAdmissible.liftFirstInnerAllowed {a₀ a₁ : Prop} {W : Finset (CylOrientedFace P)}
    {h : CylTwoStepHistory P φ hφ} (hadm : CylLowerAdmissible a₀ a₁ h)
    (hW : CylLiftFirstLowerFootprintsIn h (W : Set _)) (hperφ : CylPeriodic P φ) :
    CylLiftFirstAxisFamilyAllowed 1 h.outerLayer.intermediate
      (cylInnerWindow P φ h.outerLayer.intermediate (W : Set _)) h.innerDefects ∧
      (¬ a₁ → h.innerDefects = ∅) := by
  refine ⟨⟨fun d hd => ⟨h.innerSupportsNonempty d hd, ?_⟩, h.innerSeparated,
    fun d hd => ((cylLiftFirstLowerFootprintsIn_iff h W hperφ).mp hW).2 ⟨d, hd⟩⟩, hadm.2.2.1⟩
  by_cases ha₁ : a₁
  · exact (hadm.2.2.2 ha₁).2 d hd
  · have := hadm.2.2.1 ha₁
    exact absurd hd (by rw [this]; exact Finset.notMem_empty _)

/-- The two lower stages summed successively: with the inner stage bound `ε₁` at the temperature
`u` and the outer stage bound `ε₂` at the temperature `u - ε₁`, the lower histories with component
footprints in `W` have total weight at most `exp((ε₁ + ε₂)|W|)` (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem cylLiftFirstLowerSum_le_of_stages
    (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P) (hperφ : CylPeriodic P φ)
    (hendsφ : HasVerticalEnds φ) (W : Finset (CylOrientedFace P))
    (hWφ : (W : Set (CylOrientedFace P)) ⊆ cylFaces P φ) (a₀ a₁ : Prop) (u ε₁ ε₂ : ℝ)
    (hEn0 : a₀ → CylFamilyEnergyAdd P 0 φ)
    (hEn1 : ∀ O : CylOuterLayer P φ, a₁ → HasFiberEnds 1 O.intermediate →
      CylFamilyEnergyAdd P 1 O.intermediate)
    (hOut : (∑' F : {F : Finset (CylAxisDefect P 0 φ) //
        CylLiftFirstAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight (u - ε₁) φ d) ≤ ENNReal.ofReal (Real.exp (ε₂ * W.card)))
    (hIn : ∀ O : CylOuterLayer P φ, (a₁ → HasFiberEnds 1 O.intermediate) →
      ∀ B : Finset (CylOrientedFace P),
      (∑' F : {F : Finset (CylAxisDefect P 1 O.intermediate) //
          CylLiftFirstAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight u O.intermediate d) ≤
        ENNReal.ofReal (Real.exp (ε₁ * B.card))) :
    cylLiftFirstLowerHistorySum (P := P) (hφ := hφ) (W : Set _) u (CylLowerAdmissible a₀ a₁) ≤
      ENNReal.ofReal (Real.exp ((ε₁ + ε₂) * W.card)) := by
  let ok : CylTwoStepHistory P φ hφ → Prop := fun h =>
    CylLiftFirstLowerFootprintsIn h (W : Set _) ∧ CylLowerAdmissible a₀ a₁ h
  let g : CylTwoStepHistory P φ hφ → ℝ≥0∞ := fun h =>
    if ok h then ENNReal.ofReal (Real.exp (-u * h.excess)) else 0
  have h1 : (∑' h : {h : CylTwoStepHistory P φ hφ // ok h},
      ENNReal.ofReal (Real.exp (-u * h.1.excess))) = ∑' h, g h := by
    have := tsum_subtype {h : CylTwoStepHistory P φ hφ | ok h}
      (fun h => ENNReal.ofReal (Real.exp (-u * h.excess)))
    simp only [Set.indicator, Set.mem_setOf_eq] at this
    exact this
  unfold cylLiftFirstLowerHistorySum
  rw [h1]
  let e := cylTwoStepHistoryEquiv P φ hφ
  have h2 : (∑' h, g h) = ∑' O : CylOuterLayer P φ, ∑' I : CylInnerLayer O,
      g (I.toHistory hφ) := by
    rw [← e.symm.tsum_eq g, ENNReal.tsum_sigma']
    rfl
  rw [h2]
  -- per outer layer
  let A : CylOuterLayer P φ → Prop := fun O => CylLiftFirstOuterAllowed a₀ a₁ (W : Set _) O
  let E1 : CylOuterLayer P φ → ℝ := fun O => (cylEnergy P O.intermediate : ℝ) - cylEnergy P φ
  let inner : CylOuterLayer P φ → ℝ≥0∞ := fun O =>
    ∑' I : CylInnerLayer O,
      if (CylLiftFirstAxisFamilyAllowed 1 O.intermediate (cylInnerWindow P φ O.intermediate W)
          I.innerDefects ∧ (¬ a₁ → I.innerDefects = ∅)) then
        ENNReal.ofReal (Real.exp (-u * ((cylEnergy P I.finalSurface : ℝ) -
          cylEnergy P O.intermediate))) else 0
  have hperO (O : CylOuterLayer P φ) (I : CylInnerLayer O) :
      ok (I.toHistory hφ) → A O := fun hok => by
    have := hok.2.liftFirstOuterAllowed hok.1 hperφ
    exact this
  have hbound : ∀ O : CylOuterLayer P φ, (∑' I : CylInnerLayer O, g (I.toHistory hφ)) ≤
      if A O then ENNReal.ofReal (Real.exp (-u * E1 O)) * inner O else 0 := by
    intro O
    by_cases hA : A O
    · rw [if_pos hA, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun I => ?_
      by_cases hok : ok (I.toHistory hφ)
      · have hin := hok.2.liftFirstInnerAllowed hok.1 hperφ
        simp only [g, if_pos hok]
        have hin' : CylLiftFirstAxisFamilyAllowed 1 O.intermediate (cylInnerWindow P φ O.intermediate W)
            I.innerDefects ∧ (¬ a₁ → I.innerDefects = ∅) := hin
        rw [if_pos hin', ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply le_of_eq
        congr 2
        change -u * ((cylEnergy P O.intermediate : ℝ) - cylEnergy P φ +
          ((cylEnergy P I.finalSurface : ℝ) - cylEnergy P O.intermediate)) = _
        ring
      · simp only [g, if_neg hok]
        exact bot_le
    · rw [if_neg hA]
      refine le_of_eq ?_
      refine ENNReal.tsum_eq_zero.mpr fun I => ?_
      by_cases hok : ok (I.toHistory hφ)
      · exact absurd (hperO O I hok) hA
      · simp only [g, if_neg hok]
  have h3 : (∑' O : CylOuterLayer P φ, ∑' I : CylInnerLayer O, g (I.toHistory hφ)) ≤
      ∑' O : {O : CylOuterLayer P φ // A O}, ENNReal.ofReal (Real.exp (-u * E1 O.1)) *
        inner O.1 := by
    refine (ENNReal.tsum_le_tsum hbound).trans (le_of_eq ?_)
    have := tsum_subtype {O : CylOuterLayer P φ | A O}
      (fun O => ENNReal.ofReal (Real.exp (-u * E1 O)) * inner O)
    simp only [Set.indicator, Set.mem_setOf_eq] at this
    exact this.symm
  refine h3.trans ?_
  refine sosBudget_twoStageRealBound_of_layerBounds (fun O : {O : CylOuterLayer P φ // A O} =>
    E1 O.1) (fun O => inner O.1) u ε₁ ε₂ W.card ?_ ?_
  · intro O
    have hends : a₁ → HasFiberEnds 1 O.1.intermediate := O.2.2
    have hrem : cylFaces P φ \ cylFaces P O.1.intermediate ⊆ (W : Set _) :=
      cylLiftFirstOuterLayer_removed O.1 (fun a ha => O.2.1.1.2.2 a ha)
    exact cylLiftFirstInnerLayers_bound hinj hfin hperφ hendsφ W hWφ a₁ u ε₁ O.1 hrem
      (fun ha => hEn1 O.1 ha (hends ha)) (hIn O.1 hends)
  · exact cylLiftFirstOuterLayers_bound W a₀ a₁ (u - ε₁) ε₂ hEn0 hOut

end
end TiltedIsing.Impl.Interface
