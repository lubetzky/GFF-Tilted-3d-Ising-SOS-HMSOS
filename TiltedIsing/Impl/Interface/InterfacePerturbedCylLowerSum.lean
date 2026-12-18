-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylLowerWindows
public import TiltedIsing.Impl.Sos.PositiveBudgetNode

/-! # The lower two stages summed successively over the cylinder of `P`

For a fixed outer layer the sum over the inner layers whose carried footprints lie in `W` is at most
`exp(ε_u (|W| + E_1))`, since the carried footprints lie in `W` exactly when the inner footprints lie
in the replacement patch `W^H`, of size `|W| + E_1`; then the outer layers are summed at the
temperature `u - ε_u` (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the physical counterpart is
`sosPositiveBudget_node`). The stage bounds enter as hypotheses of the form proved in
`cylAxisStage_bound`; the generic combination is `sosBudget_twoStageRealBound_of_layerBounds`. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {φ : Cube → Bool}
  {hφ : IsMonotoneSurface φ}

/-- The lower history has all assigned component footprints with face orbits in `W`. -/
def CylLowerFootprintsIn (h : CylTwoStepHistory P φ hφ) (W : Set (CylOrientedFace P)) : Prop :=
  ∀ C : (cylHistoryOverlapGraph h).ConnectedComponent,
    cylOrientedFace P '' cylHistoryFootprint h C ⊆ W

/-- The sector conventions of a lower history: an inactive step is the identity (no defects), an
active step has the first-exit end tests of its sorting fibre and, for the inner step, the ends of
the intermediate surface. -/
def CylLowerAdmissible (a₀ a₁ : Prop) (h : CylTwoStepHistory P φ hφ) : Prop :=
  (¬ a₀ → h.outerDefects = ∅) ∧
    (a₀ → ∀ d ∈ h.outerDefects, PlaneNoBubble (axisRotatedConfig 0 d.configuration)) ∧
    (¬ a₁ → h.innerDefects = ∅) ∧
    (a₁ → HasFiberEnds 1 h.intermediate ∧
      ∀ d ∈ h.innerDefects, PlaneNoBubble (axisRotatedConfig 1 d.configuration))

theorem CylLowerFootprintsIn.outer {h : CylTwoStepHistory P φ hφ} {W : Set (CylOrientedFace P)}
    (hW : CylLowerFootprintsIn h W) (a : CylAxisDefect P 0 φ) (ha : a ∈ h.outerDefects) :
    cylOrientedFace P '' axisReferenceFootprint 0 φ (nbhd2 (cylAxisSupportLift P 0 a.support)) ⊆
      W := by
  refine (Set.image_mono ?_).trans (hW ((cylHistoryOverlapGraph h).connectedComponentMk
    (Sum.inl ⟨a, ha⟩)))
  intro r hr
  exact Set.mem_iUnion₂.mpr ⟨Sum.inl ⟨a, ha⟩,
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hr⟩

theorem CylLowerFootprintsIn.removed {h : CylTwoStepHistory P φ hφ}
    {W : Set (CylOrientedFace P)} (hW : CylLowerFootprintsIn h W) :
    cylFaces P φ \ cylFaces P h.intermediate ⊆ W := by
  rintro _ ⟨⟨r, hr, rfl⟩, hnot⟩
  have hrn : r ∉ orientedReferenceFaces h.intermediate := fun hh => hnot ⟨r, hh, rfl⟩
  have hr' : r ∈ orientedReferenceFaces φ \
      orientedReferenceFaces (combineCylAxisDefectFamily P 0 φ h.outerDefects h.outerSeparated) := by
    rw [← h.intermediateIsPatch]
    exact ⟨hr, hrn⟩
  obtain ⟨a, ha, hremove⟩ := combineCylAxisDefectFamily_removed_face
    h.outerDefects h.outerSeparated r hr'
  exact hW.outer a ha ⟨r, cylAxisDefectRemovedFaces_subset a hremove, rfl⟩

theorem CylLowerFootprintsIn.inner {h : CylTwoStepHistory P φ hφ} {W : Set (CylOrientedFace P)}
    (hW : CylLowerFootprintsIn h W) (hperφ : CylPeriodic P φ)
    (g : CylAxisDefect P 1 h.intermediate) (hg : g ∈ h.innerDefects) :
    cylOrientedFace P '' axisReferenceFootprint 1 h.intermediate
        (nbhd2 (cylAxisSupportLift P 1 g.support)) ⊆
      cylInnerWindow P φ h.intermediate W := by
  rintro _ ⟨q, hq, rfl⟩
  have hqH : q ∈ orientedReferenceFaces h.intermediate := hq.1
  by_cases hqφ : q ∈ orientedReferenceFaces φ
  · left
    refine ⟨?_, ⟨q, hqH, rfl⟩⟩
    have hmem : q ∈ cylHistoryFootprint h ((cylHistoryOverlapGraph h).connectedComponentMk
        (Sum.inr ⟨g, hg⟩)) :=
      Set.mem_iUnion₂.mpr ⟨Sum.inr ⟨g, hg⟩,
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl,
        Set.mem_iUnion₂.mpr ⟨q, hq, Or.inl ⟨rfl, hqH, hqφ⟩⟩⟩
    exact hW _ ⟨q, hmem, rfl⟩
  · right
    refine ⟨⟨q, hqH, rfl⟩, ?_⟩
    intro hmem
    exact hqφ ((cylOrientedFace_mem_cylFaces_iff hperφ q).mp hmem)

/-- Additivity of the excess of separated families over the reference `R` in direction `i`. -/
def CylFamilyEnergyAdd (P : Λ →+ Cube) (i : Fin 3) (R : Cube → Bool) : Prop :=
  ∀ (F : Finset (CylAxisDefect P i R)) (hsep : CylAxisDefectFamilySeparated F),
    (∀ d ∈ F, d.support.Nonempty) →
    (∀ d ∈ F, PlaneNoBubble (axisRotatedConfig i d.configuration)) →
    (cylEnergy P (combineCylAxisDefectFamily P i R F hsep) : ℝ) - cylEnergy P R =
      ∑ d ∈ F, ((cylEnergy P d.configuration : ℝ) - cylEnergy P R)

theorem cylFamilyEnergyAdd_of {i : Fin 3} {R : Cube → Bool}
    (hno : CylNoVerticalPeriod (cylRot i P)) (hfin : CylFiniteIndex (cylRot i P))
    (hper : CylPeriodic P R) (hends : HasFiberEnds i R) (hanti : AntitoneIn i R) :
    CylFamilyEnergyAdd P i R :=
  fun F hsep hne hp => cylAxisFamily_energy hno hfin hper hends hanti F hne hp hsep

theorem combineCylAxisDefectFamily_empty (i : Fin 3) (R : Cube → Bool)
    (hsep : CylAxisDefectFamilySeparated (∅ : Finset (CylAxisDefect P i R))) :
    combineCylAxisDefectFamily P i R ∅ hsep = R := by
  funext c
  simp [combineCylAxisDefectFamily]

/-- The Boltzmann weight of a patch combination is the product of the weights of its defects. -/
theorem cylFamilyWeight_eq {i : Fin 3} {R : Cube → Bool} (u : ℝ)
    (F : Finset (CylAxisDefect P i R)) (hsep : CylAxisDefectFamilySeparated F)
    (hE : (cylEnergy P (combineCylAxisDefectFamily P i R F hsep) : ℝ) - cylEnergy P R =
      ∑ d ∈ F, ((cylEnergy P d.configuration : ℝ) - cylEnergy P R)) :
    ENNReal.ofReal (Real.exp (-u * ((cylEnergy P (combineCylAxisDefectFamily P i R F hsep) : ℝ) -
        cylEnergy P R))) = ∏ d ∈ F, cylAxisWeight u R d := by
  rw [hE]
  unfold cylAxisWeight
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum,
    ← Finset.mul_sum]

theorem cylFamilyEnergyAdd_or_empty {i : Fin 3} {R : Cube → Bool} (a : Prop)
    (hEn : a → CylFamilyEnergyAdd P i R) (F : Finset (CylAxisDefect P i R))
    (hsep : CylAxisDefectFamilySeparated F) (hne : ∀ d ∈ F, d.support.Nonempty)
    (hp : a → ∀ d ∈ F, PlaneNoBubble (axisRotatedConfig i d.configuration))
    (hempty : ¬ a → F = ∅) :
    (cylEnergy P (combineCylAxisDefectFamily P i R F hsep) : ℝ) - cylEnergy P R =
      ∑ d ∈ F, ((cylEnergy P d.configuration : ℝ) - cylEnergy P R) := by
  by_cases ha : a
  · exact hEn ha F hsep hne (hp ha)
  · have hF := hempty ha
    subst hF
    simp [combineCylAxisDefectFamily_empty]

theorem CylInnerLayer.ext_of_defects {O : CylOuterLayer P φ} {I J : CylInnerLayer O}
    (h : I.innerDefects = J.innerDefects) : I = J := by
  rcases I with ⟨dI, nI, sI, fI, pI, oI, eI, tI⟩
  rcases J with ⟨dJ, nJ, sJ, fJ, pJ, oJ, eJ, tJ⟩
  dsimp only at h
  subst h
  have : fI = fJ := eI.trans eJ.symm
  subst this
  rfl

theorem CylOuterLayer.ext_of_defects {O O' : CylOuterLayer P φ}
    (h : O.outerDefects = O'.outerDefects) : O = O' := by
  rcases O with ⟨dI, nI, sI, fI, pI, oI, eI, tI⟩
  rcases O' with ⟨dJ, nJ, sJ, fJ, pJ, oJ, eJ, tJ⟩
  dsimp only at h
  subst h
  have : fI = fJ := eI.trans eJ.symm
  subst this
  rfl

/-- The inner layers over a fixed outer layer, summed with the carried-footprint restriction. -/
theorem cylInnerLayers_bound (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    (hperφ : CylPeriodic P φ) (hendsφ : HasVerticalEnds φ)
    (W : Finset (CylOrientedFace P)) (hWφ : (W : Set (CylOrientedFace P)) ⊆ cylFaces P φ)
    (a₁ : Prop) (u ε₁ : ℝ) (O : CylOuterLayer P φ)
    (hrem : cylFaces P φ \ cylFaces P O.intermediate ⊆ (W : Set _))
    (hEn : a₁ → CylFamilyEnergyAdd P 1 O.intermediate)
    (hIn : ∀ B : Finset (CylOrientedFace P),
      (∑' F : {F : Finset (CylAxisDefect P 1 O.intermediate) //
          CylAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight u O.intermediate d) ≤
        ENNReal.ofReal (Real.exp (ε₁ * B.card))) :
    (∑' I : CylInnerLayer O,
      if (CylAxisFamilyAllowed 1 O.intermediate (cylInnerWindow P φ O.intermediate W)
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
    CylAxisFamilyAllowed 1 O.intermediate (cylInnerWindow P φ O.intermediate W)
      I.innerDefects ∧ (¬ a₁ → I.innerDefects = ∅)
  let f : CylInnerLayer O → ℝ≥0∞ := fun I => ENNReal.ofReal (Real.exp (-u *
    ((cylEnergy P I.finalSurface : ℝ) - cylEnergy P O.intermediate)))
  have hsub : (∑' I, if c I then f I else 0) = ∑' I : {I // c I}, f I.1 := by
    have := tsum_subtype {I | c I} f
    simp only [Set.indicator, Set.mem_setOf_eq] at this
    exact this.symm
  rw [hsub]
  let ι : {I : CylInnerLayer O // c I} → {F : Finset (CylAxisDefect P 1 O.intermediate) //
      CylAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)} :=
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
          CylAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight u O.intermediate d :=
      ENNReal.tsum_comp_le_tsum_of_injective hι
        (fun F => ∏ d ∈ F.1, cylAxisWeight u O.intermediate d)
    _ ≤ ENNReal.ofReal (Real.exp (ε₁ * B.card)) := hIn B
    _ = _ := by rw [hBcard]

theorem cylOuterLayer_removed (O : CylOuterLayer P φ) {W : Set (CylOrientedFace P)}
    (hO : ∀ a ∈ O.outerDefects,
      cylOrientedFace P '' axisReferenceFootprint 0 φ (nbhd2 (cylAxisSupportLift P 0 a.support)) ⊆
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
  exact hO a ha ⟨r, cylAxisDefectRemovedFaces_subset a hremove, rfl⟩

/-- The outer layers allowed by the window, the sector conventions and the inner ends. -/
def CylOuterAllowed (a₀ a₁ : Prop) (W : Set (CylOrientedFace P)) (O : CylOuterLayer P φ) : Prop :=
  (CylAxisFamilyAllowed 0 φ W O.outerDefects ∧ (¬ a₀ → O.outerDefects = ∅)) ∧
    (a₁ → HasFiberEnds 1 O.intermediate)

theorem cylOuterLayers_bound (W : Finset (CylOrientedFace P)) (a₀ a₁ : Prop) (u' ε₂ : ℝ)
    (hEn : a₀ → CylFamilyEnergyAdd P 0 φ)
    (hOut : (∑' F : {F : Finset (CylAxisDefect P 0 φ) //
        CylAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight u' φ d) ≤ ENNReal.ofReal (Real.exp (ε₂ * W.card))) :
    (∑' O : {O : CylOuterLayer P φ // CylOuterAllowed a₀ a₁ (W : Set _) O},
        ENNReal.ofReal (Real.exp (-u' * ((cylEnergy P O.1.intermediate : ℝ) - cylEnergy P φ)))) ≤
      ENNReal.ofReal (Real.exp (ε₂ * W.card)) := by
  let ι : {O : CylOuterLayer P φ // CylOuterAllowed a₀ a₁ (W : Set _) O} →
      {F : Finset (CylAxisDefect P 0 φ) //
        CylAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)} :=
    fun O => ⟨O.1.outerDefects, O.2.1⟩
  have hι : Function.Injective ι := by
    intro O O' h
    exact Subtype.ext (CylOuterLayer.ext_of_defects (congrArg Subtype.val h))
  have hw : ∀ O : {O : CylOuterLayer P φ // CylOuterAllowed a₀ a₁ (W : Set _) O},
      ENNReal.ofReal (Real.exp (-u' * ((cylEnergy P O.1.intermediate : ℝ) - cylEnergy P φ))) =
        ∏ d ∈ (ι O).1, cylAxisWeight u' φ d := by
    intro O
    have hE := cylFamilyEnergyAdd_or_empty a₀ hEn O.1.outerDefects O.1.outerSeparated
      O.1.outerSupportsNonempty (fun ha d hd => (O.2.1.1.1 d hd).2) O.2.1.2
    have := cylFamilyWeight_eq u' O.1.outerDefects O.1.outerSeparated hE
    rw [← this]
    rw [O.1.intermediateIsPatch]
  calc (∑' O : {O : CylOuterLayer P φ // CylOuterAllowed a₀ a₁ (W : Set _) O},
        ENNReal.ofReal (Real.exp (-u' * ((cylEnergy P O.1.intermediate : ℝ) - cylEnergy P φ))))
      = ∑' O, ∏ d ∈ (ι O).1, cylAxisWeight u' φ d := tsum_congr hw
    _ ≤ ∑' F : {F : Finset (CylAxisDefect P 0 φ) //
        CylAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight u' φ d :=
      ENNReal.tsum_comp_le_tsum_of_injective hι (fun F => ∏ d ∈ F.1, cylAxisWeight u' φ d)
    _ ≤ _ := hOut

theorem CylLowerAdmissible.outerAllowed {a₀ a₁ : Prop} {W : Set (CylOrientedFace P)}
    {h : CylTwoStepHistory P φ hφ} (hadm : CylLowerAdmissible a₀ a₁ h)
    (hW : CylLowerFootprintsIn h W) :
    CylOuterAllowed a₀ a₁ W h.outerLayer := by
  refine ⟨⟨⟨fun d hd => ⟨h.outerSupportsNonempty d hd, ?_⟩, h.outerSeparated,
    fun d hd => hW.outer d hd⟩, hadm.1⟩, fun ha => (hadm.2.2.2 ha).1⟩
  by_cases ha₀ : a₀
  · exact hadm.2.1 ha₀ d hd
  · have hd' : d ∈ h.outerDefects := hd
    have := hadm.1 ha₀
    exact absurd hd' (by rw [this]; exact Finset.notMem_empty _)

theorem CylLowerAdmissible.innerAllowed {a₀ a₁ : Prop} {W : Finset (CylOrientedFace P)}
    {h : CylTwoStepHistory P φ hφ} (hadm : CylLowerAdmissible a₀ a₁ h)
    (hW : CylLowerFootprintsIn h (W : Set _)) (hperφ : CylPeriodic P φ) :
    CylAxisFamilyAllowed 1 h.outerLayer.intermediate
      (cylInnerWindow P φ h.outerLayer.intermediate (W : Set _)) h.innerDefects ∧
      (¬ a₁ → h.innerDefects = ∅) := by
  refine ⟨⟨fun d hd => ⟨h.innerSupportsNonempty d hd, ?_⟩, h.innerSeparated,
    fun d hd => hW.inner hperφ d hd⟩, hadm.2.2.1⟩
  by_cases ha₁ : a₁
  · exact (hadm.2.2.2 ha₁).2 d hd
  · have := hadm.2.2.1 ha₁
    exact absurd hd (by rw [this]; exact Finset.notMem_empty _)

/-- The two lower stages summed successively: with the inner stage bound `ε₁` at the temperature
`u` and the outer stage bound `ε₂` at the temperature `u - ε₁`, the lower histories with component
footprints in `W` have total weight at most `exp((ε₁ + ε₂)|W|)` (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem cylLowerSum_le_of_stages
    (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P) (hperφ : CylPeriodic P φ)
    (hendsφ : HasVerticalEnds φ) (W : Finset (CylOrientedFace P))
    (hWφ : (W : Set (CylOrientedFace P)) ⊆ cylFaces P φ) (a₀ a₁ : Prop) (u ε₁ ε₂ : ℝ)
    (hEn0 : a₀ → CylFamilyEnergyAdd P 0 φ)
    (hEn1 : ∀ O : CylOuterLayer P φ, a₁ → HasFiberEnds 1 O.intermediate →
      CylFamilyEnergyAdd P 1 O.intermediate)
    (hOut : (∑' F : {F : Finset (CylAxisDefect P 0 φ) //
        CylAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight (u - ε₁) φ d) ≤ ENNReal.ofReal (Real.exp (ε₂ * W.card)))
    (hIn : ∀ O : CylOuterLayer P φ, (a₁ → HasFiberEnds 1 O.intermediate) →
      ∀ B : Finset (CylOrientedFace P),
      (∑' F : {F : Finset (CylAxisDefect P 1 O.intermediate) //
          CylAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight u O.intermediate d) ≤
        ENNReal.ofReal (Real.exp (ε₁ * B.card))) :
    (∑' h : {h : CylTwoStepHistory P φ hφ //
        CylLowerAdmissible a₀ a₁ h ∧ CylLowerFootprintsIn h (W : Set _)},
      ENNReal.ofReal (Real.exp (-u * h.1.excess))) ≤
      ENNReal.ofReal (Real.exp ((ε₁ + ε₂) * W.card)) := by
  let ok : CylTwoStepHistory P φ hφ → Prop := fun h =>
    CylLowerAdmissible a₀ a₁ h ∧ CylLowerFootprintsIn h (W : Set _)
  let g : CylTwoStepHistory P φ hφ → ℝ≥0∞ := fun h =>
    if ok h then ENNReal.ofReal (Real.exp (-u * h.excess)) else 0
  have h1 : (∑' h : {h : CylTwoStepHistory P φ hφ // ok h},
      ENNReal.ofReal (Real.exp (-u * h.1.excess))) = ∑' h, g h := by
    have := tsum_subtype {h : CylTwoStepHistory P φ hφ | ok h}
      (fun h => ENNReal.ofReal (Real.exp (-u * h.excess)))
    simp only [Set.indicator, Set.mem_setOf_eq] at this
    exact this
  rw [h1]
  let e := cylTwoStepHistoryEquiv P φ hφ
  have h2 : (∑' h, g h) = ∑' O : CylOuterLayer P φ, ∑' I : CylInnerLayer O,
      g (I.toHistory hφ) := by
    rw [← e.symm.tsum_eq g, ENNReal.tsum_sigma']
    rfl
  rw [h2]
  -- per outer layer
  let A : CylOuterLayer P φ → Prop := fun O => CylOuterAllowed a₀ a₁ (W : Set _) O
  let E1 : CylOuterLayer P φ → ℝ := fun O => (cylEnergy P O.intermediate : ℝ) - cylEnergy P φ
  let inner : CylOuterLayer P φ → ℝ≥0∞ := fun O =>
    ∑' I : CylInnerLayer O,
      if (CylAxisFamilyAllowed 1 O.intermediate (cylInnerWindow P φ O.intermediate W)
          I.innerDefects ∧ (¬ a₁ → I.innerDefects = ∅)) then
        ENNReal.ofReal (Real.exp (-u * ((cylEnergy P I.finalSurface : ℝ) -
          cylEnergy P O.intermediate))) else 0
  have hperO (O : CylOuterLayer P φ) (I : CylInnerLayer O) :
      ok (I.toHistory hφ) → A O := fun hok => by
    have := hok.1.outerAllowed hok.2
    exact this
  have hbound : ∀ O : CylOuterLayer P φ, (∑' I : CylInnerLayer O, g (I.toHistory hφ)) ≤
      if A O then ENNReal.ofReal (Real.exp (-u * E1 O)) * inner O else 0 := by
    intro O
    by_cases hA : A O
    · rw [if_pos hA, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun I => ?_
      by_cases hok : ok (I.toHistory hφ)
      · have hin := hok.1.innerAllowed hok.2 hperφ
        simp only [g, if_pos hok]
        have hin' : CylAxisFamilyAllowed 1 O.intermediate (cylInnerWindow P φ O.intermediate W)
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
      cylOuterLayer_removed O.1 (fun a ha => O.2.1.1.2.2 a ha)
    exact cylInnerLayers_bound hinj hfin hperφ hendsφ W hWφ a₁ u ε₁ O.1 hrem
      (fun ha => hEn1 O.1 ha (hends ha)) (hIn O.1 hends)
  · exact cylOuterLayers_bound W a₀ a₁ (u - ε₁) ε₂ hEn0 hOut

end
end TiltedIsing.Impl.Interface
end
