-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylRotation
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylVerticalEnergy

/-! # One inverse sorting step in an arbitrary direction over the cylinder of `P`

For a reference `R` over the cylinder of `P` and a sorting direction `i`, the defects of
`CylAxisDefect P i R` whose first-exit end test holds in the frame of the sorting fibres
(`PlaneNoBubble (axisRotatedConfig i ·)`) are the states of the generic quotient one-step fibre of
the rotated cylinder `cylRot i P`, where `i` is the vertical direction
(the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]: the three fibre propositions of the auxiliary sector are the
generic `lem:quotient-one-step` read in the sorting direction). This module transports the
vertical gas of `InterfacePerturbedCylVerticalGas.lean` and the patch bound
`cylThirdStage_patchBound` along the rotation of `InterfacePerturbedCylRotation.lean`, and proves the
additivity of the excess of a separated family of defects in direction `i`. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {R : Cube → Bool}

/-- A defect over the cylinder of `P` in direction `i`, read in the frame of `cylRot i P` where
direction `i` is vertical. -/
def cylRotDefect (d : CylAxisDefect P i R)
    (h : PlaneNoBubble (axisRotatedConfig i d.configuration)) :
    CylAxisDefect (cylRot i P) 2 (axisRotatedConfig i R) where
  configuration := axisRotatedConfig i d.configuration
  support := d.support
  periodicBubbleFree := ⟨cylPeriodic_rot d.periodicBubbleFree.1, h⟩
  tetrisImage := by rw [tetris_two_rot, d.tetrisImage]
  supportLiftEq := by rw [axisDefectSupport_rot]; exact d.supportLiftEq
  connected := d.connected

theorem axisRotatedConfig_injective : Function.Injective (axisRotatedConfig i) := by
  intro σ τ h
  funext c
  have := congrFun h (axisRotateCube i c)
  simpa [axisRotatedConfig, axisUnrotateCube_axisRotateCube] using this

theorem cylRotDefect_injective :
    Function.Injective (fun d : {d : CylAxisDefect P i R //
      PlaneNoBubble (axisRotatedConfig i d.configuration)} => cylRotDefect d.1 d.2) := by
  intro a b hab
  have hab' : cylRotDefect a.1 a.2 = cylRotDefect b.1 b.2 := hab
  apply Subtype.ext
  apply CylAxisDefect.ext_of_configuration_support
  · exact axisRotatedConfig_injective (congrArg CylAxisDefect.configuration hab')
  · exact (congrArg CylAxisDefect.support hab' :
      (cylRotDefect a.1 a.2).support = (cylRotDefect b.1 b.2).support)

/-- The family of rotated defects of a family all of whose members pass the first-exit end test. -/
def cylRotFamily (F : Finset (CylAxisDefect P i R)) :
    Finset (CylAxisDefect (cylRot i P) 2 (axisRotatedConfig i R)) :=
  (F.subtype (fun d => PlaneNoBubble (axisRotatedConfig i d.configuration))).map
    ⟨fun d => cylRotDefect d.1 d.2, cylRotDefect_injective⟩

theorem mem_cylRotFamily {F : Finset (CylAxisDefect P i R)}
    {d' : CylAxisDefect (cylRot i P) 2 (axisRotatedConfig i R)} :
    d' ∈ cylRotFamily F ↔ ∃ (d : CylAxisDefect P i R) (h : d ∈ F ∧
      PlaneNoBubble (axisRotatedConfig i d.configuration)), d' = cylRotDefect d h.2 := by
  unfold cylRotFamily
  rw [Finset.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d.1, ⟨Finset.mem_subtype.mp hd, d.2⟩, rfl⟩
  · rintro ⟨d, h, rfl⟩
    exact ⟨⟨d, h.2⟩, Finset.mem_subtype.mpr h.1, rfl⟩

theorem cylRotFamily_separated {F : Finset (CylAxisDefect P i R)}
    (hsep : CylAxisDefectFamilySeparated F) :
    CylAxisDefectFamilySeparated (cylRotFamily F) := by
  intro a ha b hb hab q hq r hr
  obtain ⟨a0, ha0, rfl⟩ := mem_cylRotFamily.mp ha
  obtain ⟨b0, hb0, rfl⟩ := mem_cylRotFamily.mp hb
  have hne : a0 ≠ b0 := fun h => hab (by subst h; rfl)
  exact hsep a0 ha0.1 b0 hb0.1 hne q hq r hr

/-- The Boltzmann weight of a defect of direction `i`: `e^{-t (E(σ) - E(R))}`. -/
def cylAxisWeight (t : ℝ) (R : Cube → Bool) (d : CylAxisDefect P i R) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t * ((cylEnergy P d.configuration : ℝ) - cylEnergy P R)))

/-- Families of defects of direction `i` over `R`: nonempty separated supports, the first-exit end
test of the sorting fibre for every defect, and assigned footprints (read on `R`) with cylinder
orbits in the window `B`. -/
def CylAxisFamilyAllowed (i : Fin 3) (R : Cube → Bool) (B : Set (CylOrientedFace P))
    (F : Finset (CylAxisDefect P i R)) : Prop :=
  (∀ d ∈ F, d.support.Nonempty ∧ PlaneNoBubble (axisRotatedConfig i d.configuration)) ∧
    CylAxisDefectFamilySeparated F ∧
    ∀ d ∈ F, cylOrientedFace P '' axisReferenceFootprint i R
      (nbhd2 (cylAxisSupportLift P i d.support)) ⊆ B

theorem cylRotDefect_weight (t : ℝ) (d : CylAxisDefect P i R)
    (h : PlaneNoBubble (axisRotatedConfig i d.configuration)) :
    cylVerticalWeight t (axisRotatedConfig i R) (cylRotDefect d h) = cylAxisWeight t R d := by
  unfold cylVerticalWeight cylAxisWeight
  change ENNReal.ofReal (Real.exp (-t * ((cylEnergy (cylRot i P) (axisRotatedConfig i d.configuration)
    : ℝ) - cylEnergy (cylRot i P) (axisRotatedConfig i R)))) = _
  rw [cylEnergy_rot, cylEnergy_rot]

/-- The window of the rotated frame: the images of the orbits of `B` that are face orbits of the
rotated reference. -/
def cylRotWindow (hno : CylNoVerticalPeriod (cylRot i P)) (hfin : CylFiniteIndex (cylRot i P))
    (R : Cube → Bool) (B : Finset (CylOrientedFace P)) :
    Finset (QuotientOrientedFace (cylQuotient (cylRot i P) hno hfin)) :=
  ((B.image (cylRotOrbitEquiv P i)).image (cylFaceEquiv hno hfin)).filter
    (fun q => q ∈ cylQuotientFaces hno hfin (axisRotatedConfig i R))

theorem cylRotWindow_card_le (hno : CylNoVerticalPeriod (cylRot i P))
    (hfin : CylFiniteIndex (cylRot i P)) (R : Cube → Bool) (B : Finset (CylOrientedFace P)) :
    (cylRotWindow hno hfin R B).card ≤ B.card :=
  (Finset.card_filter_le _ _).trans
    ((Finset.card_image_le).trans Finset.card_image_le)

/-- One inverse sorting step in the direction `i`, summed over the allowed families of defects with
footprints in `B`: at most `exp(ε_t |B|)`, with constants uniform in the period map, the direction,
the reference and the window (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Proposition 3.25 [`prop:interface-positive-budget`] read in the direction `i`). -/
theorem cylAxisStage_bound :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (i : Fin 3)
        (hno : CylNoVerticalPeriod (cylRot i P)) (hfin : CylFiniteIndex (cylRot i P))
        (R : Cube → Bool) (hper : CylPeriodic P R) (hends : HasFiberEnds i R)
        (hanti : AntitoneIn i R) (B : Finset (CylOrientedFace P)),
        (∑' F : {F : Finset (CylAxisDefect P i R) // CylAxisFamilyAllowed i R (B : Set _) F},
            ∏ d ∈ F.1, cylAxisWeight t R d) ≤
          ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) * B.card)) := by
  obtain ⟨C, t₀, hC, hb⟩ := cylThirdStage_patchBound
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht Λ _ P i hno hfin R hper hends hanti B
  let P' := cylRot i P
  let R' := axisRotatedConfig i R
  have hper' : CylPeriodic P' R' := cylPeriodic_rot hper
  have hends' : HasVerticalEnds R' := hasVerticalEnds_rot hends
  have hanti' : AntitoneIn 2 R' := antitoneIn_two_rot hanti
  let Q := cylQuotient P' hno hfin
  let W : Finset (QuotientOrientedFace Q) := cylRotWindow hno hfin R B
  have hWφ : (W : Set _) ⊆ cylQuotientFaces hno hfin R' := fun q hq =>
    (Finset.mem_filter.mp hq).2
  have hpatch := hb t ht P' hno hfin R' R' hper' hends' hanti' hper' hends' W hWφ
    (by intro q hq; exact absurd hq.1 (fun h => hq.2 h))
  have hvert := cylVerticalFamilySum_le_physicalFirstBudgetSum (hinj := hno) (hfin := hfin)
    hper' hends' hanti' t R' (W : Set _)
  let p : CylAxisDefect P i R → Prop := fun d => PlaneNoBubble (axisRotatedConfig i d.configuration)
  let ι : {d : CylAxisDefect P i R // p d} → CylAxisDefect P' 2 R' :=
    fun d => cylRotDefect d.1 d.2
  have hι : Function.Injective ι := cylRotDefect_injective
  let Φ : {F : Finset (CylAxisDefect P i R) // CylAxisFamilyAllowed i R (B : Set _) F} →
      {F' : Finset (CylAxisDefect P' 2 R') //
        CylVerticalFamilyAllowed (hinj := hno) (hfin := hfin) R' (W : Set _) F'} :=
    fun F => ⟨(F.1.subtype p).map ⟨ι, hι⟩, by
      obtain ⟨hnb, hsep, hfoot⟩ := F.2
      refine ⟨?_, ?_, ?_⟩
      · intro d' hd'
        obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hd'
        exact (hnb d.1 (Finset.mem_subtype.mp hd)).1
      · intro a ha b hb' hab q hq r hr
        obtain ⟨a0, ha0, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp hb'
        have hne' : a0.1 ≠ b0.1 := fun h => hab (by rw [Subtype.ext h])
        exact hsep a0.1 (Finset.mem_subtype.mp ha0) b0.1 (Finset.mem_subtype.mp hb0) hne' q hq r hr
      · intro d' hd'
        obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hd'
        rintro _ ⟨f', hf', rfl⟩
        have hf'' : f' ∈ axisReferenceFootprint 2 R'
            (nbhd2 (cylAxisSupportLift P' 2 d.1.support)) := by
          rw [axisReferenceFootprint_vertical]
          exact hf'
        have hmem := (mem_axisReferenceFootprint_rot_iff (i := i) R _ f').mp hf''
        have hB := hfoot d.1 (Finset.mem_subtype.mp hd) ⟨_, hmem, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_image.mpr ⟨cylRotOrbitEquiv P i (cylOrientedFace P (faceUnrot i f')),
            Finset.mem_image.mpr ⟨_, Finset.mem_coe.mp hB, rfl⟩, ?_⟩
          rw [cylRotOrbitEquiv_faceUnrot]
          rfl
        · exact ⟨f', hf''.1, rfl⟩⟩
  have hΦ : Function.Injective Φ := by
    intro F G hFG
    apply Subtype.ext
    have h1 : (F.1.subtype p).map ⟨ι, hι⟩ = (G.1.subtype p).map ⟨ι, hι⟩ :=
      congrArg Subtype.val hFG
    have h2 : F.1.subtype p = G.1.subtype p := Finset.map_injective _ h1
    ext d
    constructor
    · intro hd
      have : (⟨d, (F.2.1 d hd).2⟩ : {d // p d}) ∈ F.1.subtype p :=
        Finset.mem_subtype.mpr hd
      rw [h2] at this
      exact Finset.mem_subtype.mp this
    · intro hd
      have : (⟨d, (G.2.1 d hd).2⟩ : {d // p d}) ∈ G.1.subtype p :=
        Finset.mem_subtype.mpr hd
      rw [← h2] at this
      exact Finset.mem_subtype.mp this
  let w : {F' : Finset (CylAxisDefect P' 2 R') //
      CylVerticalFamilyAllowed (hinj := hno) (hfin := hfin) R' (W : Set _) F'} → ℝ≥0∞ :=
    fun F' => ∏ d ∈ F'.1, cylVerticalWeight t R' d
  have hw : ∀ F, ∏ d ∈ F.1, cylAxisWeight t R d = w (Φ F) := by
    intro F
    change _ = ∏ d ∈ (F.1.subtype p).map ⟨ι, hι⟩, cylVerticalWeight t R' d
    rw [Finset.prod_map]
    have : ∏ d ∈ F.1.subtype p, cylVerticalWeight t R' (ι d) =
        ∏ d ∈ F.1.subtype p, cylAxisWeight t R d.1 :=
      Finset.prod_congr rfl fun d _ => cylRotDefect_weight t d.1 d.2
    simp only [Function.Embedding.coeFn_mk]
    rw [this, Finset.prod_subtype_eq_prod_filter]
    refine (Finset.prod_congr ?_ fun _ _ => rfl).symm
    ext d
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, (F.2.1 d h).2⟩⟩
  calc (∑' F : {F : Finset (CylAxisDefect P i R) // CylAxisFamilyAllowed i R (B : Set _) F},
          ∏ d ∈ F.1, cylAxisWeight t R d)
      = ∑' F, w (Φ F) := tsum_congr hw
    _ ≤ ∑' F', w F' := ENNReal.tsum_comp_le_tsum_of_injective hΦ w
    _ ≤ _ := hvert.trans hpatch |>.trans (by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have := cylRotWindow_card_le hno hfin R B
      have h0 : ((W.card : ℝ)) ≤ B.card := by exact_mod_cast this
      have : (C * Real.exp (-t / 64)) * (W.card + ((cylEnergy P' R' : ℝ) - cylEnergy P' R')) ≤
          (C * Real.exp (-t / 64)) * B.card := by
        rw [sub_self, add_zero]
        exact mul_le_mul_of_nonneg_left h0 (by positivity)
      exact this)

end
end TiltedIsing.Impl.Interface
end
