-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstVerticalBudget
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylAxisStage

/-! # Lift-first collection estimate in every active sorting direction -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

/-- A rotated face belongs to the revised footprint precisely when its
unrotated face belongs to the original footprint. Rotation leaves the
transverse support and the connected components unchanged. -/
theorem mem_cylLiftFirstFaces_rot_iff (i : Fin 3) (R : Cube → Bool)
    (D : Set (CylAxisSquareTorus P i)) (f : OrientedReferenceFace) :
    f ∈ cylLiftFirstFaces (cylRot i P) 2 (axisRotatedConfig i R) D ↔
      faceUnrot i f ∈ cylLiftFirstFaces P i R D := by
  change f ∈ liftFirstFaces 2 (axisRotatedConfig i R) (cylAxisSupportLift P i D) ↔
    faceUnrot i f ∈ liftFirstFaces i R (cylAxisSupportLift P i D)
  simp only [liftFirstFaces, Set.mem_iUnion, liftFirstComponentFaces,
    mem_axisReferenceFootprint_rot_iff]

/-- Actual separated defect families admitted by the lift-first window in
the sorting direction, with the end test in that direction's rotated frame. -/
def CylLiftFirstAxisFamilyAllowed (i : Fin 3) (R : Cube → Bool) (B : Set (CylOrientedFace P))
    (F : Finset (CylAxisDefect P i R)) : Prop :=
  (∀ d ∈ F, d.support.Nonempty ∧ PlaneNoBubble (axisRotatedConfig i d.configuration)) ∧
    CylAxisDefectFamilySeparated F ∧
    ∀ d ∈ F, cylOrientedFace P '' cylLiftFirstFaces P i R d.support ⊆ B

/-- One inverse sorting step in the direction `i`, summed over the allowed families of defects with
footprints in `B`: at most `exp(ε_t |B|)`, with constants uniform in the period map, the direction,
the reference and the window (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Proposition 3.25 [`prop:interface-positive-budget`] read in the direction `i`). -/
theorem cylLiftFirstAxisStage_bound :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (i : Fin 3)
        (hno : CylNoVerticalPeriod (cylRot i P)) (hfin : CylFiniteIndex (cylRot i P))
        (R : Cube → Bool) (hper : CylPeriodic P R) (hends : HasFiberEnds i R)
        (hanti : AntitoneIn i R) (B : Finset (CylOrientedFace P)),
        (∑' F : {F : Finset (CylAxisDefect P i R) // CylLiftFirstAxisFamilyAllowed i R (B : Set _) F},
            ∏ d ∈ F.1, cylAxisWeight t R d) ≤
          ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) * B.card)) := by
  obtain ⟨C, t₀, hC, hb⟩ := liftFirstCollectionSum_uniform
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht Λ _ P i hno hfin R hper hends hanti B
  let P' := cylRot i P
  let R' := axisRotatedConfig i R
  have hper' : CylPeriodic P' R' := cylPeriodic_rot hper
  have hends' : HasVerticalEnds R' := hasVerticalEnds_rot hends
  have hanti' : AntitoneIn 2 R' := antitoneIn_two_rot hanti
  let Q := cylQuotient P' hno hfin
  let W : Finset (QuotientOrientedFace Q) := cylRotWindow hno hfin R B
  have hpatch := hb t ht Q (cylQuotientHeight hno hfin hper' hends') W
  have hvert := cylLiftFirstVerticalFamilySum_le_collectionSum (hinj := hno) (hfin := hfin)
    hper' hends' hanti' t W
  let p : CylAxisDefect P i R → Prop := fun d => PlaneNoBubble (axisRotatedConfig i d.configuration)
  let ι : {d : CylAxisDefect P i R // p d} → CylAxisDefect P' 2 R' :=
    fun d => cylRotDefect d.1 d.2
  have hι : Function.Injective ι := cylRotDefect_injective
  let Φ : {F : Finset (CylAxisDefect P i R) // CylLiftFirstAxisFamilyAllowed i R (B : Set _) F} →
      {F' : Finset (CylAxisDefect P' 2 R') //
        CylLiftFirstVerticalFamilyAllowed (hinj := hno) (hfin := hfin) (W : Set _) F'} :=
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
        have hmem := (mem_cylLiftFirstFaces_rot_iff i R d.1.support f').mp hf'
        have hB := hfoot d.1 (Finset.mem_subtype.mp hd) ⟨_, hmem, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_image.mpr ⟨cylRotOrbitEquiv P i (cylOrientedFace P (faceUnrot i f')),
            Finset.mem_image.mpr ⟨_, Finset.mem_coe.mp hB, rfl⟩, ?_⟩
          rw [cylRotOrbitEquiv_faceUnrot]
          rfl
        · obtain ⟨_, _, hface⟩ := Set.mem_iUnion₂.mp hf'
          exact ⟨f', hface.1, rfl⟩⟩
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
      CylLiftFirstVerticalFamilyAllowed (hinj := hno) (hfin := hfin) (W : Set _) F'} → ℝ≥0∞ :=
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
  calc (∑' F : {F : Finset (CylAxisDefect P i R) // CylLiftFirstAxisFamilyAllowed i R (B : Set _) F},
          ∏ d ∈ F.1, cylAxisWeight t R d)
      = ∑' F, w (Φ F) := tsum_congr hw
    _ ≤ ∑' F', w F' := ENNReal.tsum_comp_le_tsum_of_injective hΦ w
    _ ≤ _ := hvert.trans hpatch |>.trans (by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have := cylRotWindow_card_le hno hfin R B
      have h0 : ((W.card : ℝ)) ≤ B.card := by exact_mod_cast this
      exact mul_le_mul_of_nonneg_left h0 (by positivity))

end
end TiltedIsing.Impl.Interface
