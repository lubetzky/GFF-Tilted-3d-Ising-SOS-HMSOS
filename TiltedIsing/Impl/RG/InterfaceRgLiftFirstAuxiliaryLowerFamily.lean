-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerEnds
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalFamily
import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorStages
import TiltedIsing.Impl.Interface.InterfacePerturbedCylAxisStage
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds

/-! # Recovering the two lower defect families of a copied block -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem cylLowerFamily_of_sorting {L : Type} [AddCommGroup L] {G : L →+ Cube}
    (i : Fin 3) (hn : CylNoVerticalPeriod (cylRot i G)) (hf : CylFiniteIndex (cylRot i G))
    {σ τ : Cube → Bool} (hσ : CylSurface G σ) (hτ : CylSurface G τ)
    (hσ₂ : AntitoneIn 2 σ) (hτ₂ : AntitoneIn 2 τ)
    (hτsort : AntitoneIn i τ) (hτends : HasFiberEnds i τ)
    (hrot : PlaneNoBubble (axisRotatedConfig i σ)) (hsort : tetris i σ = τ) :
    ∃ (F : Finset (CylAxisDefect G i τ)) (hsep : CylAxisDefectFamilySeparated F),
      (∀ d ∈ F, d.support.Nonempty ∧ PlaneNoBubble (axisRotatedConfig i d.configuration)) ∧
        combineCylAxisDefectFamily G i τ F hsep = σ := by
  let ρ := axisRotatedConfig i τ
  let η := axisRotatedConfig i σ
  let P := cylRot i G
  have hρ : CylSurface P ρ := ⟨cylPeriodic_rot hτ.1, hasVerticalEnds_rot hτends⟩
  have hη : CylInterface P η := ⟨cylPeriodic_rot hσ.1, hrot⟩
  have hsort' : tetris 2 η = ρ := by rw [tetris_two_rot, hsort]
  obtain ⟨F, hsep, hne, hpatch⟩ :=
    cylVerticalFamily_of_sorting hn hf hρ hη (antitoneIn_two_rot hτsort) hsort'
  let cfg (d : ↥F) (c : Cube) := d.val.configuration (axisRotateCube i c)
  have inv (d : ↥F) : axisRotatedConfig i (cfg d) = d.val.configuration := by
    funext c
    change d.val.configuration (axisRotateCube i (axisUnrotateCube i c)) = _
    rw [axisRotateCube_axisUnrotateCube]
  have plane (c : Cube) : axisPlanePoint 2 (axisRotateCube i c) = axisPlanePoint i c := rfl
  have rhoAt (c : Cube) : ρ (axisRotateCube i c) = τ c :=
    congrArg τ (axisUnrotateCube_axisRotateCube i c)
  have etaAt (c : Cube) : η (axisRotateCube i c) = σ c :=
    congrArg σ (axisUnrotateCube_axisRotateCube i c)
  have off (d : ↥F) (c : Cube) (hc : axisPlanePoint i c ∉ cylAxisSupportLift G i d.val.support) :
      cfg d c = τ c := by
    change d.val.configuration (axisRotateCube i c) = τ c
    rw [← rhoAt c]
    exact cylDefect_eq_off_support d.val _ (by rwa [plane])
  have avoid (d : ↥F) (c : Cube)
      (hc : ∀ e ∈ F, e ≠ d.val →
        axisPlanePoint 2 (axisRotateCube i c) ∉ cylAxisSupportLift P 2 e.support) :
      cfg d c = σ c := by
    change d.val.configuration (axisRotateCube i c) = σ c
    rw [← etaAt c, ← hpatch]
    exact (combineCylAxisDefectFamily_eq_of_others_absent F hsep d.val d.property _ hc).symm
  have on (d : ↥F) (c : Cube) (hc : axisPlanePoint i c ∈ cylAxisSupportLift G i d.val.support) :
      cfg d c = σ c := by
    change d.val.configuration (axisRotateCube i c) = σ c
    rw [← etaAt c, ← hpatch]
    exact (combineCylAxisDefectFamily_eq_on_support F hsep d.val d.property _
      (by rwa [plane])).symm
  have anti (d : ↥F) : AntitoneIn 2 (cfg d) := by
    intro c
    let x := axisRotateCube i c
    let j := axisRotateDirection i 2
    have hstep : axisRotateCube i (stepCube c 2) = x + TiltedIsing.unitVec j := by
      have he : stepCube c 2 = c + TiltedIsing.unitVec 2 := by
        simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def]
      rw [he, axisRotateCube_step]
    let b : Bond := (x, j)
    by_cases h : axisPlanePoint i c ∈ cylAxisSupportLift G i d.val.support ∨
        axisPlanePoint i (stepCube c 2) ∈ cylAxisSupportLift G i d.val.support
    · have hdq : axisPlanePoint 2 b.1 ∈ cylAxisSupportLift P 2 d.val.support ∨
          axisPlanePoint 2 (b.1 + TiltedIsing.unitVec b.2) ∈ cylAxisSupportLift P 2 d.val.support := by
        change axisPlanePoint 2 (axisRotateCube i c) ∈ _ ∨
          axisPlanePoint 2 (x + TiltedIsing.unitVec j) ∈ _
        rw [← hstep, plane, plane]
        exact h
      have hother (e) (he : e ∈ F) (hne : e ≠ d.val) :=
        cylSeparated_defects_avoid_incident_face F hsep d.val e d.property he hne.symm b hdq
      rw [avoid d c (fun e he hn => (hother e he hn).1),
        avoid d (stepCube c 2) (fun e he hn => hstep ▸ (hother e he hn).2)]
      exact hσ₂ c
    · push Not at h
      rw [off d c h.1, off d (stepCube c 2) h.2]
      exact hτ₂ c
  have hcfg (d : ↥F) : CylInterface G (cfg d) := by
    refine ⟨?_, planeNoBubble_of_antitone2_ends (anti d) ?_⟩
    · intro v c
      change d.val.configuration (axisRotateCube i (c + G v)) = _
      rw [show axisRotateCube i (c + G v) = axisRotateCube i c + P v from map_add (axisRotateHom i) _ _]
      exact d.val.periodicBubbleFree.1 v _
    · apply hasFiberEndsTwo_iff.mp
      apply hasFiberEnds_of_two_choices (hasFiberEndsTwo_iff.mpr hσ.2) (hasFiberEndsTwo_iff.mpr hτ.2)
      intro c
      by_cases h : axisPlanePoint i c ∈ cylAxisSupportLift G i d.val.support
      · exact Or.inl (on d c h)
      · exact Or.inr (off d c h)
  let a (d : ↥F) : CylAxisDefect G i τ :=
    { configuration := cfg d
      support := d.val.support
      periodicBubbleFree := hcfg d
      tetrisImage := by
        apply axisRotatedConfig_injective (i := i)
        rw [← tetris_two_rot, inv]
        exact d.val.tetrisImage
      supportLiftEq := by
        rw [← axisDefectSupport_rot, inv]
        exact d.val.supportLiftEq
      connected := d.val.connected }
  let E := F.attach.image a
  have hE : CylAxisDefectFamilySeparated E := by
    intro d hd e he hne q hq r hr
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    have hue : u.val ≠ v.val := fun heq => hne (congrArg a (Subtype.ext heq))
    exact hsep u.val u.property v.val v.property hue q hq r hr
  refine ⟨E, hE, ?_, ?_⟩
  · intro d hd
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd
    refine ⟨hne u.val u.property, ?_⟩
    change PlaneNoBubble (axisRotatedConfig i (cfg u))
    rw [inv]
    exact u.val.periodicBubbleFree.2
  · funext c
    by_cases h : ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift G i d.support
    · obtain ⟨d, hd, hc⟩ := h
      let u : ↥F := ⟨d, hd⟩
      have hu : a u ∈ E := Finset.mem_image.mpr ⟨u, Finset.mem_attach _ _, rfl⟩
      rw [combineCylAxisDefectFamily_eq_on_support E hE (a u) hu c hc]
      exact on u c hc
    · rw [combineCylAxisDefectFamily_eq_off_support E hE c ?_]
      · have he := combineCylAxisDefectFamily_eq_off_support F hsep (axisRotateCube i c)
          (fun d hd hdc => h ⟨d, hd, by rwa [plane] at hdc⟩)
        rw [hpatch, etaAt, rhoAt] at he
        exact he.symm
      · intro d hd hc
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd
        exact h ⟨u.val, u.property, hc⟩

variable {S₀ : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S₀)
local notation "Λ" => diagonalLattice S₀.n S₀.Θ₁ S₀.Θ₂

/-- The lower stage copies have actual finite separated defect families on the destination
cylinder. Their supports are nonempty, and their spins pass the physical and sorting-frame
tests (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_lowerStageCopy_defectFamilies
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : InterfaceMatchingSector) (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀) (h₃N : AuxiliarySectorVerticalActive N)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := X.history.lower.intermediate
    let S := X.history.lower.finalSurface
    let φ := auxiliaryReference S₀
    let G := matchingPeriodHom N'
    ∃ T' S' : Cube → Bool,
      CylInterface G T' ∧ CylInterface G S' ∧ IsHMSOSSurface T' ∧ IsSosInputSurface S' ∧
      (∀ c, MeetsW W c → T' (c - D) = T (c - A) ∧ S' (c - D) = S (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T T' ∧ AuxiliaryStageCopySupport N' W A D φ S S' ∧
      (∀ c, S' (c - D) ≠ T' (c - D) ↔
        ∃ d : Λ, let x := c - G d
          IsWCube W x ∧ S (x - A) ≠ T (x - A)) ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 0 = 0 → T' = matchingSurface N') ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 0 ≠ 0 → tetris 0 T' = matchingSurface N') ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 1 = 0 → S' = T') ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 1 ≠ 0 → tetris 1 S' = T' ∧ HasFiberEnds 1 T') ∧
      (∃ (F : Finset (CylAxisDefect G 0 (matchingSurface N'))) (hsep : CylAxisDefectFamilySeparated F),
        (∀ d ∈ F, d.support.Nonempty ∧ PlaneNoBubble (axisRotatedConfig 0 d.configuration)) ∧
          combineCylAxisDefectFamily G 0 (matchingSurface N') F hsep = T') ∧
      (∃ (F : Finset (CylAxisDefect G 1 T')) (hsep : CylAxisDefectFamilySeparated F),
        (∀ d ∈ F, d.support.Nonempty ∧ PlaneNoBubble (axisRotatedConfig 1 d.configuration)) ∧
          combineCylAxisDefectFamily G 1 T' F hsep = S') := by
  intro N' a b A D W T S φ G
  obtain ⟨T', S', hT, hS, ht, hs, hcopy, htDiff, hsDiff, hdiff, h0, htSort, h1, hsSort⟩ :=
    auxiliaryLiftFirst_lowerStageCopy_rotatedNoBubble X P hP root hM hW
      N hL hN h₃M h₃N height
  refine ⟨T', S', hT, hS, ht, hs, hcopy, htDiff, hsDiff, hdiff, h0,
    fun h => (htSort h).1, h1, fun h => ⟨(hsSort h).1, (hsSort h).2.1⟩, ?_⟩
  have transport {L L' : AddSubgroup HexCoord} (e : L = L')
      (M : PeriodicHoneycombMatching L) (i : Fin 3)
      (hno : CylNoVerticalPeriod (cylRot i (matchingPeriodHom M)))
      (hfin : CylFiniteIndex (cylRot i (matchingPeriodHom M)))
      (he : HasFiberEnds i (matchingSurface M)) :
      CylNoVerticalPeriod (cylRot i (matchingPeriodHom (e ▸ M))) ∧
        CylFiniteIndex (cylRot i (matchingPeriodHom (e ▸ M))) ∧
        HasFiberEnds i (matchingSurface (e ▸ M)) := by
    cases e
    exact ⟨hno, hfin, he⟩
  have active (i : Fin 3) (hi : lozengeCount N.n N.Θ₁ N.Θ₂ N.matching i ≠ 0) :
      CylNoVerticalPeriod (cylRot i G) ∧ CylFiniteIndex (cylRot i G) ∧
        HasFiberEnds i (matchingSurface N') :=
    transport hL N.planeMatching i (cylRotNoVerticalPeriod_auxiliary N i (Nat.pos_of_ne_zero hi))
      (cylRotFiniteIndex_auxiliary N i (Nat.pos_of_ne_zero hi))
      (auxiliaryReference_hasFiberEnds N i hi)
  have emptyFamily (i : Fin 3) (σ : Cube → Bool) :
      ∃ (F : Finset (CylAxisDefect G i σ)) (hsep : CylAxisDefectFamilySeparated F),
        (∀ d ∈ F, d.support.Nonempty ∧ PlaneNoBubble (axisRotatedConfig i d.configuration)) ∧
          combineCylAxisDefectFamily G i σ F hsep = σ := by
    refine ⟨∅, fun _ hd => (Finset.notMem_empty _ hd).elim,
      fun _ hd => (Finset.notMem_empty _ hd).elim, ?_⟩
    funext c
    exact combineCylAxisDefectFamily_eq_off_support ∅ _ c
      (fun _ hd => (Finset.notMem_empty _ hd).elim)
  have hτ := antitoneIn_of_isMonotoneSurface
    (isMonotoneSurface_of_monotone3 (matchingSurface_monotone N'))
  have hT₂ := sosBudget_graph_antitone T' ht.1
  constructor
  · by_cases h : lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 0 = 0
    · rw [h0 h]
      exact emptyFamily 0 (matchingSurface N')
    · obtain ⟨hn, hf, he⟩ := active 0 h
      have hReference : CylSurface G (matchingSurface N') :=
        ⟨matchingSurface_periodic N', hasFiberEndsTwo_iff.mp (active 2 (Nat.ne_of_gt h₃N)).2.2⟩
      exact cylLowerFamily_of_sorting 0 hn hf ⟨hT.1, hT.2.1⟩ hReference hT₂ (hτ 2)
        (hτ 0) he (htSort h).2 (htSort h).1
  · by_cases h : lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 1 = 0
    · rw [h1 h]
      exact emptyFamily 1 T'
    · obtain ⟨hn, hf, _⟩ := active 1 h
      exact cylLowerFamily_of_sorting 1 hn hf ⟨hS.1, hS.2.1⟩ ⟨hT.1, hT.2.1⟩ hs hT₂
        (sosBudget_hmsos_antitone T' ht) (hsSort h).2.1 (hsSort h).2.2 (hsSort h).1

/-- Recover an actual lower defect family from the sorted surface pair.
A direction with zero count uses the empty family of the identity step. -/
theorem auxiliaryLiftFirst_lowerFamily_of_sorted {S : InterfaceMatchingSector}
    (h₃ : AuxiliarySectorVerticalActive S) (i : Fin 3) (hi : i ≠ 2)
    {σ τ : Cube → Bool}
    (hσ : CylSurface (auxiliaryPeriodMap S) σ) (hτ : CylSurface (auxiliaryPeriodMap S) τ)
    (hσ₂ : AntitoneIn 2 σ) (hτ₂ : AntitoneIn 2 τ) (hτi : AntitoneIn i τ)
    (hid : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i = 0 → σ = τ)
    (hsort : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i ≠ 0 → tetris i σ = τ) :
    ∃ (F : Finset (CylAxisDefect (auxiliaryPeriodMap S) i τ)) (hsep : CylAxisDefectFamilySeparated F),
      (∀ d ∈ F, d.support.Nonempty ∧ PlaneNoBubble (axisRotatedConfig i d.configuration)) ∧
        combineCylAxisDefectFamily (auxiliaryPeriodMap S) i τ F hsep = σ := by
  by_cases h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i = 0
  · rw [hid h]
    refine ⟨∅, fun _ hd => (Finset.notMem_empty _ hd).elim,
      fun _ hd => (Finset.notMem_empty _ hd).elim, ?_⟩
    funext c
    exact combineCylAxisDefectFamily_eq_off_support ∅ _ c
      (fun _ hd => (Finset.notMem_empty _ hd).elim)
  · exact cylLowerFamily_of_sorting i
      (cylRotNoVerticalPeriod_auxiliary S i (Nat.pos_of_ne_zero h))
      (cylRotFiniteIndex_auxiliary S i (Nat.pos_of_ne_zero h))
      hσ hτ hσ₂ hτ₂ hτi (auxiliarySector_hasFiberEnds_of_cylSurface S h₃ hτ i h)
      (auxiliaryLiftFirst_rotatedNoBubble_of_verticalGraph hi hσ₂ hσ.2
        (auxiliarySector_hasFiberEnds_of_cylSurface S h₃ hσ i h)) (hsort h)

end
end TiltedIsing.Impl.RG
