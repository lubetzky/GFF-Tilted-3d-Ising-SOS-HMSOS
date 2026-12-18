-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceReanchoredChartObservation
public import TiltedIsing.Impl.Interface.InterfacePeriodicReanchorVisible
public import TiltedIsing.Impl.Interface.InterfaceChartReanchorObservation
import TiltedIsing.Impl.Interface.InterfacePlanarSwapPhysicalSummability
import TiltedIsing.Impl.Interface.InterfaceCarrierFaces
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRetainedEnlargement

/-! # Restricted PMFs on diagonally reanchored charts

The comparison uses a common aligned reference patch, then returns each
history and its observation to its own volume coordinates (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG
open scoped Classical ENNReal
noncomputable section

private theorem reanchored_cast_confined {φ ψ : PlanarFootprintReference}
    (h : φ = ψ) (H : InterfaceFinitePlanarHistory φ) (W : Finset Cube) :
    ((h ▸ H : InterfaceFinitePlanarHistory ψ)).ConfinedTo W ↔ H.ConfinedTo W := by
  subst ψ
  rfl

private theorem reanchored_cast_weight {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (keep : U.family.Label none → Prop) {φ ψ : PlanarFootprintReference}
    (h : φ = ψ) (H : InterfaceFinitePlanarHistory φ) :
    interfacePerturbedPlanarHistoryWeight U β keep (h ▸ H : InterfaceFinitePlanarHistory ψ) =
      interfacePerturbedPlanarHistoryWeight U β keep H := by
  subst ψ
  rfl

private theorem reanchored_observation_code
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n a b : ℕ+}
    (ψ : PeriodicTorusSurface n a b) (hψ : IsMonotoneSurface ψ.1)
    (J : ℤ) (origin : Cube)
    (ch cha : InterfaceHistoryChart n a b)
    (hsheet : (ch.translate (sosMixedLiftTranslation J)).W = cha.W)
    (W Wa : Finset (InterfaceFaceOf n a b))
    (G : InterfaceFinitePlanarHistory (planarHistory_reference ψ hψ))
    (Ha : InterfaceFinitePlanarHistory (planarHistory_reference (sosMixedLiftTranslateReference J ψ)
      (sosMixedLiftTranslate_monotone J ψ hψ)))
    (hG : G.ConfinedTo ch.W) (hHa : Ha.ConfinedTo cha.W)
    (hGa : ((planarHistory_reference_diagonal_translate ψ hψ J) ▸
      G.shift (-sosMixedLiftTranslation J) : InterfaceFinitePlanarHistory _) = Ha)
    (X : InterfacePerturbedWindowHistories (interfaceWitnessEnlargementAtReference (φ := ψ) (hφ := hψ) U β) W)
    (Y : InterfacePerturbedWindowHistories (interfaceWitnessEnlargementAtReference
      (φ := sosMixedLiftTranslateReference J ψ) (hφ := sosMixedLiftTranslate_monotone J ψ hψ) U β) Wa)
    (hX : (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 =
      interfaceCopyHistory ch G hG.1 hG.2)
    (hY : (interfaceBudgetCompatibleCollectionHistoryEquiv Wa Y.1).1 =
      interfaceCopyHistory cha Ha hHa.1 hHa.2)
    (O : Finset (QuotientHexVertex (diagonalLattice n a b))) :
    let d := sosMixedLiftTranslation J
    let visible := interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) O
    interfaceChartObservationRelative origin
        (interfaceChartObservationCode cha (interfacePerturbedWindowObservation _ visible Y)) =
      interfaceChartObservationRelative (origin - d)
        (interfaceChartObservationCode ch (interfacePerturbedWindowObservation _ visible X)) := by
  intro d visible
  subst Ha
  obtain ⟨hGaC, hc⟩ := interfaceCopyHistory_diagonal_translate ψ hψ J ch G hG
  have hYcopy : (interfaceBudgetCompatibleCollectionHistoryEquiv Wa Y.1).1 =
      ((interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1).diagonalTranslate J := by
    rw [hY, hX]
    exact (interfaceCopyHistory_eq_of_sheet_eq (ch.translate d) cha hsheet _ hGaC hHa).symm.trans hc
  have hAtoms : Y.1.1 = X.1.1.image (fun z => z.diagonalTranslate J) := by
    have hYat := congrArg Subtype.val ((interfaceBudgetCompatibleCollectionHistoryEquiv Wa).left_inv Y.1)
    have hXat := congrArg Subtype.val ((interfaceBudgetCompatibleCollectionHistoryEquiv W).left_inv X.1)
    rw [← hYat, ← hXat]
    change interfaceHistoryAtoms (interfaceBudgetCompatibleCollectionHistoryEquiv Wa Y.1).1 =
      (interfaceHistoryAtoms (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1).image _
    rw [hYcopy, interfaceHistoryAtoms_diagonalTranslate]
  have hvisible := interfaceWindowObservation_diagonalTranslate_of_atoms U β J O X Y hAtoms
  let obs := interfacePerturbedWindowObservation _ visible X
  have hcode := interfaceChartObservationRelative_diagonalTranslate ch (origin - d) J obs
  change interfaceChartObservationRelative (origin - d + d)
      (interfaceChartObservationCode (ch.translate d)
        (obs.image (Finset.image (Finset.image (fun z => z.diagonalTranslate J))))) =
    interfaceChartObservationRelative (origin - d) (interfaceChartObservationCode ch obs) at hcode
  have hsheetCode (Q : Finset (Finset (Finset (@InterfaceProposedGroupHistory n a b
      (sosMixedLiftTranslateReference J ψ) (sosMixedLiftTranslate_monotone J ψ hψ))))) :
      interfaceChartObservationCode (ch.translate d) Q = interfaceChartObservationCode cha Q := by
    let ψa := sosMixedLiftTranslateReference J ψ
    let hψa := sosMixedLiftTranslate_monotone J ψ hψ
    have hfun : @interfaceChartAtomCode n a b ψa hψa (ch.translate d) =
        @interfaceChartAtomCode n a b ψa hψa cha := by
      funext z
      unfold interfaceChartAtomCode
      rw [hsheet]
    unfold interfaceChartObservationCode
    exact congrArg (fun f => Q.image (fun g => g.image (fun D => D.image f))) hfun
  change interfacePerturbedWindowObservation _ visible Y =
    obs.image (Finset.image (Finset.image (fun z => z.diagonalTranslate J))) at hvisible
  rwa [sub_add_cancel, ← hvisible, hsheetCode] at hcode

private theorem reanchored_observation_groups
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n a b : ℕ+}
    (ψ : PeriodicTorusSurface n a b) (hψ : IsMonotoneSurface ψ.1)
    (J : ℤ) (origin : Cube)
    (ch cha : InterfaceHistoryChart n a b)
    (hsheet : (ch.translate (sosMixedLiftTranslation J)).W = cha.W)
    (W Wa : Finset (InterfaceFaceOf n a b))
    (G : InterfaceFinitePlanarHistory (planarHistory_reference ψ hψ))
    (Ha : InterfaceFinitePlanarHistory (planarHistory_reference (sosMixedLiftTranslateReference J ψ)
      (sosMixedLiftTranslate_monotone J ψ hψ)))
    (hG : G.ConfinedTo ch.W) (hHa : Ha.ConfinedTo cha.W)
    (hGa : ((planarHistory_reference_diagonal_translate ψ hψ J) ▸
      G.shift (-sosMixedLiftTranslation J) : InterfaceFinitePlanarHistory _) = Ha)
    (X : InterfacePerturbedWindowHistories (interfaceWitnessEnlargementAtReference (φ := ψ) (hφ := hψ) U β) W)
    (Y : InterfacePerturbedWindowHistories (interfaceWitnessEnlargementAtReference
      (φ := sosMixedLiftTranslateReference J ψ) (hφ := sosMixedLiftTranslate_monotone J ψ hψ) U β) Wa)
    (hX : (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 =
      interfaceCopyHistory ch G hG.1 hG.2)
    (hY : (interfaceBudgetCompatibleCollectionHistoryEquiv Wa Y.1).1 =
      interfaceCopyHistory cha Ha hHa.1 hHa.2)
    (O : Finset (QuotientHexVertex (diagonalLattice n a b))) :
    let d := sosMixedLiftTranslation J
    let visible := interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) O
    let enl := interfaceWitnessEnlargementAtReference (φ := ψ) (hφ := hψ) U β
    let enla := interfaceWitnessEnlargementAtReference
      (φ := sosMixedLiftTranslateReference J ψ) (hφ := sosMixedLiftTranslate_monotone J ψ hψ) U β
    let obs := interfacePerturbedWindowObservation enl visible X
    let obsa := interfacePerturbedWindowObservation enla visible Y
    ∃ E : ↥obs ≃ ↥obsa, ∀ g : ↥obs,
      interfaceChartObservationRelative origin (interfaceChartObservationCode cha {(E g).1}) =
        interfaceChartObservationRelative (origin - d) (interfaceChartObservationCode ch {g.1}) ∧
      (E g).1 = g.1.image (Finset.image (fun z => z.diagonalTranslate J)) ∧
      (EnlargedGas.mixedFamilyPattern enla (E g).1 : Set _) =
        interfaceDiagonalFaceEquiv n a b J '' (EnlargedGas.mixedFamilyPattern enl g.1 : Set _) := by
  intro d visible enl enla obs obsa
  subst Ha
  obtain ⟨hGaC, hc⟩ := interfaceCopyHistory_diagonal_translate ψ hψ J ch G hG
  have hYcopy : (interfaceBudgetCompatibleCollectionHistoryEquiv Wa Y.1).1 =
      ((interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1).diagonalTranslate J := by
    rw [hY, hX]
    exact (interfaceCopyHistory_eq_of_sheet_eq (ch.translate d) cha hsheet _ hGaC hHa).symm.trans hc
  have hAtoms : Y.1.1 = X.1.1.image (fun z => z.diagonalTranslate J) := by
    have hYat := congrArg Subtype.val ((interfaceBudgetCompatibleCollectionHistoryEquiv Wa).left_inv Y.1)
    have hXat := congrArg Subtype.val ((interfaceBudgetCompatibleCollectionHistoryEquiv W).left_inv X.1)
    rw [← hYat, ← hXat]
    change interfaceHistoryAtoms (interfaceBudgetCompatibleCollectionHistoryEquiv Wa Y.1).1 =
      (interfaceHistoryAtoms (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1).image _
    rw [hYcopy, interfaceHistoryAtoms_diagonalTranslate]
  have hvisible : obsa = obs.image (Finset.image (Finset.image (fun z => z.diagonalTranslate J))) :=
    interfaceWindowObservation_diagonalTranslate_of_atoms U β J O X Y hAtoms
  let move := Finset.image (Finset.image (fun z : @InterfaceProposedGroupHistory n a b ψ hψ =>
    z.diagonalTranslate J))
  let f : ↥obs → ↥obsa := fun g => ⟨move g.1, hvisible.symm ▸ Finset.mem_image_of_mem _ g.2⟩
  have hm : Function.Injective move := Finset.image_injective
    (Finset.image_injective (InterfaceProposedGroupHistory.diagonalTranslate_injective J))
  let E := Equiv.ofBijective f ⟨fun g g' h => Subtype.ext (hm (congrArg Subtype.val h)), by
    intro g
    rcases g with ⟨x', hx'⟩
    have hg : x' ∈ obs.image move := hvisible ▸ hx'
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hg
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩
  refine ⟨E, fun g => ⟨?_, rfl, ?_⟩⟩
  · have hcode := interfaceChartObservationRelative_diagonalTranslate ch (origin - d) J {g.1}
    change interfaceChartObservationRelative (origin - d + d)
      (interfaceChartObservationCode (ch.translate d) (Finset.image move {g.1})) = _ at hcode
    rw [sub_add_cancel, Finset.image_singleton] at hcode
    change _ = interfaceChartObservationRelative (origin - d) (interfaceChartObservationCode ch {g.1})
    rw [← hcode]
    congr 1
    unfold interfaceChartObservationCode
    have ha : @interfaceChartAtomCode n a b (sosMixedLiftTranslateReference J ψ)
        (sosMixedLiftTranslate_monotone J ψ hψ) (ch.translate d) =
        @interfaceChartAtomCode n a b (sosMixedLiftTranslateReference J ψ)
        (sosMixedLiftTranslate_monotone J ψ hψ) cha := by
      funext z
      unfold interfaceChartAtomCode
      rw [hsheet]
    rw [ha]
    rfl
  · change (↑(EnlargedGas.mixedFamilyPattern enla (move g.1)) : Set (InterfaceFaceOf n a b)) = _
    have hmove (D : Finset (@InterfaceProposedGroupHistory n a b ψ hψ)) :
        enla (D.image (fun z => z.diagonalTranslate J)) =
          (enl D).map (interfaceDiagonalFaceEquiv n a b J).toEmbedding :=
      interfaceWitnessEnlargementAtReference_diagonalTranslate U β D J
    ext q
    simp only [Finset.mem_coe, EnlargedGas.mixedFamilyPattern, move, Finset.mem_biUnion,
      Finset.mem_image, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨D, hD, rfl⟩, hq⟩
      rw [hmove] at hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      exact ⟨p, ⟨D, hD, hp⟩, rfl⟩
    · rintro ⟨p, ⟨D, hD, hp⟩, rfl⟩
      refine ⟨_, ⟨D, hD, rfl⟩, ?_⟩
      rw [hmove]
      exact Finset.mem_map.mpr ⟨p, hp, rfl⟩

private theorem reanchored_patternLaw
    {X Y O : Type} {φ ψ ψa : PlanarFootprintReference}
    {F F' : Set OrientedReferenceFace}
    (s : InterfacePlanarPatternHistory φ F ≃ InterfacePlanarPatternHistory ψa F)
    (t : InterfacePlanarPatternHistory ψ F' ≃ InterfacePlanarPatternHistory ψa F)
    (rφ : InterfaceFinitePlanarHistory φ → Prop) (rψ : InterfaceFinitePlanarHistory ψ → Prop)
    (ra : InterfaceFinitePlanarHistory ψa → Prop)
    (hs : ∀ H, rφ H.1 ↔ ra (s H).1) (ht : ∀ H, ra (t H).1 ↔ rψ H.1)
    (e : X ≃ {H : InterfacePlanarPatternHistory φ F // rφ H.1})
    (e' : Y ≃ {H : InterfacePlanarPatternHistory ψ F' // rψ H.1})
    (w : X → ℝ≥0∞) (w' : Y → ℝ≥0∞)
    (wp : InterfaceFinitePlanarHistory φ → ℝ≥0∞) (wp' : InterfaceFinitePlanarHistory ψ → ℝ≥0∞)
    (wa : InterfaceFinitePlanarHistory ψa → ℝ≥0∞)
    (hw : ∀ x, wp (e x).1.1 = w x) (hw' : ∀ y, wp' (e' y).1.1 = w' y)
    (hsw : ∀ H, wa (s H).1 = wp H.1) (htw : ∀ H, wa (t H).1 = wp' H.1)
    (obs : X → O) (obs' : Y → O)
    (hobs : ∀ x y, (t (e' y).1).1 = (s (e x).1).1 → obs' y = obs x)
    (h0 : (∑' x, w x) ≠ 0) (h0' : (∑' y, w' y) ≠ 0)
    (hf : (∑' x, w x) ≠ ⊤) (hf' : (∑' y, w' y) ≠ ⊤) :
    (PMF.normalize w h0 hf).map obs = (PMF.normalize w' h0' hf').map obs' := by
  let se := s.subtypeEquiv (p := fun H => rφ H.1) (q := fun H => ra H.1) hs
  let te := t.subtypeEquiv (p := fun H => rψ H.1) (q := fun H => ra H.1) (fun H => (ht H).symm)
  let right := e'.trans te
  let τ := e.trans (se.trans right.symm)
  have val (x : X) : (t (e' (τ x)).1).1 = (s (e x).1).1 :=
    congrArg (fun H => H.1.1) (right.apply_symm_apply (se (e x)))
  refine interfacePerturbedObservedLaw_eq_of_weightPreservingEquiv τ w w' obs obs' h0 h0' hf hf'
    (fun x => ?_) (fun x => hobs x (τ x) (val x))
  rw [← hw' (τ x), ← htw, val x, hsw, hw]

private theorem reanchored_patternSupport
    {X Y O O' : Type} {φ ψ ψa : PlanarFootprintReference}
    {F F' : Set OrientedReferenceFace}
    (s : InterfacePlanarPatternHistory φ F ≃ InterfacePlanarPatternHistory ψa F)
    (t : InterfacePlanarPatternHistory ψ F' ≃ InterfacePlanarPatternHistory ψa F)
    (rφ : InterfaceFinitePlanarHistory φ → Prop) (rψ : InterfaceFinitePlanarHistory ψ → Prop)
    (ra : InterfaceFinitePlanarHistory ψa → Prop)
    (hs : ∀ H, rφ H.1 ↔ ra (s H).1) (ht : ∀ H, ra (t H).1 ↔ rψ H.1)
    (e : X ≃ {H : InterfacePlanarPatternHistory φ F // rφ H.1})
    (e' : Y ≃ {H : InterfacePlanarPatternHistory ψ F' // rψ H.1})
    (w : X → ℝ≥0∞) (w' : Y → ℝ≥0∞)
    (wp : InterfaceFinitePlanarHistory φ → ℝ≥0∞) (wp' : InterfaceFinitePlanarHistory ψ → ℝ≥0∞)
    (wa : InterfaceFinitePlanarHistory ψa → ℝ≥0∞)
    (hw : ∀ x, wp (e x).1.1 = w x) (hw' : ∀ y, wp' (e' y).1.1 = w' y)
    (hsw : ∀ H, wa (s H).1 = wp H.1) (htw : ∀ H, wa (t H).1 = wp' H.1)
    (obs : X → O) (obs' : Y → O') (R : O → O' → Prop)
    (hobs : ∀ x y, (t (e' y).1).1 = (s (e x).1).1 → R (obs x) (obs' y))
    (h0 : (∑' x, w x) ≠ 0) (h0' : (∑' y, w' y) ≠ 0)
    (hf : (∑' x, w x) ≠ ⊤) (hf' : (∑' y, w' y) ≠ ⊤) :
    ∀ x ∈ ((PMF.normalize w h0 hf).map obs).support,
      ∃ y ∈ ((PMF.normalize w' h0' hf').map obs').support, R x y := by
  let se := s.subtypeEquiv (p := fun H => rφ H.1) (q := fun H => ra H.1) hs
  let te := t.subtypeEquiv (p := fun H => rψ H.1) (q := fun H => ra H.1) (fun H => (ht H).symm)
  let right := e'.trans te
  let τ := e.trans (se.trans right.symm)
  have val (x : X) : (t (e' (τ x)).1).1 = (s (e x).1).1 :=
    congrArg (fun H => H.1.1) (right.apply_symm_apply (se (e x)))
  intro o ho
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have weight : w' (τ x) = w x := by
    rw [← hw' (τ x), ← htw, val x, hsw, hw]
  refine ⟨obs' (τ x), (PMF.mem_support_map_iff _ _ _).mpr ⟨τ x, ?_, rfl⟩,
    hobs x (τ x) (val x)⟩
  rw [PMF.mem_support_normalize_iff, weight]
  exact (PMF.mem_support_normalize_iff _ _ _).mp hx

/-- Above the explicit chart thresholds, the physical restricted PMFs
agree in relative coordinates if a diagonal offset aligns the reference
faces on the enlarged ball. -/
theorem interfaceRestrictedBallKernel_eq_of_reanchored_common_ball
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ {n a b n' a' b' : ℕ+}
      (hn₃ : 3 ≤ (n : ℕ)) (hn₃' : 3 ≤ (n' : ℕ))
      (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
      (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
      (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
      (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b')
      (o : DiagonalPoint) (r : ℝ), 0 ≤ r →
    let K : ℤ := ⌈3 * r⌉ + 6
    let ω : ℤ := 8 * K
    let D : ℤ := 49 * K + 8
    ∀ (_hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
      (_hn' : 4 * (ω : ℝ) + 16 < c * (n' : ℝ)),
      6 * ((D : ℝ) + 8) < (n : ℝ) → 6 * ((D : ℝ) + 8) < (n' : ℝ) →
      6 * (r + historyRadius β + 10) < (n : ℝ) →
      6 * (r + historyRadius β + 10) < (n' : ℝ) →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    let φ := interfaceReferenceSurface M
    let ψ := interfaceReferenceSurface M'
    ∀ (J : ℤ) (origin : Cube),
    (∀ q, periodDistance true (triangleCenter (plaquetteEdge q.1.1 q.1.2).1) o ≤
        r + historyRadius β + 9 →
      (q ∈ orientedReferenceFaces φ.1 ↔ q ∈ orientedReferenceFaces (sosMixedLiftTranslateReference J ψ).1)) →
    ∀ A₀ : Finset HexVertex,
      (∀ v ∈ A₀, periodDistance true (triangleCenter v) o ≤ r / 2) →
    let T := sosTriangleBall n a b (flatTorusProjection n a b o) r
    let T' := sosTriangleBall n' a' b' (flatTorusProjection n' a' b' o) r
    let W := interfacePerturbedWindowFaces φ T
    let W' := interfacePerturbedWindowFaces ψ T'
    let keep := interfacePerturbedRetainClosedContactInWindow U hn₃ M.1 M.2 φ T
    let keep' := interfacePerturbedRetainClosedContactInWindow U hn₃' M'.1 M'.2 ψ T'
    let E := interfaceWitnessEnlargement U β M
    let E' := interfaceWitnessEnlargement U β M'
    let vis := interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b)
      (A₀.image (quotientHex (diagonalLattice n a b)))
    let vis' := interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b')
      (A₀.image (quotientHex (diagonalLattice n' a' b')))
    ∃ (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
      (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
        U β hn₃ M.1 M.2 keep W ≠ ⊤)
      (hf' : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M')
        U β hn₃' M'.1 M'.2 keep' W' ≠ ⊤),
      (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃ M.1 M.2 keep E W vis hf).map
        (interfaceChartObservationRelative origin ∘ interfaceChartObservationCode ch) =
      (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃' M'.1 M'.2 keep' E' W' vis' hf').map
        (interfaceChartObservationRelative (origin - sosMixedLiftTranslation J) ∘ interfaceChartObservationCode ch') := by
  obtain ⟨β₁, hswap⟩ := interfacePlanarWindowClass_swap_iff_of_reference_window_chart U U
  obtain ⟨β₂, hobs⟩ := interfaceChartWindowObservationCode_eq_of_reference_swap U U
  obtain ⟨β₃, hfinite⟩ := interfacePlanarPhysicalSwap_finite_window U
  refine ⟨max (max β₁ β₂) (max β₃ U.threshold), ?_⟩
  intro β hβ n a b n' a' b' hn₃ hn₃' M M' c hc hc1 ha hb ha' hb' o r hr K ω D
    hn hn' hnD hnD' ht ht' hs hs' φ ψ J origin hcommon A₀ hA₀ T T' W W' keep keep' E E' vis vis'
  have hβ₁ : β₁ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ)
  have hβ₂ : β₂ ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ)
  have hβ₃ : β₃ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ)
  have hβU : U.threshold ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
  let hφ := sosPhysicalImageReference_monotone M
  let hψ := sosPhysicalImageReference_monotone M'
  let d := sosMixedLiftTranslation J
  let ψa := sosMixedLiftTranslateReference J ψ
  let hψa := sosMixedLiftTranslate_monotone J ψ hψ
  have hR : 0 ≤ historyRadius β := by unfold historyRadius; positivity
  have ht₀ : 6 * (r + 4) < (n : ℝ) := by linarith
  have ht₀' : 6 * (r + 4) < (n' : ℝ) := by linarith
  have hK0 : 0 ≤ ⌈3 * r⌉ := Int.ceil_nonneg (by positivity)
  have hω0 : 0 ≤ ω := by dsimp [ω, K]; omega
  let R : ℤ := ⌈3 * r⌉ + 4
  have hRD : R ≤ D := by dsimp [R, D, K]; omega
  have hD0 : 0 ≤ D := by dsimp [D, K]; omega
  have hrD : r ≤ (D : ℝ) + 8 := by
    dsimp [D, K]
    push_cast
    linarith [Int.le_ceil (3 * r)]
  have hsmallFor {m : ℕ+} (hm : 6 * ((D : ℝ) + 8) < (m : ℝ)) :
      2 * (D + R + 3) < ((m : ℕ) : ℤ) ∧ 2 * R + 4 ≤ ((m : ℕ) : ℤ) := by
    have hRD' : (R : ℝ) ≤ (D : ℝ) := by exact_mod_cast hRD
    have hD0' : (0 : ℝ) ≤ D := by exact_mod_cast hD0
    have h₁ : ((2 * (D + R + 3) : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    have h₂ : ((2 * R + 4 : ℤ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  let Z := {v | ∀ t ∈ triangleRegion v, periodDistance true t o < r}
  let F := {q ∈ orientedReferenceFaces φ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
  let Fa := {q ∈ orientedReferenceFaces ψa.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
  let F' := {q ∈ orientedReferenceFaces ψ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
  obtain ⟨heF, A, hA, hA', hFA, hAi, hAi', hcoverA, hcoverA'⟩ :=
    interfaceContactPatch_exists_of_common_ball φ hφ ψa hψa o r ht₀ ht₀'
      (fun q h => hcommon q (by linarith))
  change F = Fa at heF
  have hφF : F ⊆ orientedReferenceFaces φ.1 := fun _ h => h.1
  have hψF : F ⊆ orientedReferenceFaces ψa.1 := hFA.trans hA'
  obtain ⟨L, B, hω, hbox, hD⟩ := interfaceWindowBox_exists_of_planar_ball φ hφ o r hr
  let ch := interfaceWindowBoxChart n a b c hc hc1 ha hb L B ω hω0 hω hn
  let cha := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L B ω hω0 hω hn'
  let L' := fun j => L j - J
  let B' := fun j => B j - J
  have hω' : ∀ j, B' j - L' j ≤ ω := by
    intro j
    dsimp only [B', L']
    linarith [hω j]
  let ch' := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L' B' ω hω0 hω' hn'
  have hsheet : (ch'.translate d).W = cha.W := by
    have hl : (fun j => L' j + J) = L := by funext j; simp [L']
    have hu : (fun j => B' j + J) = B := by funext j; simp [B']
    have h := interfaceWindowBoxChart_translate_sheet hc hc1 ha' hb' L' B' ω J hω0 hω'
      (fun j => by simpa [L', B'] using hω j) hn'
    simpa only [hl, hu] using h
  let Wa := interfacePerturbedWindowFaces ψa T'
  have hWa : Wa = W'.map (interfaceDiagonalFaceEquiv n' a' b' J).toEmbedding :=
    interfacePerturbedWindowFaces_diagonalTranslate ψ J T'
  have hW : (W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F :=
    interfaceWindowFaces_eq_planar_image φ hφ o r ht₀
  have hWaF : (Wa : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F :=
    (interfaceWindowFaces_eq_planar_image ψa hψa o r ht₀').trans
      (congrArg (Set.image (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b'))) heF.symm)
  have hFball (q : OrientedReferenceFace) (hq : q ∈ F) :
      periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r :=
    (hq.2 _ (by simp [SosLocalPlanarHistory.faceTile, projectedPlaquetteTriangles]) _
      (triangleCenter_mem_region _)).le
  have htri (v : HexVertex) (hv : v ∈ projectedFootprintTriangleSupport F) :
      periodDistance true (triangleCenter v) o ≤ (D : ℝ) + 8 := by
    obtain ⟨q, hq, he⟩ := hv
    have hvm : v ∈ projectedPlaquetteTriangles q.1 := by simpa [projectedPlaquetteTriangles] using he
    exact ((hq.2 v hvm _ (triangleCenter_mem_region v)).le.trans hrD)
  have hD₁ (x : Cube) (hx : x ∈ ch.W) : (hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hD x hx
  obtain ⟨e, he, hw⟩ := interfaceWindowWeightedPatternCopyEquiv_of_ball U β hβU hn₃ M
    c hc hc1 ha hb o r hr L B ω hω0 hω hn D (hsmallFor hnD).1 ht₀ (hsmallFor hnD).2
    hD hbox A hA hFA hAi hcoverA
  let A' := sosMixedTranslateOrientedFace J ⁻¹' A
  have hFAeq : sosMixedTranslateOrientedFace J '' F' = F :=
    (interfacePlanarWindowFaces_diagonalTranslate ψ J Z).symm.trans heF.symm
  have hAAeq : sosMixedTranslateOrientedFace J '' A' = A :=
    Set.image_preimage_eq _ (sosMixedTranslateOrientedFaceEquiv J).surjective
  have ref (q : OrientedReferenceFace) :
      sosMixedTranslateOrientedFace J q ∈ orientedReferenceFaces ψa.1 ↔
        q ∈ orientedReferenceFaces ψ.1 := by
    change _ ∈ orientedReferenceFaces (sosMixedLiftTranslateConfiguration J ψ.1) ↔ _
    rw [← sosMixedLiftTranslate_orientedReferenceFaces]
    exact (sosMixedTranslateOrientedFaceEquiv J).injective.mem_set_image
  have hAphys : A' ⊆ orientedReferenceFaces ψ.1 := fun q hq => (ref q).mp (hA' hq)
  have hFimage (q : OrientedReferenceFace) (hq : q ∈ F') : sosMixedTranslateOrientedFace J q ∈ F := by
    rw [← hFAeq]
    exact Set.mem_image_of_mem _ hq
  have hFA' : F' ⊆ A' := fun q hq => hFA (hFimage q hq)
  have hAiPhys : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) A' := by
    intro x hx y hy he
    apply (sosMixedTranslateOrientedFaceEquiv J).injective
    apply hAi' hx hy
    rw [← interfaceDiagonalFaceEquiv_quotient, ← interfaceDiagonalFaceEquiv_quotient, he]
  have hcoverPhys (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces ψ.1)
      (hm : (↑(projectedPlaquetteTriangles q.1) ∩ Z).Nonempty) : q ∈ A' := by
    apply hcoverA' _ ((ref q).mpr hq)
    change (↑(projectedPlaquetteTriangles (interfaceTranslateBond d q.1)) ∩ Z).Nonempty
    rw [projectedPlaquetteTriangles_diagonalTranslate]
    exact hm
  have hbox' (q : OrientedReferenceFace) (hq : q ∈ F') :
      q.1.1 ∈ planarHistory_cubeBox L' B' := by
    have h := hbox _ (hFimage q hq)
    change q.1.1 + d ∈ planarHistory_cubeBox L B at h
    have h' := (interfaceCubeBox_mem_diagonalTranslate L' B' J q.1.1).mp
      (by simpa [L', B'] using h)
    exact h'
  have hD' (x : Cube) (hx : x ∈ ch'.W) : hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) ≤ D := by
    have hxc : x + d ∈ cha.W := hsheet ▸ (ch'.mem_translate_sheet_iff d x).mpr hx
    have hxa : x + d ∈ ch.W := hxc
    have he : diagProj (x + d) = diagProj x := by
      rw [interfaceCarrier_diagProj_add]
      have hz : diagProj d = (0, 0) := sosMixedLiftTranslation_diagProj J
      rw [hz]
      change diagProj x + (0 : HexCoord) = diagProj x
      exact add_zero (diagProj x)
    rw [← he]
    exact hD _ hxa
  obtain ⟨e', he', hw'⟩ := interfaceWindowWeightedPatternCopyEquiv_of_ball U β hβU hn₃' M'
    c hc hc1 ha' hb' o r hr L' B' ω hω0 hω' hn' D (hsmallFor hnD').1 ht₀' (hsmallFor hnD').2
    hD' hbox' A' hAphys hFA' hAiPhys hcoverPhys
  let Ea := interfaceWitnessEnlargementAtReference (φ := ψa) (hφ := hψa) U β
  let Pφ := planarHistory_reference φ hφ
  let Pψ := planarHistory_reference ψ hψ
  let Pψa := planarHistory_reference ψa hψa
  let s₀ := interfacePlanarSwap_equiv Pφ Pψa F hφF hψF
  obtain ⟨t, htval⟩ := interfacePlanarPatternHistory_diagonalTranslateEquiv ψ hψ J F' F hFAeq
  let rφ (H : InterfaceFinitePlanarHistory Pφ) := H ∈ InterfacePlanarWindowClass ch E W
  let rψ (H : InterfaceFinitePlanarHistory Pψ) := H ∈ InterfacePlanarWindowClass ch' E' W'
  let ra (H : InterfaceFinitePlanarHistory Pψa) := H ∈ InterfacePlanarWindowClass cha Ea Wa
  have hretSwap (H : InterfacePlanarPatternHistory Pφ F) : rφ H.1 ↔ ra (s₀ H).1 :=
    hswap β hβ₁ φ hφ ψa hψa c hc hc1 ha hb ha' hb' L B ω hω0 hω hn hn'
      o r (D : ℝ) hr hR hnD hnD' ht ht' hs hs' hD₁ F hφF hψF hbox hFball htri
      (fun q hq h => (hcommon q h).mp hq) (fun q hq h => (hcommon q h).mpr hq)
      W Wa hW hWaF H.1 H.2.1 H.2.2
  let href : planarHistory_referenceShift (-d) Pψ = Pψa :=
    planarHistory_reference_diagonal_translate ψ hψ J
  have shiftRetained (H : InterfacePlanarPatternHistory Pψ F') : ra (t H).1 ↔ rψ H.1 := by
    have hclass := interfacePlanarWindowClass_eq_of_sheet_eq (ch'.translate d) cha hsheet Ea Wa
    change (t H).1 ∈ InterfacePlanarWindowClass cha Ea Wa ↔ _
    rw [← hclass, htval H, hWa]
    by_cases hH : H.1.ConfinedTo ch'.W
    · exact interfacePlanarWindowClass_diagonalTranslate_of_confined U β J ch' W' H.1 hH
    · have hnH : ¬ ((href ▸ H.1.shift (-d) : InterfaceFinitePlanarHistory Pψa)).ConfinedTo
          (ch'.translate d).W := by
        intro h
        exact hH ((InterfaceFinitePlanarHistory.confinedTo_translate_iff ch' H.1 d).mp
          ((reanchored_cast_confined href _ _).mp h))
      exact iff_of_false (fun h => hnH h.1) (fun h => hH h.1)
  let kp := fun y => U.projectedCarrier none y ⊆ Z ∧ InterfacePlanarContactRetained U A F y
  let kp' := fun y => U.projectedCarrier none y ⊆ Z ∧ InterfacePlanarContactRetained U A' F' y
  have hshiftWeight (G : InterfacePlanarPatternHistory Pψ F') :
      interfacePerturbedPlanarHistoryWeight U β kp (t G).1 =
        interfacePerturbedPlanarHistoryWeight U β kp' G.1 := by
    have hwshift := interfacePerturbedPlanarHistoryWeight_diagonal_shift U β G.1 J Z A' F'
    rw [hAAeq, hFAeq] at hwshift
    rw [htval G]
    exact (reanchored_cast_weight U β kp href (G.1.shift (-d))).trans hwshift
  have hswapWeight (H : InterfacePlanarPatternHistory Pφ F) :
      interfacePerturbedPlanarHistoryWeight U β kp (s₀ H).1 =
        interfacePerturbedPlanarHistoryWeight U β kp H.1 :=
    interfacePlanarSwap_weight_eq_of_carrier_triangles U β kp φ hφ ψa hψa F hφF hψF H Z
      (fun q hq hZ => (hcommon q (by
        have h := (hZ _ (triangleCenter_mem_region _)).le
        linarith)).mp hq) (fun _ h => h.1)
  have hf := hfinite β hβ₃ hn₃ M keep T
  have hf' := hfinite β hβ₃ hn₃' M' keep' T'
  refine ⟨ch, ch', hf, hf', ?_⟩
  unfold interfacePerturbedRestrictedKernelOfFiniteSum
  rw [PMF.map_comp, PMF.map_comp]
  refine reanchored_patternLaw s₀ t rφ rψ ra hretSwap shiftRetained e e' _ _
    (interfacePerturbedPlanarHistoryWeight U β kp) (interfacePerturbedPlanarHistoryWeight U β kp')
    (interfacePerturbedPlanarHistoryWeight U β kp) hw hw' hswapWeight hshiftWeight _ _ ?_
    (interfacePerturbedWindowWeight_normalizer_ne_zero U β hn₃ M.1 M.2 keep E W)
    (interfacePerturbedWindowWeight_normalizer_ne_zero U β hn₃' M'.1 M'.2 keep' E' W')
    (ne_top_of_le_ne_top hf (interfacePerturbedWindowWeight_sum_le U β hn₃ M.1 M.2 keep E W))
    (ne_top_of_le_ne_top hf' (interfacePerturbedWindowWeight_sum_le U β hn₃' M'.1 M'.2 keep' E' W'))
  intro X X' hval
  let H := (e X).1
  let G := (e' X').1.1
  let Ha := (s₀ H).1
  have hGa : (href ▸ G.shift (-d) : InterfaceFinitePlanarHistory Pψa) = Ha :=
    (htval (e' X').1).symm.trans hval
  obtain ⟨hH, hX⟩ := he X
  obtain ⟨hG, hX'⟩ := he' X'
  obtain ⟨hHa, Y, hY⟩ := (hretSwap H).mp (e X).2
  have hshifted := reanchored_observation_code U β ψ hψ J origin ch' cha hsheet
    W' Wa G Ha hG hHa hGa X' Y hX' hY (A₀.image (quotientHex (diagonalLattice n' a' b')))
  have hsame := hobs β hβ₂ φ hφ ψa hψa c hc hc1 ha hb ha' hb' L B ω hω0 hω hn hn'
    o r (D : ℝ) hr hR hnD ht ht' hs hs' hD₁ F hφF hψF hbox hFball htri
    (fun q hq h => (hcommon q h).mp hq) W Wa hW hWaF H.1 H.2.1 H.2.2
    hH hHa X Y hX hY (A₀ : Set HexVertex) _ _
    Finset.coe_image Finset.coe_image (fun v hv => by linarith [hA₀ v hv])
  exact hshifted.symm.trans (congrArg (interfaceChartObservationRelative origin) hsame.symm)

/-- Above the explicit chart thresholds, the physical restricted PMFs
agree in relative coordinates if a diagonal offset aligns the reference
faces on the enlarged ball. -/
theorem interfaceRestrictedBallKernel_eq_of_reanchored_common_ball_withCharts
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ {n a b n' a' b' : ℕ+}
      (hn₃ : 3 ≤ (n : ℕ)) (hn₃' : 3 ≤ (n' : ℕ))
      (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
      (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
      (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
      (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b')
      (o : DiagonalPoint) (r : ℝ), 0 ≤ r →
    let K : ℤ := ⌈3 * r⌉ + 6
    let ω : ℤ := 8 * K
    let D : ℤ := 49 * K + 8
    ∀ (_hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
      (_hn' : 4 * (ω : ℝ) + 16 < c * (n' : ℝ)),
      6 * ((D : ℝ) + 8) < (n : ℝ) → 6 * ((D : ℝ) + 8) < (n' : ℝ) →
      6 * (r + historyRadius β + 10) < (n : ℝ) →
      6 * (r + historyRadius β + 10) < (n' : ℝ) →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    let φ := interfaceReferenceSurface M
    let ψ := interfaceReferenceSurface M'
    ∀ (J : ℤ) (origin : Cube),
    (∀ q, periodDistance true (triangleCenter (plaquetteEdge q.1.1 q.1.2).1) o ≤
        r + historyRadius β + 9 →
      (q ∈ orientedReferenceFaces φ.1 ↔ q ∈ orientedReferenceFaces (sosMixedLiftTranslateReference J ψ).1)) →
    ∀ A₀ : Finset HexVertex,
      (∀ v ∈ A₀, periodDistance true (triangleCenter v) o ≤ r / 2) →
    let T := sosTriangleBall n a b (flatTorusProjection n a b o) r
    let T' := sosTriangleBall n' a' b' (flatTorusProjection n' a' b' o) r
    let W := interfacePerturbedWindowFaces φ T
    let W' := interfacePerturbedWindowFaces ψ T'
    let keep := interfacePerturbedRetainClosedContactInWindow U hn₃ M.1 M.2 φ T
    let keep' := interfacePerturbedRetainClosedContactInWindow U hn₃' M'.1 M'.2 ψ T'
    let E := interfaceWitnessEnlargement U β M
    let E' := interfaceWitnessEnlargement U β M'
    let vis := interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b)
      (A₀.image (quotientHex (diagonalLattice n a b)))
    let vis' := interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b')
      (A₀.image (quotientHex (diagonalLattice n' a' b')))
    ∃ (L B L' B' : Fin 3 → ℤ) (hω0 : 0 ≤ ω)
      (hω : ∀ j, B j - L j ≤ ω) (hω' : ∀ j, B' j - L' j ≤ ω)
      (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
        U β hn₃ M.1 M.2 keep W ≠ ⊤)
      (hf' : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M')
        U β hn₃' M'.1 M'.2 keep' W' ≠ ⊤),
      ((W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) ''
        {q ∈ orientedReferenceFaces φ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1,
          ∀ t ∈ triangleRegion v, periodDistance true t o < r}) ∧
      ((W' : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') ''
        {q ∈ orientedReferenceFaces ψ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1,
          ∀ t ∈ triangleRegion v, periodDistance true t o < r}) ∧
      (∀ f ∈ W, ∃ v ∈ orientedReferenceFaces φ.1,
        v.1.1 ∈ planarHistory_cubeBox L B ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) v = f) ∧
      (∀ f ∈ W', ∃ v ∈ orientedReferenceFaces ψ.1,
        v.1.1 ∈ planarHistory_cubeBox L' B' ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') v = f) ∧
      (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃ M.1 M.2 keep E W vis hf).map
        (interfaceChartObservationRelative origin ∘ interfaceChartObservationCode (interfaceWindowBoxChart n a b c hc hc1 ha hb L B ω hω0 hω _hn)) =
      (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃' M'.1 M'.2 keep' E' W' vis' hf').map
        (interfaceChartObservationRelative (origin - sosMixedLiftTranslation J) ∘ interfaceChartObservationCode (interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L' B' ω hω0 hω' _hn')) := by
  obtain ⟨β₁, hswap⟩ := interfacePlanarWindowClass_swap_iff_of_reference_window_chart U U
  obtain ⟨β₂, hobs⟩ := interfaceChartWindowObservationCode_eq_of_reference_swap U U
  obtain ⟨β₃, hfinite⟩ := interfacePlanarPhysicalSwap_finite_window U
  refine ⟨max (max β₁ β₂) (max β₃ U.threshold), ?_⟩
  intro β hβ n a b n' a' b' hn₃ hn₃' M M' c hc hc1 ha hb ha' hb' o r hr K ω D
    hn hn' hnD hnD' ht ht' hs hs' φ ψ J origin hcommon A₀ hA₀ T T' W W' keep keep' E E' vis vis'
  have hβ₁ : β₁ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ)
  have hβ₂ : β₂ ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ)
  have hβ₃ : β₃ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ)
  have hβU : U.threshold ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
  let hφ := sosPhysicalImageReference_monotone M
  let hψ := sosPhysicalImageReference_monotone M'
  let d := sosMixedLiftTranslation J
  let ψa := sosMixedLiftTranslateReference J ψ
  let hψa := sosMixedLiftTranslate_monotone J ψ hψ
  have hR : 0 ≤ historyRadius β := by unfold historyRadius; positivity
  have ht₀ : 6 * (r + 4) < (n : ℝ) := by linarith
  have ht₀' : 6 * (r + 4) < (n' : ℝ) := by linarith
  have hK0 : 0 ≤ ⌈3 * r⌉ := Int.ceil_nonneg (by positivity)
  have hω0 : 0 ≤ ω := by dsimp [ω, K]; omega
  let R : ℤ := ⌈3 * r⌉ + 4
  have hRD : R ≤ D := by dsimp [R, D, K]; omega
  have hD0 : 0 ≤ D := by dsimp [D, K]; omega
  have hrD : r ≤ (D : ℝ) + 8 := by
    dsimp [D, K]
    push_cast
    linarith [Int.le_ceil (3 * r)]
  have hsmallFor {m : ℕ+} (hm : 6 * ((D : ℝ) + 8) < (m : ℝ)) :
      2 * (D + R + 3) < ((m : ℕ) : ℤ) ∧ 2 * R + 4 ≤ ((m : ℕ) : ℤ) := by
    have hRD' : (R : ℝ) ≤ (D : ℝ) := by exact_mod_cast hRD
    have hD0' : (0 : ℝ) ≤ D := by exact_mod_cast hD0
    have h₁ : ((2 * (D + R + 3) : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    have h₂ : ((2 * R + 4 : ℤ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  let Z := {v | ∀ t ∈ triangleRegion v, periodDistance true t o < r}
  let F := {q ∈ orientedReferenceFaces φ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
  let Fa := {q ∈ orientedReferenceFaces ψa.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
  let F' := {q ∈ orientedReferenceFaces ψ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
  obtain ⟨heF, A, hA, hA', hFA, hAi, hAi', hcoverA, hcoverA'⟩ :=
    interfaceContactPatch_exists_of_common_ball φ hφ ψa hψa o r ht₀ ht₀'
      (fun q h => hcommon q (by linarith))
  change F = Fa at heF
  have hφF : F ⊆ orientedReferenceFaces φ.1 := fun _ h => h.1
  have hψF : F ⊆ orientedReferenceFaces ψa.1 := hFA.trans hA'
  obtain ⟨L, B, hω, hbox, hD⟩ := interfaceWindowBox_exists_of_planar_ball φ hφ o r hr
  let ch := interfaceWindowBoxChart n a b c hc hc1 ha hb L B ω hω0 hω hn
  let cha := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L B ω hω0 hω hn'
  let L' := fun j => L j - J
  let B' := fun j => B j - J
  have hω' : ∀ j, B' j - L' j ≤ ω := by
    intro j
    dsimp only [B', L']
    linarith [hω j]
  let ch' := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L' B' ω hω0 hω' hn'
  have hsheet : (ch'.translate d).W = cha.W := by
    have hl : (fun j => L' j + J) = L := by funext j; simp [L']
    have hu : (fun j => B' j + J) = B := by funext j; simp [B']
    have h := interfaceWindowBoxChart_translate_sheet hc hc1 ha' hb' L' B' ω J hω0 hω'
      (fun j => by simpa [L', B'] using hω j) hn'
    simpa only [hl, hu] using h
  let Wa := interfacePerturbedWindowFaces ψa T'
  have hWa : Wa = W'.map (interfaceDiagonalFaceEquiv n' a' b' J).toEmbedding :=
    interfacePerturbedWindowFaces_diagonalTranslate ψ J T'
  have hW : (W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F :=
    interfaceWindowFaces_eq_planar_image φ hφ o r ht₀
  have hWaF : (Wa : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F :=
    (interfaceWindowFaces_eq_planar_image ψa hψa o r ht₀').trans
      (congrArg (Set.image (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b'))) heF.symm)
  have hFball (q : OrientedReferenceFace) (hq : q ∈ F) :
      periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r :=
    (hq.2 _ (by simp [SosLocalPlanarHistory.faceTile, projectedPlaquetteTriangles]) _
      (triangleCenter_mem_region _)).le
  have htri (v : HexVertex) (hv : v ∈ projectedFootprintTriangleSupport F) :
      periodDistance true (triangleCenter v) o ≤ (D : ℝ) + 8 := by
    obtain ⟨q, hq, he⟩ := hv
    have hvm : v ∈ projectedPlaquetteTriangles q.1 := by simpa [projectedPlaquetteTriangles] using he
    exact ((hq.2 v hvm _ (triangleCenter_mem_region v)).le.trans hrD)
  have hD₁ (x : Cube) (hx : x ∈ ch.W) : (hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hD x hx
  obtain ⟨e, he, hw⟩ := interfaceWindowWeightedPatternCopyEquiv_of_ball U β hβU hn₃ M
    c hc hc1 ha hb o r hr L B ω hω0 hω hn D (hsmallFor hnD).1 ht₀ (hsmallFor hnD).2
    hD hbox A hA hFA hAi hcoverA
  let A' := sosMixedTranslateOrientedFace J ⁻¹' A
  have hFAeq : sosMixedTranslateOrientedFace J '' F' = F :=
    (interfacePlanarWindowFaces_diagonalTranslate ψ J Z).symm.trans heF.symm
  have hAAeq : sosMixedTranslateOrientedFace J '' A' = A :=
    Set.image_preimage_eq _ (sosMixedTranslateOrientedFaceEquiv J).surjective
  have ref (q : OrientedReferenceFace) :
      sosMixedTranslateOrientedFace J q ∈ orientedReferenceFaces ψa.1 ↔
        q ∈ orientedReferenceFaces ψ.1 := by
    change _ ∈ orientedReferenceFaces (sosMixedLiftTranslateConfiguration J ψ.1) ↔ _
    rw [← sosMixedLiftTranslate_orientedReferenceFaces]
    exact (sosMixedTranslateOrientedFaceEquiv J).injective.mem_set_image
  have hAphys : A' ⊆ orientedReferenceFaces ψ.1 := fun q hq => (ref q).mp (hA' hq)
  have hFimage (q : OrientedReferenceFace) (hq : q ∈ F') : sosMixedTranslateOrientedFace J q ∈ F := by
    rw [← hFAeq]
    exact Set.mem_image_of_mem _ hq
  have hFA' : F' ⊆ A' := fun q hq => hFA (hFimage q hq)
  have hAiPhys : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) A' := by
    intro x hx y hy he
    apply (sosMixedTranslateOrientedFaceEquiv J).injective
    apply hAi' hx hy
    rw [← interfaceDiagonalFaceEquiv_quotient, ← interfaceDiagonalFaceEquiv_quotient, he]
  have hcoverPhys (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces ψ.1)
      (hm : (↑(projectedPlaquetteTriangles q.1) ∩ Z).Nonempty) : q ∈ A' := by
    apply hcoverA' _ ((ref q).mpr hq)
    change (↑(projectedPlaquetteTriangles (interfaceTranslateBond d q.1)) ∩ Z).Nonempty
    rw [projectedPlaquetteTriangles_diagonalTranslate]
    exact hm
  have hbox' (q : OrientedReferenceFace) (hq : q ∈ F') :
      q.1.1 ∈ planarHistory_cubeBox L' B' := by
    have h := hbox _ (hFimage q hq)
    change q.1.1 + d ∈ planarHistory_cubeBox L B at h
    have h' := (interfaceCubeBox_mem_diagonalTranslate L' B' J q.1.1).mp
      (by simpa [L', B'] using h)
    exact h'
  have hD' (x : Cube) (hx : x ∈ ch'.W) : hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) ≤ D := by
    have hxc : x + d ∈ cha.W := hsheet ▸ (ch'.mem_translate_sheet_iff d x).mpr hx
    have hxa : x + d ∈ ch.W := hxc
    have he : diagProj (x + d) = diagProj x := by
      rw [interfaceCarrier_diagProj_add]
      have hz : diagProj d = (0, 0) := sosMixedLiftTranslation_diagProj J
      rw [hz]
      change diagProj x + (0 : HexCoord) = diagProj x
      exact add_zero (diagProj x)
    rw [← he]
    exact hD _ hxa
  obtain ⟨e', he', hw'⟩ := interfaceWindowWeightedPatternCopyEquiv_of_ball U β hβU hn₃' M'
    c hc hc1 ha' hb' o r hr L' B' ω hω0 hω' hn' D (hsmallFor hnD').1 ht₀' (hsmallFor hnD').2
    hD' hbox' A' hAphys hFA' hAiPhys hcoverPhys
  let Ea := interfaceWitnessEnlargementAtReference (φ := ψa) (hφ := hψa) U β
  let Pφ := planarHistory_reference φ hφ
  let Pψ := planarHistory_reference ψ hψ
  let Pψa := planarHistory_reference ψa hψa
  let s₀ := interfacePlanarSwap_equiv Pφ Pψa F hφF hψF
  obtain ⟨t, htval⟩ := interfacePlanarPatternHistory_diagonalTranslateEquiv ψ hψ J F' F hFAeq
  let rφ (H : InterfaceFinitePlanarHistory Pφ) := H ∈ InterfacePlanarWindowClass ch E W
  let rψ (H : InterfaceFinitePlanarHistory Pψ) := H ∈ InterfacePlanarWindowClass ch' E' W'
  let ra (H : InterfaceFinitePlanarHistory Pψa) := H ∈ InterfacePlanarWindowClass cha Ea Wa
  have hretSwap (H : InterfacePlanarPatternHistory Pφ F) : rφ H.1 ↔ ra (s₀ H).1 :=
    hswap β hβ₁ φ hφ ψa hψa c hc hc1 ha hb ha' hb' L B ω hω0 hω hn hn'
      o r (D : ℝ) hr hR hnD hnD' ht ht' hs hs' hD₁ F hφF hψF hbox hFball htri
      (fun q hq h => (hcommon q h).mp hq) (fun q hq h => (hcommon q h).mpr hq)
      W Wa hW hWaF H.1 H.2.1 H.2.2
  let href : planarHistory_referenceShift (-d) Pψ = Pψa :=
    planarHistory_reference_diagonal_translate ψ hψ J
  have shiftRetained (H : InterfacePlanarPatternHistory Pψ F') : ra (t H).1 ↔ rψ H.1 := by
    have hclass := interfacePlanarWindowClass_eq_of_sheet_eq (ch'.translate d) cha hsheet Ea Wa
    change (t H).1 ∈ InterfacePlanarWindowClass cha Ea Wa ↔ _
    rw [← hclass, htval H, hWa]
    by_cases hH : H.1.ConfinedTo ch'.W
    · exact interfacePlanarWindowClass_diagonalTranslate_of_confined U β J ch' W' H.1 hH
    · have hnH : ¬ ((href ▸ H.1.shift (-d) : InterfaceFinitePlanarHistory Pψa)).ConfinedTo
          (ch'.translate d).W := by
        intro h
        exact hH ((InterfaceFinitePlanarHistory.confinedTo_translate_iff ch' H.1 d).mp
          ((reanchored_cast_confined href _ _).mp h))
      exact iff_of_false (fun h => hnH h.1) (fun h => hH h.1)
  let kp := fun y => U.projectedCarrier none y ⊆ Z ∧ InterfacePlanarContactRetained U A F y
  let kp' := fun y => U.projectedCarrier none y ⊆ Z ∧ InterfacePlanarContactRetained U A' F' y
  have hshiftWeight (G : InterfacePlanarPatternHistory Pψ F') :
      interfacePerturbedPlanarHistoryWeight U β kp (t G).1 =
        interfacePerturbedPlanarHistoryWeight U β kp' G.1 := by
    have hwshift := interfacePerturbedPlanarHistoryWeight_diagonal_shift U β G.1 J Z A' F'
    rw [hAAeq, hFAeq] at hwshift
    rw [htval G]
    exact (reanchored_cast_weight U β kp href (G.1.shift (-d))).trans hwshift
  have hswapWeight (H : InterfacePlanarPatternHistory Pφ F) :
      interfacePerturbedPlanarHistoryWeight U β kp (s₀ H).1 =
        interfacePerturbedPlanarHistoryWeight U β kp H.1 :=
    interfacePlanarSwap_weight_eq_of_carrier_triangles U β kp φ hφ ψa hψa F hφF hψF H Z
      (fun q hq hZ => (hcommon q (by
        have h := (hZ _ (triangleCenter_mem_region _)).le
        linarith)).mp hq) (fun _ h => h.1)
  have hf := hfinite β hβ₃ hn₃ M keep T
  have hf' := hfinite β hβ₃ hn₃' M' keep' T'
  refine ⟨L, B, L', B', hω0, hω, hω', hf, hf', hW, ?_, ?_, ?_, ?_⟩
  · exact interfaceWindowFaces_eq_planar_image ψ hψ o r ht₀'
  · intro f hfW
    obtain ⟨v, hv, hvf⟩ := (show f ∈ quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F by rw [← hW]; exact hfW)
    exact ⟨v, hv.1, hbox v hv, hvf⟩
  · intro f hfW
    have hW' : (W' : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F' :=
      interfaceWindowFaces_eq_planar_image ψ hψ o r ht₀'
    obtain ⟨v, hv, hvf⟩ := (show f ∈ quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F' by rw [← hW']; exact hfW)
    exact ⟨v, hv.1, hbox' v hv, hvf⟩
  · change (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃ M.1 M.2 keep E W vis hf).map
        (interfaceChartObservationRelative origin ∘ interfaceChartObservationCode ch) =
      (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃' M'.1 M'.2 keep' E' W' vis' hf').map
        (interfaceChartObservationRelative (origin - sosMixedLiftTranslation J) ∘ interfaceChartObservationCode ch')

    unfold interfacePerturbedRestrictedKernelOfFiniteSum
    rw [PMF.map_comp, PMF.map_comp]
    refine reanchored_patternLaw s₀ t rφ rψ ra hretSwap shiftRetained e e' _ _
      (interfacePerturbedPlanarHistoryWeight U β kp) (interfacePerturbedPlanarHistoryWeight U β kp')
      (interfacePerturbedPlanarHistoryWeight U β kp) hw hw' hswapWeight hshiftWeight _ _ ?_
      (interfacePerturbedWindowWeight_normalizer_ne_zero U β hn₃ M.1 M.2 keep E W)
      (interfacePerturbedWindowWeight_normalizer_ne_zero U β hn₃' M'.1 M'.2 keep' E' W')
      (ne_top_of_le_ne_top hf (interfacePerturbedWindowWeight_sum_le U β hn₃ M.1 M.2 keep E W))
      (ne_top_of_le_ne_top hf' (interfacePerturbedWindowWeight_sum_le U β hn₃' M'.1 M'.2 keep' E' W'))
    intro X X' hval
    let H := (e X).1
    let G := (e' X').1.1
    let Ha := (s₀ H).1
    have hGa : (href ▸ G.shift (-d) : InterfaceFinitePlanarHistory Pψa) = Ha :=
      (htval (e' X').1).symm.trans hval
    obtain ⟨hH, hX⟩ := he X
    obtain ⟨hG, hX'⟩ := he' X'
    obtain ⟨hHa, Y, hY⟩ := (hretSwap H).mp (e X).2
    have hshifted := reanchored_observation_code U β ψ hψ J origin ch' cha hsheet
      W' Wa G Ha hG hHa hGa X' Y hX' hY (A₀.image (quotientHex (diagonalLattice n' a' b')))
    have hsame := hobs β hβ₂ φ hφ ψa hψa c hc hc1 ha hb ha' hb' L B ω hω0 hω hn hn'
      o r (D : ℝ) hr hR hnD ht ht' hs hs' hD₁ F hφF hψF hbox hFball htri
      (fun q hq h => (hcommon q h).mp hq) W Wa hW hWaF H.1 H.2.1 H.2.2
      hH hHa X Y hX hY (A₀ : Set HexVertex) _ _
      Finset.coe_image Finset.coe_image (fun v hv => by linarith [hA₀ v hv])
    exact hshifted.symm.trans (congrArg (interfaceChartObservationRelative origin) hsame.symm)

private theorem reanchored_atomSwap_of_translated_group
    {n a b n' a' b' : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (J : ℤ) (ch : InterfaceHistoryChart n a b) (cha : InterfaceHistoryChart n' a' b')
    (F : Set OrientedReferenceFace) (hF : F ⊆ orientedReferenceFaces (sosMixedLiftTranslateReference J ψ).1)
    (o : DiagonalPoint) (r : ℝ)
    (g : Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ)))
    (g' : Finset (Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ)))
    (ga : Finset (Finset (@InterfaceProposedGroupHistory n' a' b'
      (sosMixedLiftTranslateReference J ψ) (sosMixedLiftTranslate_monotone J ψ hψ))))
    (hga : ga = g'.image (Finset.image (fun z => z.diagonalTranslate J)))
    (f : ↥(g.biUnion id) ≃ ↥(ga.biUnion id))
    (hf : ∀ z, Nonempty (InterfaceAtomChartSwap ch cha F hF o r z.1 (f z).1)) :
    ∃ f' : ↥(g.biUnion id) ≃ ↥(g'.biUnion id), ∀ z,
      Nonempty (InterfaceAtomChartSwap ch cha F hF o r z.1 ((f' z).1.diagonalTranslate J)) := by
  let move := fun z : @InterfaceProposedGroupHistory n' a' b' ψ hψ => z.diagonalTranslate J
  have hAtoms : ga.biUnion id = (g'.biUnion id).image move := by
    rw [hga, Finset.image_biUnion, Finset.biUnion_image]
    rfl
  let lift : ↥(g'.biUnion id) → ↥(ga.biUnion id) :=
    fun z => ⟨move z.1, hAtoms.symm ▸ Finset.mem_image_of_mem _ z.2⟩
  have hlift : Function.Bijective lift := by
    constructor
    · intro x y h
      exact Subtype.ext (InterfaceProposedGroupHistory.diagonalTranslate_injective J
        (congrArg Subtype.val h))
    · intro x
      have hx : x.1 ∈ (g'.biUnion id).image move := hAtoms ▸ x.2
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
      exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  let e := Equiv.ofBijective lift hlift
  refine ⟨f.trans e.symm, fun z => ?_⟩
  have he : ((f.trans e.symm) z).1.diagonalTranslate J = (f z).1 :=
    congrArg Subtype.val (e.apply_symm_apply (f z))
  rw [he]
  exact hf z

private theorem reanchored_sheet_center_bound (o : DiagonalPoint) (D : ℝ) (u : Cube)
    (hu : (hexL1 (diagProj u) (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤ D) :
    periodDistance true (triangleCenter (blackVertex (diagProj u))) o ≤ D + 8 := by
  have hx : |(triangleCenter (blackVertex (diagProj u))).1 - o.1| ≤
      |((diagProj u).1 : ℝ) - ⌊o.1⌋| + 2 := by
    simp only [triangleCenter, blackVertex, latticePoint, Prod.fst_add, ite_true]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le o.1, Int.lt_floor_add_one o.1,
      le_abs_self (((diagProj u).1 : ℝ) - ⌊o.1⌋), neg_abs_le (((diagProj u).1 : ℝ) - ⌊o.1⌋)]
  have hy : |(triangleCenter (blackVertex (diagProj u))).2 - o.2| ≤
      |((diagProj u).2 : ℝ) - ⌊o.2⌋| + 2 := by
    simp only [triangleCenter, blackVertex, latticePoint, Prod.snd_add, ite_true]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le o.2, Int.lt_floor_add_one o.2,
      le_abs_self (((diagProj u).2 : ℝ) - ⌊o.2⌋), neg_abs_le (((diagProj u).2 : ℝ) - ⌊o.2⌋)]
  have h := (periodDistance_comparison true (triangleCenter (blackVertex (diagProj u))) o).2
  change periodDistance true (triangleCenter (blackVertex (diagProj u))) o ≤
    |(triangleCenter (blackVertex (diagProj u))).1 - o.1| +
    |(triangleCenter (blackVertex (diagProj u))).2 - o.2| at h
  unfold hexL1 at hu
  push_cast at hu
  linarith

/-- A matching of supported group lists with enlargement lifts into the
reference sheet on which the two volumes are aligned. -/
def InterfaceReanchoredGroupLifts
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {ψ : PeriodicTorusSurface n' a' b'}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (E : Finset (@InterfaceProposedGroupHistory n a b φ hφ) → Finset (InterfaceFaceOf n a b))
    (E' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ) → Finset (InterfaceFaceOf n' a' b'))
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (J : ℤ) (origin : Cube) (o : DiagonalPoint) (r ρ : ℝ)
    (p : PMF (Finset (Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ)))))
    (p' : PMF (Finset (Finset (Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))))) : Prop :=
  ∀ G ∈ p.support, ∃ G' ∈ p'.support,
    ∃ (P : Set OrientedReferenceFace) (K : ↥G ≃ ↥G'),
      P ⊆ orientedReferenceFaces φ.1 ∧
      P ⊆ orientedReferenceFaces (sosMixedLiftTranslateReference J ψ).1 ∧
      (∀ v ∈ projectedFootprintTriangleSupport P, periodDistance true (triangleCenter v) o ≤ ρ) ∧
      ∀ g : ↥G,
        interfaceChartObservationRelative origin (interfaceChartObservationCode ch {g.1}) =
          interfaceChartObservationRelative (origin - sosMixedLiftTranslation J)
            (interfaceChartObservationCode ch' {(K g).1}) ∧
        (∃ (F : Set OrientedReferenceFace)
            (hF : F ⊆ orientedReferenceFaces (sosMixedLiftTranslateReference J ψ).1)
            (f : ↥(g.1.biUnion id) ≃ ↥((K g).1.biUnion id))
            (cha : InterfaceHistoryChart n' a' b') (R : ℝ),
          (ch'.translate (sosMixedLiftTranslation J)).W = cha.W ∧ ch.W = cha.W ∧
          (∀ v ∈ projectedFootprintTriangleSupport F, periodDistance true (triangleCenter v) o ≤ r) ∧
          (ρ ≤ R ∧ 6 * R < (n : ℝ) ∧ 6 * R < (n' : ℝ) ∧
            ∀ u ∈ ch.W, periodDistance true (triangleCenter (blackVertex (diagProj u))) o ≤ R) ∧
          ∀ z, Nonempty (InterfaceAtomChartSwap ch cha F hF o r z.1
            ((f z).1.diagonalTranslate J))) ∧
        ∃ Q ⊆ P,
          (EnlargedGas.mixedFamilyPattern E g.1 : Set (InterfaceFaceOf n a b)) =
            quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' Q ∧
          (EnlargedGas.mixedFamilyPattern E' (K g).1 : Set (InterfaceFaceOf n' a' b')) =
            quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') ''
              (sosMixedTranslateOrientedFace J ⁻¹' Q)

/-- Match each group list in the physical restricted-law support with a group list
in the other support. Corresponding groups have equal relative chart codes and
a common planar enlargement after aligning the second reference by `J`
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceRestrictedBallKernel_supported_groups_common_faces_of_reanchored_common_ball
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ {n a b n' a' b' : ℕ+}
      (hn₃ : 3 ≤ (n : ℕ)) (hn₃' : 3 ≤ (n' : ℕ))
      (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
      (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
      (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
      (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b')
      (o : DiagonalPoint) (r : ℝ), 0 ≤ r →
    let K : ℤ := ⌈3 * r⌉ + 6
    let ω : ℤ := 8 * K
    let D : ℤ := 49 * K + 8
    ∀ (_hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
      (_hn' : 4 * (ω : ℝ) + 16 < c * (n' : ℝ)),
      6 * ((D : ℝ) + 8) < (n : ℝ) → 6 * ((D : ℝ) + 8) < (n' : ℝ) →
      6 * (r + historyRadius β + 10) < (n : ℝ) →
      6 * (r + historyRadius β + 10) < (n' : ℝ) →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    let φ := interfaceReferenceSurface M
    let ψ := interfaceReferenceSurface M'
    ∀ (J : ℤ) (origin : Cube),
    (∀ q, periodDistance true (triangleCenter (plaquetteEdge q.1.1 q.1.2).1) o ≤
        r + historyRadius β + 9 →
      (q ∈ orientedReferenceFaces φ.1 ↔ q ∈ orientedReferenceFaces (sosMixedLiftTranslateReference J ψ).1)) →
    ∀ A₀ : Finset HexVertex,
      (∀ v ∈ A₀, periodDistance true (triangleCenter v) o ≤ r / 2) →
    let T := sosTriangleBall n a b (flatTorusProjection n a b o) r
    let T' := sosTriangleBall n' a' b' (flatTorusProjection n' a' b' o) r
    let W := interfacePerturbedWindowFaces φ T
    let W' := interfacePerturbedWindowFaces ψ T'
    let keep := interfacePerturbedRetainClosedContactInWindow U hn₃ M.1 M.2 φ T
    let keep' := interfacePerturbedRetainClosedContactInWindow U hn₃' M'.1 M'.2 ψ T'
    let E := interfaceWitnessEnlargement U β M
    let E' := interfaceWitnessEnlargement U β M'
    let vis := interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b)
      (A₀.image (quotientHex (diagonalLattice n a b)))
    let vis' := interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b')
      (A₀.image (quotientHex (diagonalLattice n' a' b')))
    ∃ (L B L' B' : Fin 3 → ℤ) (hω0 : 0 ≤ ω)
      (hω : ∀ j, B j - L j ≤ ω) (hω' : ∀ j, B' j - L' j ≤ ω)
      (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
        U β hn₃ M.1 M.2 keep W ≠ ⊤)
      (hf' : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M')
        U β hn₃' M'.1 M'.2 keep' W' ≠ ⊤),
      let ch := interfaceWindowBoxChart n a b c hc hc1 ha hb L B ω hω0 hω _hn
      let ch' := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L' B' ω hω0 hω' _hn'
      (∀ f ∈ W, ∃ q : OrientedReferenceFace, q ∈ orientedReferenceFaces φ.1 ∧
        q.1.1 ∈ planarHistory_cubeBox L B ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q = f) ∧
      (∀ f ∈ W', ∃ q : OrientedReferenceFace, q ∈ orientedReferenceFaces ψ.1 ∧
        q.1.1 ∈ planarHistory_cubeBox L' B' ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') q = f) ∧
      ((interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃ M.1 M.2 keep E W vis hf).map
        (interfaceChartObservationRelative origin ∘ interfaceChartObservationCode ch) =
       (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃' M'.1 M'.2 keep' E' W' vis' hf').map
        (interfaceChartObservationRelative (origin - sosMixedLiftTranslation J) ∘ interfaceChartObservationCode ch')) ∧
      InterfaceReanchoredGroupLifts E E' ch ch' J origin o r (r + historyRadius β + 10)
        (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃ M.1 M.2 keep E W vis hf)
        (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃' M'.1 M'.2 keep' E' W' vis' hf') := by
  obtain ⟨β₁, hswap⟩ := interfacePlanarWindowClass_swap_iff_of_reference_window_chart U U
  obtain ⟨β₂, hobs⟩ := interfaceKernelLaw_retained_groups_common_faces_atReference_of_reference_swap U U
  obtain ⟨β₃, hfinite⟩ := interfacePlanarPhysicalSwap_finite_window U
  obtain ⟨β₄, hobsCode⟩ := interfaceChartWindowObservationCode_eq_of_reference_swap U U
  refine ⟨max (max (max β₁ β₂) (max β₃ U.threshold)) β₄, ?_⟩
  intro β hβall n a b n' a' b' hn₃ hn₃' M M' c hc hc1 ha hb ha' hb' o r hr K ω D
    hn hn' hnD hnD' ht ht' hs hs' φ ψ J origin hcommon A₀ hA₀ T T' W W' keep keep' E E' vis vis'
  have hβ := (le_max_left _ _).trans hβall
  have hβ₄ := (le_max_right _ _).trans hβall
  have hβ₁ : β₁ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ)
  have hβ₂ : β₂ ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ)
  have hβ₃ : β₃ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ)
  have hβU : U.threshold ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
  let hφ := sosPhysicalImageReference_monotone M
  let hψ := sosPhysicalImageReference_monotone M'
  let d := sosMixedLiftTranslation J
  let ψa := sosMixedLiftTranslateReference J ψ
  let hψa := sosMixedLiftTranslate_monotone J ψ hψ
  have hR : 0 ≤ historyRadius β := by unfold historyRadius; positivity
  have ht₀ : 6 * (r + 4) < (n : ℝ) := by linarith
  have ht₀' : 6 * (r + 4) < (n' : ℝ) := by linarith
  have hK0 : 0 ≤ ⌈3 * r⌉ := Int.ceil_nonneg (by positivity)
  have hω0 : 0 ≤ ω := by dsimp [ω, K]; omega
  let R : ℤ := ⌈3 * r⌉ + 4
  have hRD : R ≤ D := by dsimp [R, D, K]; omega
  have hD0 : 0 ≤ D := by dsimp [D, K]; omega
  have hrD : r ≤ (D : ℝ) + 8 := by
    dsimp [D, K]
    push_cast
    linarith [Int.le_ceil (3 * r)]
  have hsmallFor {m : ℕ+} (hm : 6 * ((D : ℝ) + 8) < (m : ℝ)) :
      2 * (D + R + 3) < ((m : ℕ) : ℤ) ∧ 2 * R + 4 ≤ ((m : ℕ) : ℤ) := by
    have hRD' : (R : ℝ) ≤ (D : ℝ) := by exact_mod_cast hRD
    have hD0' : (0 : ℝ) ≤ D := by exact_mod_cast hD0
    have h₁ : ((2 * (D + R + 3) : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    have h₂ : ((2 * R + 4 : ℤ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  let Z := {v | ∀ t ∈ triangleRegion v, periodDistance true t o < r}
  let F := {q ∈ orientedReferenceFaces φ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
  let Fa := {q ∈ orientedReferenceFaces ψa.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
  let F' := {q ∈ orientedReferenceFaces ψ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
  obtain ⟨heF, A, hA, hA', hFA, hAi, hAi', hcoverA, hcoverA'⟩ :=
    interfaceContactPatch_exists_of_common_ball φ hφ ψa hψa o r ht₀ ht₀'
      (fun q h => hcommon q (by linarith))
  change F = Fa at heF
  have hφF : F ⊆ orientedReferenceFaces φ.1 := fun _ h => h.1
  have hψF : F ⊆ orientedReferenceFaces ψa.1 := hFA.trans hA'
  obtain ⟨L, B, hω, hbox, hD⟩ := interfaceWindowBox_exists_of_planar_ball φ hφ o r hr
  let ch := interfaceWindowBoxChart n a b c hc hc1 ha hb L B ω hω0 hω hn
  let cha := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L B ω hω0 hω hn'
  let L' := fun j => L j - J
  let B' := fun j => B j - J
  have hω' : ∀ j, B' j - L' j ≤ ω := by
    intro j
    dsimp only [B', L']
    linarith [hω j]
  let ch' := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L' B' ω hω0 hω' hn'
  have hsheet : (ch'.translate d).W = cha.W := by
    have hl : (fun j => L' j + J) = L := by funext j; simp [L']
    have hu : (fun j => B' j + J) = B := by funext j; simp [B']
    have h := interfaceWindowBoxChart_translate_sheet hc hc1 ha' hb' L' B' ω J hω0 hω'
      (fun j => by simpa [L', B'] using hω j) hn'
    simpa only [hl, hu] using h
  let Wa := interfacePerturbedWindowFaces ψa T'
  have hWa : Wa = W'.map (interfaceDiagonalFaceEquiv n' a' b' J).toEmbedding :=
    interfacePerturbedWindowFaces_diagonalTranslate ψ J T'
  have hW : (W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F :=
    interfaceWindowFaces_eq_planar_image φ hφ o r ht₀
  have hWaF : (Wa : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F :=
    (interfaceWindowFaces_eq_planar_image ψa hψa o r ht₀').trans
      (congrArg (Set.image (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b'))) heF.symm)
  have hFball (q : OrientedReferenceFace) (hq : q ∈ F) :
      periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r :=
    (hq.2 _ (by simp [SosLocalPlanarHistory.faceTile, projectedPlaquetteTriangles]) _
      (triangleCenter_mem_region _)).le
  have htri (v : HexVertex) (hv : v ∈ projectedFootprintTriangleSupport F) :
      periodDistance true (triangleCenter v) o ≤ (D : ℝ) + 8 := by
    obtain ⟨q, hq, he⟩ := hv
    have hvm : v ∈ projectedPlaquetteTriangles q.1 := by simpa [projectedPlaquetteTriangles] using he
    exact ((hq.2 v hvm _ (triangleCenter_mem_region v)).le.trans hrD)
  have hD₁ (x : Cube) (hx : x ∈ ch.W) : (hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hD x hx
  obtain ⟨e, he, hw⟩ := interfaceWindowWeightedPatternCopyEquiv_of_ball U β hβU hn₃ M
    c hc hc1 ha hb o r hr L B ω hω0 hω hn D (hsmallFor hnD).1 ht₀ (hsmallFor hnD).2
    hD hbox A hA hFA hAi hcoverA
  let A' := sosMixedTranslateOrientedFace J ⁻¹' A
  have hFAeq : sosMixedTranslateOrientedFace J '' F' = F :=
    (interfacePlanarWindowFaces_diagonalTranslate ψ J Z).symm.trans heF.symm
  have hAAeq : sosMixedTranslateOrientedFace J '' A' = A :=
    Set.image_preimage_eq _ (sosMixedTranslateOrientedFaceEquiv J).surjective
  have ref (q : OrientedReferenceFace) :
      sosMixedTranslateOrientedFace J q ∈ orientedReferenceFaces ψa.1 ↔
        q ∈ orientedReferenceFaces ψ.1 := by
    change _ ∈ orientedReferenceFaces (sosMixedLiftTranslateConfiguration J ψ.1) ↔ _
    rw [← sosMixedLiftTranslate_orientedReferenceFaces]
    exact (sosMixedTranslateOrientedFaceEquiv J).injective.mem_set_image
  have hAphys : A' ⊆ orientedReferenceFaces ψ.1 := fun q hq => (ref q).mp (hA' hq)
  have hFimage (q : OrientedReferenceFace) (hq : q ∈ F') : sosMixedTranslateOrientedFace J q ∈ F := by
    rw [← hFAeq]
    exact Set.mem_image_of_mem _ hq
  have hFA' : F' ⊆ A' := fun q hq => hFA (hFimage q hq)
  have hAiPhys : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) A' := by
    intro x hx y hy he
    apply (sosMixedTranslateOrientedFaceEquiv J).injective
    apply hAi' hx hy
    rw [← interfaceDiagonalFaceEquiv_quotient, ← interfaceDiagonalFaceEquiv_quotient, he]
  have hcoverPhys (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces ψ.1)
      (hm : (↑(projectedPlaquetteTriangles q.1) ∩ Z).Nonempty) : q ∈ A' := by
    apply hcoverA' _ ((ref q).mpr hq)
    change (↑(projectedPlaquetteTriangles (interfaceTranslateBond d q.1)) ∩ Z).Nonempty
    rw [projectedPlaquetteTriangles_diagonalTranslate]
    exact hm
  have hbox' (q : OrientedReferenceFace) (hq : q ∈ F') :
      q.1.1 ∈ planarHistory_cubeBox L' B' := by
    have h := hbox _ (hFimage q hq)
    change q.1.1 + d ∈ planarHistory_cubeBox L B at h
    have h' := (interfaceCubeBox_mem_diagonalTranslate L' B' J q.1.1).mp
      (by simpa [L', B'] using h)
    exact h'
  have hD' (x : Cube) (hx : x ∈ ch'.W) : hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) ≤ D := by
    have hxc : x + d ∈ cha.W := hsheet ▸ (ch'.mem_translate_sheet_iff d x).mpr hx
    have hxa : x + d ∈ ch.W := hxc
    have he : diagProj (x + d) = diagProj x := by
      rw [interfaceCarrier_diagProj_add]
      have hz : diagProj d = (0, 0) := sosMixedLiftTranslation_diagProj J
      rw [hz]
      change diagProj x + (0 : HexCoord) = diagProj x
      exact add_zero (diagProj x)
    rw [← he]
    exact hD _ hxa
  obtain ⟨e', he', hw'⟩ := interfaceWindowWeightedPatternCopyEquiv_of_ball U β hβU hn₃' M'
    c hc hc1 ha' hb' o r hr L' B' ω hω0 hω' hn' D (hsmallFor hnD').1 ht₀' (hsmallFor hnD').2
    hD' hbox' A' hAphys hFA' hAiPhys hcoverPhys
  let Ea := interfaceWitnessEnlargementAtReference (φ := ψa) (hφ := hψa) U β
  let Pφ := planarHistory_reference φ hφ
  let Pψ := planarHistory_reference ψ hψ
  let Pψa := planarHistory_reference ψa hψa
  let s₀ := interfacePlanarSwap_equiv Pφ Pψa F hφF hψF
  obtain ⟨t, htval⟩ := interfacePlanarPatternHistory_diagonalTranslateEquiv ψ hψ J F' F hFAeq
  let rφ (H : InterfaceFinitePlanarHistory Pφ) := H ∈ InterfacePlanarWindowClass ch E W
  let rψ (H : InterfaceFinitePlanarHistory Pψ) := H ∈ InterfacePlanarWindowClass ch' E' W'
  let ra (H : InterfaceFinitePlanarHistory Pψa) := H ∈ InterfacePlanarWindowClass cha Ea Wa
  have hretSwap (H : InterfacePlanarPatternHistory Pφ F) : rφ H.1 ↔ ra (s₀ H).1 :=
    hswap β hβ₁ φ hφ ψa hψa c hc hc1 ha hb ha' hb' L B ω hω0 hω hn hn'
      o r (D : ℝ) hr hR hnD hnD' ht ht' hs hs' hD₁ F hφF hψF hbox hFball htri
      (fun q hq h => (hcommon q h).mp hq) (fun q hq h => (hcommon q h).mpr hq)
      W Wa hW hWaF H.1 H.2.1 H.2.2
  let href : planarHistory_referenceShift (-d) Pψ = Pψa :=
    planarHistory_reference_diagonal_translate ψ hψ J
  have shiftRetained (H : InterfacePlanarPatternHistory Pψ F') : ra (t H).1 ↔ rψ H.1 := by
    have hclass := interfacePlanarWindowClass_eq_of_sheet_eq (ch'.translate d) cha hsheet Ea Wa
    change (t H).1 ∈ InterfacePlanarWindowClass cha Ea Wa ↔ _
    rw [← hclass, htval H, hWa]
    by_cases hH : H.1.ConfinedTo ch'.W
    · exact interfacePlanarWindowClass_diagonalTranslate_of_confined U β J ch' W' H.1 hH
    · have hnH : ¬ ((href ▸ H.1.shift (-d) : InterfaceFinitePlanarHistory Pψa)).ConfinedTo
          (ch'.translate d).W := by
        intro h
        exact hH ((InterfaceFinitePlanarHistory.confinedTo_translate_iff ch' H.1 d).mp
          ((reanchored_cast_confined href _ _).mp h))
      exact iff_of_false (fun h => hnH h.1) (fun h => hH h.1)
  let kp := fun y => U.projectedCarrier none y ⊆ Z ∧ InterfacePlanarContactRetained U A F y
  let kp' := fun y => U.projectedCarrier none y ⊆ Z ∧ InterfacePlanarContactRetained U A' F' y
  have hshiftWeight (G : InterfacePlanarPatternHistory Pψ F') :
      interfacePerturbedPlanarHistoryWeight U β kp (t G).1 =
        interfacePerturbedPlanarHistoryWeight U β kp' G.1 := by
    have hwshift := interfacePerturbedPlanarHistoryWeight_diagonal_shift U β G.1 J Z A' F'
    rw [hAAeq, hFAeq] at hwshift
    rw [htval G]
    exact (reanchored_cast_weight U β kp href (G.1.shift (-d))).trans hwshift
  have hswapWeight (H : InterfacePlanarPatternHistory Pφ F) :
      interfacePerturbedPlanarHistoryWeight U β kp (s₀ H).1 =
        interfacePerturbedPlanarHistoryWeight U β kp H.1 :=
    interfacePlanarSwap_weight_eq_of_carrier_triangles U β kp φ hφ ψa hψa F hφF hψF H Z
      (fun q hq hZ => (hcommon q (by
        have h := (hZ _ (triangleCenter_mem_region _)).le
        linarith)).mp hq) (fun _ h => h.1)
  have hf := hfinite β hβ₃ hn₃ M keep T
  have hf' := hfinite β hβ₃ hn₃' M' keep' T'
  have hcodeLaw : (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃ M.1 M.2 keep E W vis hf).map
      (interfaceChartObservationRelative origin ∘ interfaceChartObservationCode ch) =
    (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃' M'.1 M'.2 keep' E' W' vis' hf').map
      (interfaceChartObservationRelative (origin - sosMixedLiftTranslation J) ∘ interfaceChartObservationCode ch') := by
    unfold interfacePerturbedRestrictedKernelOfFiniteSum
    rw [PMF.map_comp, PMF.map_comp]
    refine reanchored_patternLaw s₀ t rφ rψ ra hretSwap shiftRetained e e' _ _
      (interfacePerturbedPlanarHistoryWeight U β kp) (interfacePerturbedPlanarHistoryWeight U β kp')
      (interfacePerturbedPlanarHistoryWeight U β kp) hw hw' hswapWeight hshiftWeight _ _ ?_
      (interfacePerturbedWindowWeight_normalizer_ne_zero U β hn₃ M.1 M.2 keep E W)
      (interfacePerturbedWindowWeight_normalizer_ne_zero U β hn₃' M'.1 M'.2 keep' E' W')
      (ne_top_of_le_ne_top hf (interfacePerturbedWindowWeight_sum_le U β hn₃ M.1 M.2 keep E W))
      (ne_top_of_le_ne_top hf' (interfacePerturbedWindowWeight_sum_le U β hn₃' M'.1 M'.2 keep' E' W'))
    intro X X' hval
    let H := (e X).1
    let G := (e' X').1.1
    let Ha := (s₀ H).1
    have hGa : (href ▸ G.shift (-d) : InterfaceFinitePlanarHistory Pψa) = Ha :=
      (htval (e' X').1).symm.trans hval
    obtain ⟨hH, hX⟩ := he X
    obtain ⟨hG, hX'⟩ := he' X'
    obtain ⟨hHa, Y, hY⟩ := (hretSwap H).mp (e X).2
    have hshifted := reanchored_observation_code U β ψ hψ J origin ch' cha hsheet
      W' Wa G Ha hG hHa hGa X' Y hX' hY (A₀.image (quotientHex (diagonalLattice n' a' b')))
    have hsame := hobsCode β hβ₄ φ hφ ψa hψa c hc hc1 ha hb ha' hb' L B ω hω0 hω hn hn'
      o r (D : ℝ) hr hR hnD ht ht' hs hs' hD₁ F hφF hψF hbox hFball htri
      (fun q hq h => (hcommon q h).mp hq) W Wa hW hWaF H.1 H.2.1 H.2.2
      hH hHa X Y hX hY (A₀ : Set HexVertex) _ _
      Finset.coe_image Finset.coe_image (fun v hv => by linarith [hA₀ v hv])
    exact hshifted.symm.trans (congrArg (interfaceChartObservationRelative origin) hsame.symm)
  refine ⟨L, B, L', B', hω0, hω, hω', hf, hf', ?_, ?_, hcodeLaw, ?_⟩
  · intro f hfW
    obtain ⟨v, hv, hvf⟩ := hW ▸ (show f ∈ (W : Set _) from hfW)
    exact ⟨v, hv.1, hbox v hv, hvf⟩
  · intro f hfW
    have hW' : (W' : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F' :=
      interfaceWindowFaces_eq_planar_image ψ hψ o r ht₀'
    obtain ⟨v, hv, hvf⟩ := hW' ▸ (show f ∈ (W' : Set _) from hfW)
    exact ⟨v, hv.1, hbox' v hv, hvf⟩
  · unfold InterfaceReanchoredGroupLifts interfacePerturbedRestrictedKernelOfFiniteSum
    refine reanchored_patternSupport s₀ t rφ rψ ra hretSwap shiftRetained e e' _ _
      (interfacePerturbedPlanarHistoryWeight U β kp) (interfacePerturbedPlanarHistoryWeight U β kp')
      (interfacePerturbedPlanarHistoryWeight U β kp) hw hw' hswapWeight hshiftWeight _ _ _ ?_
      (interfacePerturbedWindowWeight_normalizer_ne_zero U β hn₃ M.1 M.2 keep E W)
      (interfacePerturbedWindowWeight_normalizer_ne_zero U β hn₃' M'.1 M'.2 keep' E' W')
      (ne_top_of_le_ne_top hf (interfacePerturbedWindowWeight_sum_le U β hn₃ M.1 M.2 keep E W))
      (ne_top_of_le_ne_top hf' (interfacePerturbedWindowWeight_sum_le U β hn₃' M'.1 M'.2 keep' E' W'))
    intro X X' hval
    let H := (e X).1
    let G := (e' X').1.1
    let Ha := (s₀ H).1
    have hGa : (href ▸ G.shift (-d) : InterfaceFinitePlanarHistory Pψa) = Ha :=
      (htval (e' X').1).symm.trans hval
    obtain ⟨hH, hXcopy⟩ := he X
    obtain ⟨hG, hX'copy⟩ := he' X'
    obtain ⟨hHa, Y, hY⟩ := (hretSwap H).mp (e X).2
    obtain ⟨P, Kswap, hP, hPa, hbound, hswapGroup⟩ :=
      hobs β hβ₂ φ hφ ψa hψa c hc hc1 ha hb ha' hb' L B ω hω0 hω hn hn'
        o r (D : ℝ) hr hR hnD ht ht' hs hs' hD₁ F hφF hψF hbox hFball htri
        (fun q hq h => (hcommon q h).mp hq) W Wa hW hWaF H.1 H.2.1 H.2.2
        hH hHa X Y hXcopy hY (A₀ : Set HexVertex) _ _
        Finset.coe_image Finset.coe_image (fun v hv => by linarith [hA₀ v hv])
    obtain ⟨Kshift, hshiftGroup⟩ := reanchored_observation_groups U β ψ hψ J origin ch' cha hsheet
      W' Wa G Ha hG hHa hGa X' Y hX'copy hY (A₀.image (quotientHex (diagonalLattice n' a' b')))
    let Kgroup := Kswap.trans Kshift.symm
    refine ⟨P, Kgroup, hP, hPa, hbound, fun g => ?_⟩
    obtain ⟨hcode, ⟨f, hf⟩, Q, hQP, hQ, hQa⟩ := hswapGroup g
    obtain ⟨hcode', htranslate, hfaces⟩ := hshiftGroup (Kgroup g)
    have heq : Kshift (Kgroup g) = Kswap g := Kshift.apply_symm_apply _
    rw [heq] at hcode' htranslate hfaces
    refine ⟨(congrArg (interfaceChartObservationRelative origin) hcode).trans hcode',
      ?_, Q, hQP, hQ, ?_⟩
    · obtain ⟨f', hf'⟩ := reanchored_atomSwap_of_translated_group J ch cha F hψF o r
        g.1 (Kgroup g).1 (Kswap g).1 htranslate f hf
      let R₀ : ℝ := max (r + historyRadius β + 10) ((D : ℝ) + 8)
      refine ⟨F, hψF, f', cha, R₀, hsheet, rfl, ?_, ?_, hf'⟩
      · rintro v ⟨q, hq, hv⟩
        exact (hq.2 v (by simpa [projectedPlaquetteTriangles] using hv) _
          (triangleCenter_mem_region v)).le
      · refine ⟨le_max_left _ _, ?_, ?_, fun u hu => ?_⟩
        · dsimp only [R₀]
          rw [mul_max_of_nonneg _ _ (by norm_num)]
          exact max_lt ht hnD
        · dsimp only [R₀]
          rw [mul_max_of_nonneg _ _ (by norm_num)]
          exact max_lt ht' hnD'
        · exact (reanchored_sheet_center_bound o D u (hD₁ u hu)).trans (le_max_right _ _)
    · have h := hfaces.symm.trans hQa
      have hfun :
          (fun q => interfaceDiagonalFaceEquiv n' a' b' J
            (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') q)) =
          (fun q => quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')
            (sosMixedTranslateOrientedFace J q)) := by
        funext q
        exact interfaceDiagonalFaceEquiv_quotient n' a' b' J q
      apply (interfaceDiagonalFaceEquiv n' a' b' J).injective.image_injective
      calc
        _ = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' Q := h
        _ = _ := by
          rw [Set.image_image, hfun,
            ← Set.image_image (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b'))
              (sosMixedTranslateOrientedFace J)]
          have hpre : sosMixedTranslateOrientedFace J '' (sosMixedTranslateOrientedFace J ⁻¹' Q) = Q :=
            Set.image_preimage_eq _ (sosMixedTranslateOrientedFaceEquiv J).surjective
          rw [hpre]

end
end TiltedIsing.Impl.Interface
