-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementTails
public import TiltedIsing.Impl.Transfer.InterfaceDecoderRecovery
import TiltedIsing.Impl.Transfer.InterfaceDecoderThirdRecords
import TiltedIsing.Impl.Transfer.PhysicalHmsosQuotientFibers
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsConnectedness
import TiltedIsing.Impl.Lozenge.TorusBounds

/-! # Periodic column displacement and the actual primitive group

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The two lower stages use one group on a changed
physical column. Before quotient identification can repeat the diagonal
projections, their count gives the needed group-size lower bound.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

private theorem interfaceAtom_lowerColumnAnchor
    {M : RootingVolumeTorusTiling n Θ₁ Θ₂} (a : InterfaceAtomOf M)
    (z : ℤ × ℤ) (k : ℤ)
    (hchanged : a.history.lower.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k) ∨
      a.history.lower.finalSurface (z.1, z.2, k) ≠ a.history.lower.intermediate (z.1, z.2, k)) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (columnReferenceFace (interfaceReferenceSurface M).1 z) ∈ interfacePerturbedExpandedPattern a := by
  have hechoice : a.history.lower.intermediate (z.1, z.2, k) ≠
      (interfaceReferenceSurface M).1 (z.1, z.2, k) ∨
      a.history.lower.finalSurface (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k) := by
    rcases hchanged with h | h
    · exact Or.inl h
    · by_cases he : a.history.lower.intermediate (z.1, z.2, k) =
          (interfaceReferenceSurface M).1 (z.1, z.2, k)
      · exact Or.inr (fun h' => h (h'.trans he.symm))
      · exact Or.inl he
  have hAnchor := interfaceExpandedFootprint_lowerColumnAnchor a.history a.component z (by
    rw [interfaceRestrictedIntermediate_atom, interfaceRestrictedOutput_atom]
    exact hechoice.imp (fun h => ⟨k, h⟩) (fun h => ⟨k, h⟩))
  apply interfacePerturbedExpandedPattern_contains_old a
  exact ⟨_, hAnchor, rfl⟩

/-- The same actual group carries the reference face and every lower-stage
change on the physical column. -/
theorem interfaceLowerColumnGroup_of_changed {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)
    (z : ℤ × ℤ) (hc : ∃ k : ℤ,
      X.lower.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k) ∨
      X.lower.finalSurface (z.1, z.2, k) ≠ X.lower.intermediate (z.1, z.2, k)) :
    ∃ G ∈ interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (columnReferenceFace (interfaceReferenceSurface M).1 z) ∈
        EnlargedGas.mixedFamilyPattern (interfaceWitnessEnlargement U β M) G ∧
      ∀ k : ℤ,
        (X.lower.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k) ∨
          X.lower.finalSurface (z.1, z.2, k) ≠ X.lower.intermediate (z.1, z.2, k)) →
        quotientHex (diagonalLattice n Θ₁ Θ₂) (blackVertex (diagProj (z.1, z.2, k))) ∈
          interfaceFaceFootprint (EnlargedGas.mixedFamilyPattern (interfaceWitnessEnlargement U β M) G) := by
  let enl := interfaceWitnessEnlargement U β M
  let q := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
    (columnReferenceFace (interfaceReferenceSurface M).1 z)
  have hatom (k : ℤ)
      (h : X.lower.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k) ∨
        X.lower.finalSurface (z.1, z.2, k) ≠ X.lower.intermediate (z.1, z.2, k)) :
      ∃ a ∈ interfaceHistoryAtoms X,
        (a.history.lower.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k) ∨
          a.history.lower.finalSurface (z.1, z.2, k) ≠ a.history.lower.intermediate (z.1, z.2, k)) := by
    rcases h with h | h
    · obtain ⟨a, ha, h₁⟩ := (interfaceHistory_intermediate_ne_iff X _).mp h
      exact ⟨a, ha, Or.inl h₁⟩
    · obtain ⟨a, ha, h₂⟩ := (interfaceHistory_final_ne_iff X _).mp h
      exact ⟨a, ha, Or.inr h₂⟩
  obtain ⟨k₀, h₀⟩ := hc
  obtain ⟨a₀, ha₀, h₀'⟩ := hatom k₀ h₀
  obtain ⟨G, hG, haG⟩ := interfaceHistoryAtoms_mem_group enl X a₀ ha₀
  have hq₀ : q ∈ interfacePerturbedExpandedPattern a₀ :=
    interfaceAtom_lowerColumnAnchor a₀ z k₀ h₀'
  refine ⟨G, hG, ?_, ?_⟩
  · obtain ⟨B, hBG, haB⟩ := Finset.mem_biUnion.mp haG
    exact interfaceAtomPattern_subset_group (interfaceWitnessEnlargement_cover U β M B) hBG haB hq₀
  · intro k hk
    obtain ⟨a, ha, haChange⟩ := hatom k hk
    obtain ⟨G', hG', haG'⟩ := interfaceHistoryAtoms_mem_group enl X a ha
    have hqa : q ∈ interfacePerturbedExpandedPattern a :=
      interfaceAtom_lowerColumnAnchor a z k haChange
    have hGG' : G = G' := by
      by_contra hne
      exact (Finset.disjoint_left.mp
        (interfaceHistoryGroups_pattern_disjoint enl X G G' hG hG' hne a₀ haG a haG')) hq₀ hqa
    rw [← hGG'] at haG'
    have haChange' : a.history.lower.intermediate (z.1, z.2, k) ≠
        (interfaceReferenceSurface M).1 (z.1, z.2, k) ∨
        a.history.lower.finalSurface (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k) ∨
        a.history.interface (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k) := by
      by_cases hI : a.history.lower.intermediate (z.1, z.2, k) =
          (interfaceReferenceSurface M).1 (z.1, z.2, k)
      · exact Or.inr (Or.inl (fun h => (haChange.resolve_left (not_not_intro hI)) (h.trans hI.symm)))
      · exact Or.inl hI
    apply interfaceGroup_changedCube_footprint_stage (interfaceWitnessEnlargement_cover U β M)
      haG' (z.1, z.2, k) haChange'
    rw [← hexTri_zero]
    exact hexTri_mem_cubeProjectionTriangles _ 0

/-- The projections of a run of at most half the torus side's worth of
vertical cubes are distinct in the actual diagonal quotient. -/
theorem interfaceQuotientColumnProjection_injOn
    (z : ℤ × ℤ) (r : ℕ) (hr : 2 * r ≤ (n : ℕ)) (a : ℤ) :
    Set.InjOn (fun k : ℤ => quotientHex (diagonalLattice n Θ₁ Θ₂)
      (blackVertex (diagProj (z.1, z.2, k)))) (Set.Ico a (a + (r : ℤ))) := by
  intro k hk l hl he
  rcases hk with ⟨hk₁, hk₂⟩
  rcases hl with ⟨hl₁, hl₂⟩
  by_contra hne
  have hmem := (quotientHex_eq_iff _ _ _).mp he
  have hdiff :
      (blackVertex (diagProj (z.1, z.2, k))).1 -
        (blackVertex (diagProj (z.1, z.2, l))).1 = (l - k, l - k) := by
    ext <;> simp [blackVertex, diagProj, Prod.sub_def]
  rw [hdiff] at hmem
  have hnonzero : ((l - k, l - k) : HexCoord) ≠ 0 := by
    intro heq
    have := congrArg Prod.fst heq
    change l - k = 0 at this
    omega
  have hshort := diagonalLattice_shortest n Θ₁ Θ₂ _ hmem.1 hnonzero
  change ((n : ℕ) : ℤ) ≤ |l - k| + |l - k| at hshort
  rcases le_total k l with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hshort
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hshort
    omega

private theorem interfaceGraphColumns_ne_of_between {σ τ : Cube → Bool}
    (hs : IsGraphConfiguration σ) (ht : IsGraphConfiguration τ) (z : ℤ × ℤ) (k : ℤ)
    (hl : min (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z) ≤ k)
    (hu : k < max (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z)) :
    σ (z.1, z.2, k) ≠ τ (z.1, z.2, k) := by
  rw [hs z k, ht z k]
  by_cases hk : k < TiltedIsing.columnHeight σ z
  · have hq : ¬ k < TiltedIsing.columnHeight τ z := by omega
    simp [hk, hq]
  · have hq : k < TiltedIsing.columnHeight τ z := by omega
    simp [hk, hq]

/-- On a periodic history, a displacement of size `r` forces a group
through the column's reference face of size at least `r / 4`, in the
finite-volume range `2r ≤ n` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePeriodicDisplacement_requires_large_group {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)
    (z : ℤ × ℤ) (r : ℕ) (hr : 1 ≤ r) (hrn : 2 * r ≤ (n : ℕ))
    (hlarge : r ≤
      (TiltedIsing.columnHeight X.lower.intermediate z -
        TiltedIsing.columnHeight (interfaceReferenceSurface M).1 z).natAbs +
      (TiltedIsing.columnHeight X.lower.finalSurface z -
        TiltedIsing.columnHeight X.lower.intermediate z).natAbs) :
    ∃ G ∈ interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (columnReferenceFace (interfaceReferenceSurface M).1 z) ∈
        EnlargedGas.mixedFamilyPattern (interfaceWitnessEnlargement U β M) G ∧
      r ≤ 4 * (EnlargedGas.mixedFamilyPattern (interfaceWitnessEnlargement U β M) G).card := by
  classical
  let φ := interfaceReferenceSurface M
  have href : IsGraphConfiguration φ.1 := by
    obtain ⟨L, hL⟩ := φ.2
    exact graphConfiguration_of_verticalAntitone φ.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ L φ.1 hL 2) (sosPhysicalImageReference_monotone M).2.2
  have hmid : IsGraphConfiguration X.lower.intermediate := X.lower.intermediateHmsos.1
  have hfin : IsGraphConfiguration X.lower.finalSurface := by
    obtain ⟨L, hL⟩ := X.lower.finalPeriodic
    exact graphConfiguration_of_verticalAntitone X.lower.finalSurface
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ L _ hL 2) X.lower.finalSos
  let a := TiltedIsing.columnHeight φ.1 z
  let b := TiltedIsing.columnHeight X.lower.intermediate z
  let c := TiltedIsing.columnHeight X.lower.finalSurface z
  change r ≤ (b - a).natAbs + (c - b).natAbs at hlarge
  have hsome : ∃ k : ℤ,
      X.lower.intermediate (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k) ∨
      X.lower.finalSurface (z.1, z.2, k) ≠ X.lower.intermediate (z.1, z.2, k) := by
    by_cases hba : b = a
    · have hcb : c ≠ b := by omega
      exact ⟨min c b, Or.inr (interfaceGraphColumns_ne_of_between hfin hmid z _
        le_rfl (by omega : min c b < max c b))⟩
    · exact ⟨min b a, Or.inl (interfaceGraphColumns_ne_of_between hmid href z _
        le_rfl (by omega : min b a < max b a))⟩
  obtain ⟨G, hG, hanchor, hcover⟩ := interfaceLowerColumnGroup_of_changed U β M X z hsome
  let P := EnlargedGas.mixedFamilyPattern (interfaceWitnessEnlargement U β M) G
  let T := interfaceFaceFootprint P
  have hsize : r ≤ 2 * T.card :=
    interfaceDisplacement_requires_footprint_card _ T r a b c
      (interfaceQuotientColumnProjection_injOn z r hrn)
      (fun k hl hu => hcover k (Or.inl (interfaceGraphColumns_ne_of_between hmid href z k hl hu)))
      (fun k hl hu => hcover k (Or.inr (interfaceGraphColumns_ne_of_between hfin hmid z k hl hu)))
      hlarge
  have htri : T.card ≤ 2 * P.card := by
    calc
      T.card ≤ ∑ q ∈ P, (interfaceQuotientPlaquetteTriangles q.1).card := Finset.card_biUnion_le
      _ = 2 * P.card := by simp [interfaceQuotientPlaquetteTriangles_card, Nat.mul_comm]
  refine ⟨G, hG, hanchor, ?_⟩
  change r ≤ 4 * P.card
  omega

/-- In a complete history with horizontal origin, a large Palm displacement
forces a large group through the black triangle over the diagonal origin. -/
theorem interfacePalmDisplacement_requires_large_group {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)
    (hface : interfaceJointEncode U β M X ∈ interfaceJointHorizontalFace)
    (r : ℕ) (hr : 1 ≤ r) (hrn : 2 * r ≤ (n : ℕ))
    (hlarge : interfacePalmHistory ⟨M, X⟩ ∈ interfacePhysicalDisplacementEvent r) :
    ∃ G ∈ interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X,
      quotientHex (diagonalLattice n Θ₁ Θ₂) (blackVertex 0) ∈
        interfaceFaceFootprint (EnlargedGas.mixedFamilyPattern (interfaceWitnessEnlargement U β M) G) ∧
      r ≤ 4 * (EnlargedGas.mixedFamilyPattern (interfaceWitnessEnlargement U β M) G).card := by
  let φ := interfaceReferenceSurface M
  obtain ⟨a, ha⟩ := (baseOrient_eq_two_iff M).mp hface
  have hShift := interfacePalmHistory_eq_translate ⟨M, X⟩ a ha
  have hHeight (σ : Cube → Bool) (hσ : HasFiberEnds 2 σ) :
      TiltedIsing.columnHeight (physicalInterfaceCubeTranslate (-a, -a, -a) σ) 0 =
        TiltedIsing.columnHeight σ (a, a) - a := by
    change TiltedIsing.columnHeight (fun c : Cube => σ (c - (-a, -a, -a))) 0 = _
    rw [physicalInterface_columnHeight_cubeTranslate σ hσ (-a, -a, -a)]
    simp [physicalHmsosTranslate, sub_eq_add_neg]
  obtain ⟨Lφ, hLφ⟩ := φ.2
  obtain ⟨LH, hLH⟩ := X.lower.intermediatePeriodic
  obtain ⟨LS, hLS⟩ := X.lower.finalPeriodic
  have hφ := hHeight φ.1 (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ Lφ _ hLφ 2)
  have hH := hHeight X.lower.intermediate (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ LH _ hLH 2)
  have hS := hHeight X.lower.finalSurface (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ LS _ hLS 2)
  rw [hShift] at hlarge
  change r ≤
    (TiltedIsing.columnHeight (physicalInterfaceCubeTranslate (-a, -a, -a) X.lower.intermediate) 0 -
      TiltedIsing.columnHeight (physicalInterfaceCubeTranslate (-a, -a, -a) φ.1) 0).natAbs +
    (TiltedIsing.columnHeight (physicalInterfaceCubeTranslate (-a, -a, -a) X.lower.finalSurface) 0 -
      TiltedIsing.columnHeight (physicalInterfaceCubeTranslate (-a, -a, -a) X.lower.intermediate) 0).natAbs
    at hlarge
  rw [hφ, hH, hS, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hlarge
  obtain ⟨G, hG, hAnchor, hSize⟩ :=
    interfacePeriodicDisplacement_requires_large_group U β M X (a, a) r hr hrn hlarge
  have hφa : TiltedIsing.columnHeight φ.1 (a, a) = a := by
    have hspin : φ.1 = occupiedCubeConfiguration (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) :=
      diagonalTilingVolumeLift_rootingT1Config_occupied n Θ₁ Θ₂ M.1 M.2
    rw [hspin, physicalHmsos_columnHeight_occupied, ha]
  refine ⟨G, hG, ?_, hSize⟩
  apply mem_interfaceFaceFootprint.mpr
  refine ⟨_, hAnchor, ?_⟩
  apply quotientHex_mem_interfaceQuotientPlaquetteTriangles
  have hblack := interfaceHorizontalFace_black φ.1 (a, a)
  rw [show interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) (a, a) = 0 by
    simp [interfaceColumnAnchorSite, hφa]] at hblack
  rw [← hblack]
  change (plaquetteEdge (interfaceHorizontalFace φ.1 (a, a)).1.1
    (interfaceHorizontalFace φ.1 (a, a)).1.2).1 ∈
      projectedPlaquetteTriangles (interfaceHorizontalFace φ.1 (a, a)).1
  simp [projectedPlaquetteTriangles]

/-! ## Statement

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The conditional geometry bound
`interfacePeriodicDisplacement_requires_large_group` uses the actual
three-stage history and the interface enlargement. A displacement
at least `r` forces a group through the reference face of the changed
column. The projected changed intervals give size at least `r / 4`
throughout the range `1 ≤ r`, `2r ≤ n`; no diameter assumption is
needed in this range.
-/

end TiltedIsing.Impl.Transfer
end
