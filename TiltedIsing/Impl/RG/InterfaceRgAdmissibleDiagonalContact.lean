-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalWitness
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalMarks
import TiltedIsing.Impl.Interface.InterfaceContactToggleLocality

/-! # Contact changes in diagonally aligned reference windows -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical symmDiff

noncomputable section

private theorem bondChange_iff_endpointChange (a b c d : Bool) :
    (a ≠ b ∧ ¬ (c ≠ d) ∨ c ≠ d ∧ ¬ (a ≠ b)) ↔
      (a ≠ c ∧ ¬ (b ≠ d) ∨ b ≠ d ∧ ¬ (a ≠ c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The fixed physical shift sends the entire change set of the transported
actual component to the corresponding plaquettes, including faces outside the reference. -/
theorem interfaceRgActualReference_componentContactChange_of_alignment :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)).matching.descend →
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface N)
            (sosPhysicalImageReference_monotone N)).matching.descend →
        InterfaceRgWitnessScaleOrSmall β n Θ₁ Θ₂ →
        ∀ (K : ℤ),
          sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
            sosSmallLocality_faceWindow (interfaceReferenceSurface N) P →
        ∀ (g : (interfaceMarkedGasData U hn M β t).Config),
          (interfaceMarkedGasData U hn M β t).pattern g ⊆ interfaceRgPatternFaces M P →
        ∀ (B : InterfaceGasComp M), Sum.inl B ∈ g.support →
        ∃ (D : InterfaceGasComp N) (e : ↥B.1 ↪ InterfaceAtomOf N),
          D.1 = B.1.attach.map e ∧
          (∀ a : ↥B.1, InterfaceRgDiagonalAtomMatch K a.1 (e a)) ∧
          interfaceExpandedComponentPattern N D.1 =
            (interfaceExpandedComponentPattern M B.1).image (fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
              ((q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)) ∧
          interfaceExpandedComponentExcess N D.1 = interfaceExpandedComponentExcess M B.1 ∧
          interfaceWitnessEnlargement U β N D.1 =
            (interfaceWitnessEnlargement U β M B.1).image (fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
              ((q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)) ∧
          ∀ q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3,
            interfacePhysicalPlaquetteEquiv U hn N.1 N.2 (q.1 + QuotientAddGroup.mk (K,K,K), q.2) ∈
                interfaceCompChange U hn N D ↔
              interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q ∈ interfaceCompChange U hn M B := by
  obtain ⟨β₀, hβ₀⟩ := interfaceRgActualReference_componentEnlargement_of_alignment
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys K hK g hg B hB
  obtain ⟨D, e, he, hDP, hAtoms, hDisagree, hFoot⟩ :=
    hβ₀ U β hβ hn M N t P hM hN hsys K hK g hg B hB
  refine ⟨D, e, he, fun a => (hAtoms a).2.2, hDP, ?_, hFoot, ?_⟩
  · unfold interfaceExpandedComponentExcess
    rw [he, Finset.sum_map]
    calc
      _ = ∑ a ∈ B.1.attach, interfaceProposedGroupEnergy a.1 :=
        Finset.sum_congr rfl fun a _ => (hAtoms a).2.1
      _ = _ := Finset.sum_attach B.1 interfaceProposedGroupEnergy
  · rintro ⟨q, j⟩
    induction q using Quotient.inductionOn with
    | h c =>
      rw [← QuotientAddGroup.mk_add]
      change interfaceBondPlaquette U hn N.1 N.2 (c + (K,K,K), j) ∈
          interfaceCompChange U hn N D ↔
        interfaceBondPlaquette U hn M.1 M.2 (c,j) ∈ interfaceCompChange U hn M B
      simp only [interfaceCompChange, interfaceGroupContactChange', Finset.mem_symmDiff,
        interfaceBondPlaquette_mem_contactFaces]
      rw [add_right_comm c (K,K,K) (TiltedIsing.unitVec j)]
      refine (bondChange_iff_endpointChange _ _ _ _).trans
        (Iff.trans ?_ (bondChange_iff_endpointChange _ _ _ _).symm)
      exact or_congr (and_congr (hDisagree c) (not_congr (hDisagree _)))
        (and_congr (hDisagree _) (not_congr (hDisagree c)))

end
end TiltedIsing.Impl.RG
