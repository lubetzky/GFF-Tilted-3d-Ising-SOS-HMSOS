-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartObservedGroups
import TiltedIsing.Impl.Interface.InterfacePlanarSwapChanges

/-! # Observed groups on a common planar chart

Record the changed planar cubes of each isolated atom, keeping both levels
of regrouping in the physical observation (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- The final change set of an isolated atom, read inside the planar chart.
The reference spin and this set determine the final state on the chart. -/
def interfaceChartAtomCode
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b) (z : @InterfaceProposedGroupHistory n a b φ hφ) :
    Finset Cube :=
  ch.W.filter fun c => z.history.interface c ≠ φ.1 c

/-- The nested observation records complete groups, their expanded components,
and the planar change set of each atom. Its type is independent of the periods. -/
def interfaceChartObservationCode
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (G : Finset (Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ)))) :
    Finset (Finset (Finset (Finset Cube))) :=
  G.image (fun g => g.image (fun d => d.image (interfaceChartAtomCode ch)))

private theorem chartAtomCode_eq_filter_of_copy
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b) (z : @InterfaceProposedGroupHistory n a b φ hφ)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ)) (hH : H.ConfinedTo ch.W)
    (hz : z.history = interfaceCopyHistory ch H hH.1 hH.2) :
    interfaceChartAtomCode ch z = ch.W.filter (fun c => H.interface.1 c ≠ φ.1 c) := by
  ext c
  simp only [interfaceChartAtomCode, Finset.mem_filter]
  apply and_congr_right
  intro hc
  rw [hz]
  change (LocalCopy.copy _ _ (ch.W : Set Cube) (interfaceLocalInterface ch H hH.1 hH.2)).1
    (QuotientAddGroup.mk c) ≠ φ.1 c ↔ _
  rw [LocalCopy.copy_on_patch _ _ _ (ch.inj.mono ch.sheet_subset)
    (interfaceLocalInterface ch H hH.1 hH.2) hc]
  rfl

/-- Paired atoms record the same planar change set on the two chart sheets. -/
theorem interfaceChartAtomCode_eq_of_chart_swap
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {P : Set OrientedReferenceFace} {hψP : P ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ}
    {z : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (A : InterfaceAtomChartSwap ch ch' P hψP o r z z') :
    interfaceChartAtomCode ch z = interfaceChartAtomCode ch' z' := by
  let H' := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ)
    A.history P A.lowerFootprint hψP A.verticalFootprint
  rw [chartAtomCode_eq_filter_of_copy ch z A.history ⟨A.lowerConfined, A.verticalConfined⟩ A.leftCopy,
    chartAtomCode_eq_filter_of_copy ch' z' H' ⟨A.lowerConfined', A.verticalConfined'⟩ A.rightCopy]
  have he (c : Cube) : H'.interface.1 c ≠ ψ.1 c ↔ A.history.interface.1 c ≠ φ.1 c :=
    Set.ext_iff.mp (interfacePlanarSwap_complete_changes A.history P A.lowerFootprint hψP
      A.verticalFootprint) c
  ext c
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, hc⟩
    have hd := (he c).mpr hc
    exact ⟨by_contra (fun h => hd (interface_off_window ch' H' A.lowerConfined' A.verticalConfined' c h)), hd⟩
  · rintro ⟨_, hc⟩
    have hd := (he c).mp hc
    exact ⟨by_contra (fun h => hd (interface_off_window ch A.history A.lowerConfined A.verticalConfined c h)), hd⟩

private theorem chart_image_eq_of_membership
    {X Y Z : Type*} [DecidableEq Z] (S : Finset X) (S' : Finset Y) (e : ↥S ≃ ↥S')
    (T : Finset X) (T' : Finset Y) (hT : T ⊆ S) (hT' : T' ⊆ S')
    (f : X → Z) (f' : Y → Z) (hf : ∀ x : ↥S, f x.1 = f' (e x).1)
    (h : ∀ x : ↥S, x.1 ∈ T ↔ (e x).1 ∈ T') :
    T.image f = T'.image f' := by
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let z : ↥S := ⟨x, hT hx⟩
    exact ⟨(e z).1, (h z).mp hx, (hf z).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, he⟩ := e.surjective ⟨y, hT' hy⟩
    exact ⟨x.1, (h x).mpr (by rwa [he]), by simpa only [he] using hf x⟩

private theorem chart_mixedComponent_subset
    {X F : Type*} (Q : X → Finset F) (S : Finset X)
    {D : Finset X} (hD : D ∈ mixedComponents Q S) : D ⊆ S := by
  obtain ⟨C, rfl⟩ := (mem_mixedComponents Q S D).mp hD
  exact mixedComponent_subset Q S C

/-- The component and atom correspondences identify the two encoded physical observations. -/
theorem interfaceChartWindowObservationCode_eq_of_membership
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (enlarge : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enlarge' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (visible : Finset (InterfaceFaceOf n a b) → Prop)
    (visible' : Finset (InterfaceFaceOf n' a' b') → Prop)
    {W : Finset (InterfaceFaceOf n a b)} {W' : Finset (InterfaceFaceOf n' a' b')}
    (X : InterfacePerturbedWindowHistories enlarge W)
    (X' : InterfacePerturbedWindowHistories enlarge' W')
    (e : ↥X.1.1 ≃ ↥X'.1.1)
    (he : ∀ z : ↥X.1.1, interfaceChartAtomCode ch z.1 = interfaceChartAtomCode ch' (e z).1)
    (E : ↥(interfacePerturbedExpandedComponents X.1.1) ≃ ↥(interfacePerturbedExpandedComponents X'.1.1))
    (K : ↥(interfacePerturbedWindowObservation enlarge visible X) ≃
      ↥(interfacePerturbedWindowObservation enlarge' visible' X'))
    (hE : ∀ D (z : ↥X.1.1), z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1)
    (hK : ∀ G D, D.1 ∈ G.1 ↔ (E D).1 ∈ (K G).1) :
    interfaceChartObservationCode ch (interfacePerturbedWindowObservation enlarge visible X) =
      interfaceChartObservationCode ch' (interfacePerturbedWindowObservation enlarge' visible' X') := by
  have hD (D : ↥(interfacePerturbedExpandedComponents X.1.1)) :
      D.1.image (interfaceChartAtomCode ch) = (E D).1.image (interfaceChartAtomCode ch') :=
    chart_image_eq_of_membership _ _ e _ _
      (chart_mixedComponent_subset _ _ D.2) (chart_mixedComponent_subset _ _ (E D).2)
      _ _ he (hE D)
  unfold interfaceChartObservationCode
  have hG (G : ↥(interfacePerturbedWindowObservation enlarge visible X)) :
      G.1.image (fun d => d.image (interfaceChartAtomCode ch)) =
        (K G).1.image (fun d => d.image (interfaceChartAtomCode ch')) :=
    chart_image_eq_of_membership _ _ E _ _
      (chart_mixedComponent_subset _ _ (Finset.mem_filter.mp G.2).1)
      (chart_mixedComponent_subset _ _ (Finset.mem_filter.mp (K G).2).1)
      _ _ hD (hK G)
  exact chart_image_eq_of_membership _ _ K _ _ (Finset.Subset.refl _) (Finset.Subset.refl _)
    _ _ hG (fun G => iff_of_true G.2 (K G).2)

/-- The actual regrouped window observations agree on the common planar carrier. -/
theorem interfaceChartWindowObservationCode_eq_of_chart_swap
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
    ∀ {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (W₀ : Finset (InterfaceFaceOf n a b)) (W₀' : Finset (InterfaceFaceOf n' a' b'))
    (X : InterfacePerturbedWindowHistories (interfaceWitnessEnlargement U β M) W₀)
    (X' : InterfacePerturbedWindowHistories (interfaceWitnessEnlargement V β M') W₀'),
    let B := X.1.1
    let B' := X'.1.1
    ∀ (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace)
    (hψP : P ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1)
    (o : DiagonalPoint) (r : ℝ), 0 ≤ r → 6 * r + 4 < (n : ℝ) → 6 * r + 4 < (n' : ℝ) →
    ∀ (e : ↥B ≃ ↥B'),
    (∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1)) →
    (∀ z : ↥B, ∀ H : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1,
      interfacePlanarExpandedAtomFaces H.history ⊆ P) →
    ∀ (Q : Finset (HexVertex × HexVertex)),
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage (interfaceReferenceSurface M).1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage (interfaceReferenceSurface M').1 →
    Set.InjOn (projectPeriodicTile n a b) (Q : Set (HexVertex × HexVertex)) →
    Set.InjOn (projectPeriodicTile n' a' b') (Q : Set (HexVertex × HexVertex)) →
    SosLocalPlanarHistory.faceTile '' P ⊆ (Q : Set (HexVertex × HexVertex)) →
    tilingClosure (surfacePlaquetteImage (interfaceReferenceSurface M).1)
      (triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) (historyRadius β)) ⊆
        (Q : Set (HexVertex × HexVertex)) →
    InterfaceAtomsCompatible B →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) P →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    ∀ (A : Set OrientedReferenceFace),
    A ⊆ orientedReferenceFaces (interfaceReferenceSurface M).1 →
    A ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ SosLocalPlanarHistory.faceTile '' A →
    P ⊆ A →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) A →
    ∀ (Z : Set HexVertex)
      (W : Finset (QuotientHexVertex (diagonalLattice n a b)))
      (W' : Finset (QuotientHexVertex (diagonalLattice n' a' b'))),
    (W : Set _) = quotientHex (diagonalLattice n a b) '' Z →
    (W' : Set _) = quotientHex (diagonalLattice n' a' b') '' Z →
    Set.InjOn (quotientHex (diagonalLattice n a b)) (projectedFootprintTriangleSupport A ∪ Z) →
    Set.InjOn (quotientHex (diagonalLattice n' a' b')) (projectedFootprintTriangleSupport A ∪ Z) →
    let obs := interfacePerturbedWindowObservation (interfaceWitnessEnlargement U β M)
      (interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) W) X
    let obs' := interfacePerturbedWindowObservation (interfaceWitnessEnlargement V β M')
      (interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b') W') X'
    interfaceChartObservationCode ch obs = interfaceChartObservationCode ch' obs' := by
  obtain ⟨β₀, hβ₀⟩ := interfaceChartWindowObservation_equiv_of_chart_swap U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' M M' W₀ W₀' X X' B B' ch ch' P hψP o r hr hn hn'
    e paired hclosed Q hQ hQ' hQinj hQinj' hP hball hc hi hi' hs hs'
    A hA hA' hQA hPA hAi hAi' Z W W' hW hW' ht ht' obs obs'
  obtain ⟨E, K, hE, hK⟩ := hβ₀ β hβ M M' W₀ W₀' X X' ch ch' P hψP o r hr hn hn'
    e paired hclosed Q hQ hQ' hQinj hQinj' hP hball hc hi hi' hs hs'
    A hA hA' hQA hPA hAi hAi' Z W W' hW hW' ht ht'
  exact interfaceChartWindowObservationCode_eq_of_membership M M' ch ch' _ _ _ _ X X' e
    (fun z => interfaceChartAtomCode_eq_of_chart_swap (Classical.choice (paired z))) E K hE hK

end
end TiltedIsing.Impl.Interface
