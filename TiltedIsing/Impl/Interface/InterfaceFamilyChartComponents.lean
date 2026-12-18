-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartWindow

/-! # Actual expanded components under the chart pairing

The expanded overlap graph comparison transports the first regrouping
and restricts the original atom pairing to each matched component
(Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The actual expanded components correspond, with membership given
by the original chart pairing of atoms. -/
theorem interfaceExpandedComponents_equiv_of_chart_swap
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {P : Set OrientedReferenceFace} {hψP : P ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ}
    {B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)}
    {B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ)}
    (e : ↥B ≃ ↥B')
    (paired : ∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1))
    (hclosed : ∀ z : ↥B, ∀ A : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1,
      interfacePlanarExpandedAtomFaces A.history ⊆ P)
    (hi : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) P)
    (hi' : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P) :
    ∃ E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'),
      ∀ D z, z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1 := by
  let Q := @interfacePerturbedExpandedPattern n a b φ hφ
  let Q' := @interfacePerturbedExpandedPattern n' a' b' ψ hψ
  let G := (EnlargedGas.overlapGraph Q).induce (B : Set _)
  let G' := (EnlargedGas.overlapGraph Q').induce (B' : Set _)
  let componentEquiv {α δ : Type} [DecidableEq α] [DecidableEq δ] (p : α → Finset δ)
      (S : Finset α) : ((EnlargedGas.overlapGraph p).induce (S : Set _)).ConnectedComponent ≃
          ↥(EnlargedGas.mixedComponents p S) := by
    apply Equiv.ofBijective (fun C => ⟨EnlargedGas.mixedComponent p S C, (EnlargedGas.mem_mixedComponents p S _).mpr ⟨C, rfl⟩⟩)
    constructor
    · intro C D he
      obtain ⟨v, hv⟩ := C.exists_rep
      have hC := (EnlargedGas.mem_mixedComponent p S C v.1).mpr ⟨v.2, hv⟩
      have he' : EnlargedGas.mixedComponent p S C = EnlargedGas.mixedComponent p S D := congrArg Subtype.val he
      rw [he'] at hC
      obtain ⟨_, hD⟩ := (EnlargedGas.mem_mixedComponent p S D v.1).mp hC
      exact hv.symm.trans hD
    · intro D
      obtain ⟨C, hc⟩ := (EnlargedGas.mem_mixedComponents p S D.1).mp D.2
      exact ⟨C, Subtype.ext hc⟩
  obtain ⟨g, hg⟩ := interfaceExpandedOverlapGraph_iso_of_chart_swap e paired hclosed hi hi'
  let l := componentEquiv Q B
  let k := componentEquiv Q' B'
  refine ⟨l.symm.trans (g.connectedComponentEquiv.trans k), ?_⟩
  intro D z
  let C : G.ConnectedComponent := l.symm D
  have hD : D.1 = EnlargedGas.mixedComponent Q B C := congrArg Subtype.val (l.apply_symm_apply D).symm
  have mem (v : ↥B) (K : G.ConnectedComponent) :
      v.1 ∈ EnlargedGas.mixedComponent Q B K ↔ G.connectedComponentMk v = K := by
    rw [EnlargedGas.mem_mixedComponent]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩
  have mem' (v : ↥B') (K : G'.ConnectedComponent) :
      v.1 ∈ EnlargedGas.mixedComponent Q' B' K ↔ G'.connectedComponentMk v = K := by
    rw [EnlargedGas.mem_mixedComponent]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩
  change z.1 ∈ D.1 ↔ (e z).1 ∈ EnlargedGas.mixedComponent Q' B' (g.connectedComponentEquiv C)
  rw [hD, mem, mem', ← hg]
  exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := g)).symm

end
end TiltedIsing.Impl.Interface
