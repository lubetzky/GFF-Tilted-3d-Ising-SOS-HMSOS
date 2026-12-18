-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumEndpointFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumLiftedComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumEndpointIncidence
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularLift
import Mathlib.Tactic

/-! # Source-rooted planar fibres of actual regular vacuum histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Grassmann Transfer Weak51

private theorem freeInput_exists_lift (T : RGTorusShape) (q : RGTorusEdgeOrbit T) :
    ∃ a : TorusFirstTreesPlanarSourceEdge,
      rgPlanarEdgeOrbit T a.val = q ∧
      Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        ((TorusFirstTreesPlanarInput.support (.inr a)) : Set HexVertex) := by
  let Γ := rgPeriodLattice T.basis
  obtain ⟨z,hz⟩ := quotientHex_surjective Γ q.1.val
  have hzB : z.2 = true := (congrArg Prod.snd hz).trans q.1.property
  let e : CoefficientRgEdge := (z.1,q.2)
  let a : TorusFirstTreesPlanarSourceEdge :=
    ⟨torusFirstStepSourceEdge e, (honeycomb_adj_black_iff e.1 _).mpr ⟨e.2,rfl⟩,rfl⟩
  refine ⟨a,Prod.ext (Subtype.ext ?_) (edgeOrientation_blackNeighbor _ _),?_⟩
  · change quotientHex Γ (blackVertex z.1) = q.1.val
    have h : blackVertex z.1 = z := Prod.ext rfl hzB.symm
    exact h.symm ▸ hz
  · intro x hx y hy he
    change x ∈ ({a.val.1,a.val.2} : Finset HexVertex) at hx
    change y ∈ ({a.val.1,a.val.2} : Finset HexVertex) at hy
    have hc := ((quotientHex_eq_iff _ _ _).mp he).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | cases hc

/-- Regularity is measured by the actual interaction patterns of the
original torus tuple. Free-source endpoints may occur at any size. -/
abbrev VacuumRegularInputs {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T J) : Prop :=
  ∀ v (q : RGTorusPattern T), p v = .inl q →
    (rgTorusPatternSize q : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)

/-- Every original regular history has a reference planar tuple.
Every allocated source with nonzero activity has an incidence in the
reference input that owns it. This selection uses the physical
amplitude and works for contact as well as split allocations. -/
theorem physicalVacuumRegularAllocation_exists_reference
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ}
    (p : Fin (k+1) → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    (hreg : VacuumRegularInputs D p)
    (e : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1)) :
    let amp v (X : CoefficientRgFiniteSource E) :=
      physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X) (p v)
    let direction (j : Fin (m+1)) : CoefficientRgFiniteSource E := Pi.single (e j) 1
    (∏ v, sourceDirectionalDerivative (sourceAllocatedDirections owner direction v) (amp v) 0) ≠ 0 →
    ∃ (P : Fin (k+1) → TorusFirstTreesPlanarInput)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex)),
      (∀ v, (p v).map id Subtype.val = (P v).project T (hi v)) ∧
      (∀ v q, P v = .inl q →
        (rgPlanarPatternSize q : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)) ∧
      (∀ v q, P v = .inl q →
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset q) : Set HexCoord)) ∧
      ∃ a : Fin (m+1) → CoefficientRgEdge, ∀ j,
        torusFirstStepSourceEdge (a j) ∈ (P (owner j)).edges ∧
        (a j).2 = (e j).val.2 ∧ (a j).1 - (e j).val.1 ∈ rgPeriodLattice T.basis := by
  intro amp direction hnonzero
  have hLift (v : Fin (k+1)) :
      ∃ (P : TorusFirstTreesPlanarInput)
        (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex)),
        (p v).map id Subtype.val = P.project T hi ∧
        ∀ q, P = .inl q →
          (rgPlanarPatternSize q : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) ∧
          Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
            (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset q) : Set HexCoord) := by
    cases hp : p v with
    | inl q =>
      obtain ⟨P,hi,hq,_,hs,hc⟩ := lastMode_movingVacuum_regularLift_of_small D hT q (hreg v q hp)
      refine ⟨.inl P,hi,congrArg Sum.inl hq.symm,fun Q hQ => ?_⟩
      exact Sum.inl.inj hQ ▸ ⟨hs,hc⟩
    | inr q =>
      obtain ⟨a,ha,hi⟩ := freeInput_exists_lift T q.val
      exact ⟨.inr a,hi,congrArg Sum.inr ha.symm,fun P h => (Sum.inr_ne_inl h).elim⟩
  choose P hi hP using hLift
  have hproj (v : Fin (k+1)) := (hP v).1
  obtain ⟨a,ha,_⟩ := physicalVacuumAllocatedEndpoint_exists_sourceIncidences D β ξ hT cut y
    p P hi hproj e owner hnonzero
  exact ⟨P,hi,hproj,fun v q h => ((hP v).2 q h).1,fun v q h => ((hP v).2 q h).2,a,ha⟩

/-- The sum of any absolutely summable physical planar contractions on the
regular allocated fibre can be indexed by the selected tree images of its
original history. The source-zero pin and every relative source image
are the same in the two evaluations. -/
theorem physicalVacuumRegularAllocation_hasSum_of_selectedLineFibre
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori) {k m : ℕ}
    (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hsmall : ∀ v p, P v = .inl p →
      (rgPlanarPatternSize p : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ))
    (e a : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (k+1))
    (ha : ∀ j, torusFirstStepSourceEdge (a j) ∈ (P (owner j)).edges)
    (hs : ∀ j, (a j).2 = (e j).2 ∧ (a j).1 - (e j).1 ∈ rgPeriodLattice T.basis)
    (tree : Finset (ForestPair (Fin (k+1)))) (htree : tree ∈ wickSpanningTrees)
    (left : Fin tree.toList.length → Fin (k+1)) :
    let Γ := rgPeriodLattice T.basis
    let Fib (v : Fin (k+1)) :=
      {Q : TorusFirstTreesPlanarInput // ∃ hQ, Q.project T hQ = (P v).project T (hi v)}
    let I := {u : ((v : Fin (k+1)) → Fib v) × (Fin m → Γ) //
        ∀ j, torusFirstStepSourceEdge
          ((e j).1 + (Fin.cons (α := fun _ => Γ) 0 u.2 j).val,(e j).2) ∈
          (u.1 (owner j)).val.edges}
    let L := vacuumSelectedLinesFibreEquiv D T hT P hi hsmall e a owner ha hs tree htree left
    ∀ f : I → ℂ, Summable (fun i => ‖f i‖) →
      Summable (fun η => ‖f (L η)‖) ∧ HasSum (f ∘ L) (∑' i, f i) := by
  intro Γ Fib I L f hf
  exact ⟨L.summable_iff.mpr hf, L.hasSum_iff.mpr hf.of_norm.hasSum⟩

end TiltedIsing.Impl.RG.Packet3

