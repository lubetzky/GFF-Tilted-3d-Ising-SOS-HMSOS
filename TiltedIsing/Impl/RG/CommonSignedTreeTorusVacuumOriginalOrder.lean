-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumAllocatedOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleFubini
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularPrincipal
import Mathlib.Tactic

/-! # Split of the original signed vacuum rows by the first exceptional endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped Classical

/-- The original torus tuple carries every assigned source label.
The condition includes the free endpoint with no assigned source. -/
abbrev VacuumTorusAllocationIncident
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} {k m : ℕ}
    (e : Fin m → E) (owner : Fin m → Fin k)
    (p : Fin k → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))) :=
  (∀ j, rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val) ∈
      torusFirstTreesInputSourceEdges (p (owner j))) ∧
    ∀ v, torusFirstTreesPureSource (p v) → ∃ j, owner j = v

/-- Exceptional physical tuples carry the earliest large interaction
endpoint in the original order. Source edges keep their distinct tag. -/
abbrev VacuumFirstExceptionalEndpoint
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T J) :=
  {v : Fin k //
    (∃ Q : RGTorusPattern T, p v = .inl Q ∧
      min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) ≤ rgTorusPatternSize Q) ∧
    ∀ w : Fin k, w < v → ∀ Q : RGTorusPattern T, p w = .inl Q →
      (rgTorusPatternSize Q : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)}

/-- The first exceptional endpoint is a unique index on the original
torus tuple. This is a deterministic mark for the endpoint tail. -/
theorem vacuumFirstExceptionalEndpoint_nonempty_unique
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T J) (hp : ¬ VacuumRegularInputs D p) :
    Nonempty (VacuumFirstExceptionalEndpoint D p) ∧ Subsingleton (VacuumFirstExceptionalEndpoint D p) := by
  let small (w : Fin k) := ∀ Q : RGTorusPattern T, p w = .inl Q →
    (rgTorusPatternSize Q : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)
  let large := (Finset.univ : Finset (Fin k)).filter fun w => ¬ small w
  have hlarge : large.Nonempty := by
    obtain ⟨j,hj⟩ := not_forall.mp hp
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let v := large.min' hlarge
  have hv := (Finset.mem_filter.mp (large.min'_mem hlarge)).2
  have hsmall (w : Fin k) (hw : w < v) : small w := by
    by_contra h
    exact (not_lt_of_ge (large.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) hw
  have hmark : ∃ Q : RGTorusPattern T, p v = .inl Q ∧
      min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) ≤ rgTorusPatternSize Q := by
    obtain ⟨Q,hQ⟩ := not_forall.mp hv
    exact ⟨Q, (not_imp.mp hQ).1, le_of_not_gt (not_imp.mp hQ).2⟩
  refine ⟨⟨⟨v,hmark,hsmall⟩⟩,⟨fun a b => Subtype.ext (le_antisymm ?_ ?_)⟩⟩
  · obtain ⟨Q,hQ,hr⟩ := b.property.1
    exact le_of_not_gt (fun h => (not_lt_of_ge hr) (a.property.2 b.val h Q hQ))
  · obtain ⟨Q,hQ,hr⟩ := a.property.1
    exact le_of_not_gt (fun h => (not_lt_of_ge hr) (b.property.2 a.val h Q hQ))

/-- Dropping an allocation outside the incidence carrier is exact on
the actual sourced torus polynomial, even if several labels project to
the same torus edge. -/
theorem physicalVacuumAllocatedAmplitudes_eq_zero_of_not_incident
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin m → E) (owner : Fin m → Fin k)
    (p : Fin k → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    (hp : ¬ VacuumTorusAllocationIncident e owner p) :
    let a v (X : CoefficientRgFiniteSource E) :=
      physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X) (p v)
    let direction (j : Fin m) : CoefficientRgFiniteSource E := Pi.single (e j) 1
    (∏ v, sourceDirectionalDerivative (sourceAllocatedDirections owner direction v) (a v) 0) = 0 := by
  intro a direction
  by_contra hn
  apply hp
  let vs (v : Fin k) := sourceAllocatedDirections owner e v
  have hDer (v : Fin k) :
      sourceDirectionalDerivative ((vs v).map (fun b : E => Pi.single b 1)) (a v) 0 ≠ 0 := by
    rw [allocatedDirections_map owner e (fun b : E => Pi.single b 1)]
    exact fun h => hn (Finset.prod_eq_zero (Finset.mem_univ v) h)
  constructor
  · intro j
    let v := owner j
    have hd := hDer v
    rw [physicalTorusOuterAmplitude_directional_eq_incidence D β ξ hT cut y (p v) (vs v)] at hd
    by_contra hj
    apply hd
    have hmem : e j ∈ vs v := by
      apply List.mem_filterMap.mpr
      exact ⟨(owner j,e j),List.mem_ofFn.mpr ⟨j,rfl⟩,by simp [v]⟩
    have hz : ((vs v).map (fun b : E => if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge b.val) ∈
        torusFirstTreesInputSourceEdges (p v) then (1 : ℂ) else 0)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨e j,hmem,ite_eq_right hj⟩)
    split_ifs <;> simp [hz]
  · intro v hv
    by_contra h
    have hv' : ∀ j, owner j ≠ v := not_exists.mp h
    have hnil : vs v = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      obtain ⟨z,hz,hb⟩ := List.mem_filterMap.mp hb
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      simp [hv' j] at hb
    have hd := hDer v
    rw [physicalTorusOuterAmplitude_directional_eq_incidence D β ξ hT cut y (p v) (vs v)] at hd
    simp [hv,hnil] at hd

private theorem sum_regular_add_firstExceptional
    {A C Mark : Type*} [Fintype A] [Fintype C]
    (incident : A → Prop) (regular : Prop) (row : A → C → ℂ)
    (hZero : ∀ a, ¬ incident a → ∀ c, row a c = 0)
    (hMark : ¬ regular → Nonempty Mark ∧ Subsingleton Mark) :
    (∑ a, ∑ c, row a c) =
      (∑ a, @ite ℂ (incident a ∧ regular) (Classical.propDecidable _) (∑ c, row a c) 0) +
      (∑ a, @ite ℂ (incident a ∧ ¬ regular) (Classical.propDecidable _)
        (∑' _ : Mark, ∑ c, row a c) 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hi : incident a
  · by_cases hr : regular
    · rw [ite_eq_left ⟨hi,hr⟩, ite_eq_right (fun h => h.2 hr), add_zero]
    · rw [ite_eq_right (fun h => hr h.2), ite_eq_left ⟨hi,hr⟩, zero_add]
      obtain ⟨⟨mark⟩, hu⟩ := hMark hr
      letI : Unique Mark := ⟨⟨mark⟩,fun b => hu.elim b mark⟩
      letI : Fintype Mark := Fintype.ofSubsingleton mark
      rw [tsum_fintype, Finset.univ_unique (α := Mark), Finset.sum_singleton]
  · rw [ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hi h.1), add_zero]
    exact Finset.sum_eq_zero (fun c _ => hZero a hi c)

/-- The signed coefficient at a single source allocation and a single
changed covariance entry of an original physical vacuum history. -/
@[expose] noncomputable def physicalVacuumAllocatedChange
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Fin 2 → Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin m → E)
    (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k 0)
    (owner : Fin m → Fin k) (c : PhysicalVacuumCovarianceChange i) : ℂ :=
  (m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ *
    physicalVacuumChangedContraction (C 1) (C 0) i c *
    ∏ v, sourceDirectionalDerivative
      (sourceAllocatedDirections owner (fun l => Pi.single (e l) 1) v)
      (fun A => physicalTorusOuterAmplitude D β ξ hT cut y
        (torusFirstStepProjectSources T E A) (i.1 v)) 0

/-- Split the actual torus vacuum order into incident regular histories
and histories with their first exceptional endpoint marked. The two
source and connected factorials are part of each signed change. -/
theorem physicalTorusNativeVacuumOrder_readout_eq_incidentChanges
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → E) (k : ℕ) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out
    let row := physicalVacuumAllocatedChange D β ξ hT cut G.twist C e (k := k+1)
    coefficientRgSourceTaylorReadout (fun A =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out A 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out A 0 (k+1)) e =
      (∑ i : PhysicalTorusOuterHistory J (k+1) 0, ∑ owner : Fin m → Fin (k+1),
        @ite ℂ (VacuumTorusAllocationIncident e owner i.1 ∧ VacuumRegularInputs D i.1)
          (Classical.propDecidable _) (∑ c, row i owner c) 0) +
      (∑ i : PhysicalTorusOuterHistory J (k+1) 0, ∑ owner : Fin m → Fin (k+1),
        @ite ℂ (VacuumTorusAllocationIncident e owner i.1 ∧ ¬ VacuumRegularInputs D i.1)
          (Classical.propDecidable _) (∑' _mark : VacuumFirstExceptionalEndpoint D i.1, ∑ c, row i owner c) 0) := by
  intro J C row
  have he : coefficientRgSourceTaylorReadout (fun A =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out A 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out A 0 (k+1)) e =
      ∑ i : PhysicalTorusOuterHistory J (k+1) 0, ∑ owner, ∑ c, row i owner c :=
    physicalTorusNativeVacuumOrder_readout_eq_allocatedChanges D β ξ hT G S O cut r out e k
  refine he.trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply sum_regular_add_firstExceptional (Mark := VacuumFirstExceptionalEndpoint D i.1)
  · intro owner hi c
    have h := physicalVacuumAllocatedAmplitudes_eq_zero_of_not_incident D β ξ hT cut G.twist
      e owner i.1 hi
    unfold row physicalVacuumAllocatedChange
    rw [h,mul_zero]
  · exact vacuumFirstExceptionalEndpoint_nonempty_unique D i.1

end TiltedIsing.Impl.RG.Packet3

