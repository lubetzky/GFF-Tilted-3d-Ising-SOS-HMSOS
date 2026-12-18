-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalColumns
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionConsumerLength

/-! # The physical section cut for the ordered principal histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The literal physical section cut pays the extended history length with the emitter in
the slot sent to receiver zero. This comparison applies to every ordered receiving word. -/
theorem uvFieldLongPrincipal_sectionCut_le_of_smallTuple
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ F.tori) (root : HexCoord)
    {k n : ℕ} (σ : Equiv.Perm (Fin (n+2)))
    (j : UVSmallTupleCarrier F T k) (hdeg : j.2.val.degree = n+2)
    (hcut : uvFieldLongPrincipalCut T
      (uvSectionFieldLength F hT root σ (uvSmallTupleToField j)) = true)
    (owner : X[T] → HexCoord) (x : Fin (j.2.val.degree) → Pt) :
    vacuumTreeSystole T / 4 ≤
      j.2.val.regularLength F hT j.1 +
        uvSectionEmitterDistance T root
          (j.2.val.emitter (uvSlotOfDegree n (σ.symm 0) j)).2 + 1 +
        ∑ i : Fin j.2.val.degree,
          uvFieldPrincipalOutgoingLength owner
            (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val i) (x i) := by
  unfold uvFieldLongPrincipalCut at hcut
  rw [uvSectionFieldLength_eq_consumerCarrierLength_of_pin hT root (σ.symm 0) σ j hdeg
    (σ.apply_symm_apply 0)] at hcut
  have hlength := (uvSectionConsumerCarrierLength_cut_iff hT root (σ.symm 0) _ j).mp hcut
  refine hlength.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_))
  unfold uvFieldPrincipalOutgoingLength
  exact firstIntegrationLatticeLength_nonneg _

/-- The physical cut gives a weighted receiving-column product for an ordered
principal row. The image sum leaves receiver zero fixed, with the other
occurrences summed independently, including repeated positions. -/
theorem uvFieldPrincipalHistoryRow_tailImageMass_le_of_sectionCut
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k n : ℕ} (j : UVSmallTupleCarrier F T k) (hdeg : j.2.val.degree = n+2)
    (σ : Equiv.Perm (Fin (n+2)))
    (hcut : uvFieldLongPrincipalCut T
      (uvSectionFieldLength F hT 0 σ (uvSmallTupleToField j)) = true)
    (S : Finset Pt) (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    (I : Fin (n+1) → Type) [∀ i, Fintype (I i)] (root : JetLeg × S)
    (point : ∀ i, I i → JetLeg × S) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    let h := uvSmallTupleToField j
    let L := j.2.val.regularLength F hT j.1 +
        uvSectionEmitterDistance T 0 (j.2.val.emitter (uvSlotOfDegree n (σ.symm 0) j)).2 + 1
    let π := (finCongr hdeg).trans σ
    let x (u : ∀ i, I i) := @Fin.cons (n+1) (fun _ => JetLeg × S) root (fun i => point i (u i))
    let p i := physicalT3OuterEmittingLabel h.val i
    let v i (z : JetLeg × S) := ‖receive (p i) z‖ *
      Real.exp (a * Real.sqrt (s * uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) (p i) z.2.val))
    (∑ u, ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h (x u ∘ σ)‖) ≤
      ((Real.exp (-a * Real.sqrt (s * (vacuumTreeSystole T / 4))) * Real.exp (a * Real.sqrt (s * L))) *
        ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖) *
      (v (π.symm 0) root * ∏ i, ∑ u : I i, v (π.symm i.succ) (point i u)) := by
  intro h L π x p v
  have hL : 0 ≤ L := by
    dsimp only [L]
    have hreg := uvNativeTuple_regularLength_nonneg F hT j.1 j.2.val
    have he : 0 ≤ uvSectionEmitterDistance T 0
        (j.2.val.emitter (uvSlotOfDegree n (σ.symm 0) j)).2 := momentumNorm_nonneg _
    linarith
  have e : n+2 = physicalT3OuterEmittedDegree h.val :=
    hdeg.symm.trans (uvSmallTupleToField_degree j).symm
  refine uvFieldPrincipalHistoryRow_tailImageMass_le_of_extendedCut F β ξ hT cut y C h e S
    receive I root point σ (uvSectionOwners T 0) ha hs hL (R := vacuumTreeSystole T / 4) ?_
  intro u
  exact uvFieldLongPrincipal_sectionCut_le_of_smallTuple hT 0 σ j hdeg hcut
    (uvSectionOwners T 0) (fun i => (x u (π i)).2.val)

end TiltedIsing.Impl.RG.Packet3
