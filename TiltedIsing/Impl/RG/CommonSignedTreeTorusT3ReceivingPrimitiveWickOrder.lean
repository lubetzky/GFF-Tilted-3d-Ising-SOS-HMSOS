-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularWords
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3DeletionChannel
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedInsertion
import TiltedIsing.Impl.RG.TorusFirstStepImageExteriorOrdering
import Mathlib.Tactic

/-! # The Wick sign of the original lifted UV word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

private theorem wickSign_eq_of_freeInsertion
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (a b : GaussianOccurrenceFamily V (q + q + n)) :
    let N := q + q + n
    let slot : Fin N → Fin (2 * N) := Fin.castLE (by omega)
    let v (i : Fin N) : GeneratorSpace N := Pi.single (slot i) 1
    (∀ i, a.insertion v i = b.insertion v i) → a.wickSign = b.wickSign := by
  classical
  intro N slot v hv
  let U := Finset.univ.image slot
  let z := ExteriorAlgebra.ιMulti ℂ N v
  let c := (monomialBasis N).coord U z
  have hc : c ≠ 0 := by
    have h := torusFirstStep_imageOrderedExteriorSign slot
      (Fin.castLE_injective (by omega)) 1
    change c * c = (Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) : ℂ) at h
    intro hz
    simp [hz] at h
  have hWord := congrArg (fun f : V → Grassmann.Algebra N =>
    (((Finset.univ.sort (· ≤ ·)).map f).prod)) (funext hv)
  rw [a.product, b.product] at hWord
  have ht := congrArg ((monomialBasis N).coord U) hWord
  simp only [map_smul, smul_eq_mul] at ht
  unfold GaussianOccurrenceFamily.wickSign
  rw [mul_right_cancel₀ hc ht]

/-- Selecting and ordering the integrated and emitted slots of the
original lifted tuple gives the Wick sign in that slot order. The
quotient and original plane vertices may list their edge pairs in
different orders. The proof uses distinct free generators indexed by
the original occurrences, including the owner of each occurrence. -/
theorem physicalT3_regularPrimitive_wickSign_of_lift
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (Q : Fin k → TorusFirstTreesInput T J) (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hp : ∀ v, (Q v).map id Subtype.val = (P v).project T (hi v)) :
    let W := physicalTorusOuterWords Q
    let A := vacuumBarePlanarWords P
    let w := firstTreeInputWordFamily W
    let a := firstTreeInputWordFamily A
    let lw := firstTreeInputSlotLabel W
    let la := firstTreeInputSlotLabel A
    ∃ F : Fin (Fintype.card (FirstTreeInputSlot W)) ≃ Fin (Fintype.card (FirstTreeInputSlot A)),
      (∀ i, a.owner (F i) = w.owner i ∧
        (torusFirstStepImageTorusLabel T ∘ quotientHex (rgPeriodLattice T.basis)) (la (F i)) = lw i) ∧
      ∀ {q n : ℕ}
        (enumN : Fin (q + q + n) ≃ Fin (Fintype.card (FirstTreeInputSlot W)))
        (enumP : Fin (q + q + n) ≃ Fin (Fintype.card (FirstTreeInputSlot A))),
        let e : Equiv.Perm (Fin (q + q + n)) := enumN.trans (F.trans enumP.symm)
        (firstTreeOccurrenceRelabel w enumN).wickSign =
          (e.sign : ℂ) * (firstTreeOccurrenceRelabel a enumP).wickSign := by
  classical
  intro W A w a lw la
  obtain ⟨F, hF⟩ := vacuumPlanar_regularProjection_occurrenceEquiv Q P hi hp
  refine ⟨F, hF, ?_⟩
  intro q n enumN enumP e
  let N := q + q + n
  let slot : Fin N → Fin (2 * N) := Fin.castLE (by omega)
  let v (i : Fin N) : GeneratorSpace N := Pi.single (slot i) 1
  let z := la ∘ F
  let I := Fin (Fintype.card (FirstTreeInputSlot A))
  let f (i : I) := v ((enumN.trans F).symm i)
  let lift (b : Fin k) (s : HexVertex) :=
    ∑ i ∈ (Finset.univ : Finset I).filter (fun i => (a.owner i, la i) = (b, s)), f i
  have hlift (i : I) : lift (a.owner i) (la i) = f i := by
    apply Finset.sum_eq_single_of_mem i (by simp)
    intro j hj hne
    exact (hne (firstTreeInputWordFamily_position_injective A (vacuumPlanar_bareWords_nodup P)
      (Finset.mem_filter.mp hj).2)).elim
  have hz (i : Fin (Fintype.card (FirstTreeInputSlot W))) :
      z i ∈ (P (w.owner i)).support := by
    have h := List.get_mem (A (a.owner (F i))) (firstTreeInputSlotEnum A (F i)).2
    change z i ∈ A (a.owner (F i)) at h
    rw [(hF i).1] at h
    exact (vacuumPlanar_bareWords_mem_iff_support P _ _).mp h
  have hleft (i : Fin (Fintype.card (FirstTreeInputSlot W))) :
      lift (w.owner i) (z i) = v (enumN.symm i) := by
    rw [← (hF i).1]
    change lift (a.owner (F i)) (la (F i)) = _
    rw [hlift]
    simp [f]
  have hright (i : I) : f i = v (e.symm (enumP.symm i)) := by
    simp [f, e]
  let aN := firstTreeOccurrenceRelabel w enumN
  let aP := firstTreeOccurrenceRelabel a enumP
  let aP' := firstTreeOccurrenceRelabel aP e
  have hword (b : Fin k) : aN.insertion v b = aP'.insertion v b := by
    have he := vacuumPlanar_regularProjection_insertion_eq Q P hi hp lift z
      (fun i => ⟨hz i, (hF i).2⟩) b
    have hL : (fun i => lift (firstTreeInputSlotEnum W i).1 (z i)) = v ∘ enumN.symm :=
      funext hleft
    have hR : a.insertion (lift b ∘ la) b = a.insertion f b := by
      unfold GaussianOccurrenceFamily.insertion
      congr 1
      apply List.map_congr_left
      intro i hmem
      change ExteriorAlgebra.ι ℂ (lift b (la i)) = _
      rw [← a.support b i hmem, hlift]
    rw [hL, hR] at he
    have hN : aN.insertion v b = w.insertion (v ∘ enumN.symm) b := by
      simpa only [aN, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
        using firstTreeOccurrenceRelabel_insertion w enumN (v ∘ enumN.symm) b
    have hP : aP'.insertion v b = a.insertion f b := by
      have he' : aP'.insertion v b = aP.insertion (v ∘ e.symm) b := by
        simpa only [aP', Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
          using firstTreeOccurrenceRelabel_insertion aP e (v ∘ e.symm) b
      have hp' := firstTreeOccurrenceRelabel_insertion a enumP f b
      rw [show f ∘ enumP = v ∘ e.symm from funext (fun i => by
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hright (enumP i))] at hp'
      exact he'.trans hp'
    exact hN.trans (he.trans hP.symm)
  change aN.wickSign = (e.sign : ℂ) * aP.wickSign
  rw [wickSign_eq_of_freeInsertion aN aP' hword, physicalT3OccurrenceRelabel_wickSign]

end TiltedIsing.Impl.RG.Packet3
