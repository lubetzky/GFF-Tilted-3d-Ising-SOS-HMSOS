-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFirstHigherTest
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation

/-! # Absolute anchor exchange for ordered Route B field roots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The translation character holds at each signed field root, including
each branching root with its original labelled source allocation. -/
theorem PhysicalT2SourceCovariant.orderedFieldRoot {p : Fin 2 → ℝ × ℝ}
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    (g : JetKernelOneStepPairingData p) (l : SourceWord) (t : Pt) (i : OrderedFieldRoot) :
    SourceRGRawTranslates p t (Packet3.orderedFieldRoot g U (l.map (physicalT2ShiftEdge t)) i)
      (Packet3.orderedFieldRoot g U l i) := by
  intro n a x
  rcases i with _ | d | ⟨k, d⟩
  · exact hU t l n a x
  · exact sourceRGRawColorContraction_translate g t d.datum (fun _ => hU t l) n a x
  · simp only [Packet3.orderedFieldRoot, allocate_map]
    unfold allocate
    simp_rw [Function.comp_apply, sourceRGRawColorContraction_translate g t d
      (fun j => hU t (subword l _ j)) n a x]
    simp only [Finset.sum_mul, mul_assoc]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Summing a common translation of an ordered word against an absolute
profile preserves the joint mass over field positions and roots.
The signed field smearing can then be exchanged with the root series. -/
theorem packet8RouteB_orderedField_smear_roots {p : Fin 2 → ℝ × ℝ}
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    (g : JetKernelOneStepPairingData p) (l : SourceWord)
    (A : Pt → ℂ) (hA : Summable fun t => ‖A t‖)
    {n : ℕ} (a : Fin n → JetLeg)
    (hRoot : Summable fun q : OrderedFieldRoot × (Fin n → Pt) =>
      ‖orderedFieldRoot g U l q.1 n a q.2‖) :
    Summable (fun q : Pt × (OrderedFieldRoot × (Fin n → Pt)) =>
      ‖A q.1 * orderedFieldRoot g U (l.map (physicalT2ShiftEdge q.1)) q.2.1 n a q.2.2‖) ∧
    ∀ x : Fin n → Pt,
      (∑' t, A t * orderedField g U (l.map (physicalT2ShiftEdge t)) n a x) =
        ∑' i, ∑' t, A t * orderedFieldRoot g U (l.map (physicalT2ShiftEdge t)) i n a x := by
  let E : Pt × (OrderedFieldRoot × (Fin n → Pt)) ≃
      Pt × (OrderedFieldRoot × (Fin n → Pt)) :=
    { toFun := fun q => (q.1, q.2.1, fun j => q.2.2 j - q.1)
      invFun := fun q => (q.1, q.2.1, fun j => q.2.2 j + q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  let m (q : OrderedFieldRoot × (Fin n → Pt)) := ‖orderedFieldRoot g U l q.1 n a q.2‖
  have hm : Summable (fun q : Pt × (OrderedFieldRoot × (Fin n → Pt)) => ‖A q.1‖ * m q.2) := by
    apply (summable_prod_of_nonneg (fun q => mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    refine ⟨fun t => hRoot.mul_left ‖A t‖, ?_⟩
    simpa only [tsum_mul_left] using hA.mul_right (∑' q, m q)
  have hJoint : Summable (fun q : Pt × (OrderedFieldRoot × (Fin n → Pt)) =>
      ‖A q.1 * orderedFieldRoot g U (l.map (physicalT2ShiftEdge q.1)) q.2.1 n a q.2.2‖) := by
    refine (hm.comp_injective E.injective).congr ?_
    intro q
    have h := hU.orderedFieldRoot g l q.1 q.2.1 n a (fun j => q.2.2 j - q.1)
    simp only [sub_add_cancel] at h
    simp only [Function.comp_apply, E, Equiv.coe_fn_mk, m, norm_mul, h, renormalizedLatticeCharacter_norm, mul_one]
  refine ⟨hJoint, fun x => ?_⟩
  let f (z : Pt × OrderedFieldRoot) :=
    A z.1 * orderedFieldRoot g U (l.map (physicalT2ShiftEdge z.1)) z.2 n a x
  let pack (z : Pt × OrderedFieldRoot) : Pt × (OrderedFieldRoot × (Fin n → Pt)) :=
    (z.1, z.2, x)
  have hPack : Function.Injective pack := by
    intro z v h
    exact Prod.ext (congrArg (fun t => t.1) h) (congrArg (fun t => t.2.1) h)
  have hf : Summable f := (hJoint.comp_injective hPack).of_norm
  have hRow (t : Pt) : Summable (fun i =>
      ‖orderedFieldRoot g U (l.map (physicalT2ShiftEdge t)) i n a x‖) := by
    have h := hRoot.prod_symm.prod_factor (fun j => x j - t)
    refine h.congr ?_
    intro i
    rw [show orderedFieldRoot g U (l.map (physicalT2ShiftEdge t)) i n a x =
        orderedFieldRoot g U l i n a (fun j => x j - t) *
          renormalizedLatticeCharacter (jetWordMomentum p a) t from by
      simpa only [sub_add_cancel] using hU.orderedFieldRoot g l t i n a (fun j => x j - t)]
    simp only [norm_mul, renormalizedLatticeCharacter_norm, mul_one, Prod.swap]
  calc
    _ = ∑' t, ∑' i, f (t, i) := by
      apply tsum_congr
      intro t
      rw [orderedField_eq_tsum_roots_of_summable _ _ _ _ _ _ (hRow t)]
      exact tsum_mul_left.symm
    _ = ∑' z, f z := hf.tsum_prod.symm
    _ = ∑' i, ∑' t, f (t, i) := by
      rw [← (Equiv.prodComm OrderedFieldRoot Pt).tsum_eq f]
      exact hf.prod_symm.tsum_prod

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
