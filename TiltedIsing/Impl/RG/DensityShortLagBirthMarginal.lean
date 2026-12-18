-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityUnitStepTransport
public import TiltedIsing.Impl.RG.JetKernelLocalWords
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BilinearSector
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Lozenge

private theorem unitBirth_onsite_value (p : Fin 2 → ℝ × ℝ) (e : CoefficientRgEdge)
    (i : Fin 2) (a : Fin 2 → JetLeg) :
    sourceLocal e (fun u v => if u = i ∧ v = i then 1 else 0) 2 a (fun _ => anchor e) =
      (jetLocalQuadratic p i JetMultiIndex.zero 1).value 2 a (fun _ => anchor e) := by
  classical
  rw [jetLocalQuadratic, JetKernel.onsite_value]
  simp only [forall_const, ite_true, one_mul]
  by_cases hj : ∀ l, (a l).2 = JetMultiIndex.zero
  · rw [sourceLocal_onSite e _ a hj, jetWordDelta]
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      fun u v => if a u = jetQuadraticWord i JetMultiIndex.zero v then 1 else 0
    change _ = M.det
    rw [Matrix.det_fin_two M]
    dsimp only [M]
    have hpair (u : Fin 2) : a u = ((a u).1, JetMultiIndex.zero) :=
      Prod.ext rfl (hj u)
    simp only [jetQuadraticWord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hpair 0, hpair 1]
    generalize (a 0).1 = v, (a 1).1 = w
    fin_cases i <;> fin_cases v <;> fin_cases w <;>
      norm_num [jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]
  · rw [item5_sourceLocal_eq_zero_of_unsupported e _ a _ (fun h => hj (congrFun h.1))]
    symm
    by_contra hn
    obtain ⟨π, hπ⟩ := jetWordDelta_nonzero _ _ hn
    apply hj
    intro l
    have h := congrArg Prod.snd (congrFun hπ (π.symm l))
    rw [Function.comp_apply, Equiv.apply_symm_apply] at h
    have hz (k : Fin 2) : (jetQuadraticWord i JetMultiIndex.zero k).2 = JetMultiIndex.zero := by
      fin_cases k <;> rfl
    exact h.trans (hz _)

/-- The translated singleton at a diagonal unit birth sums to the
canonical quadratic kernel at zero source transfer. -/
theorem withUnitSource_birth_hasSum_zeroTransfer {D : KernelChart}
    (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (j : ℕ) (r : Fin 3) (i : Fin 2) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    HasSum (fun t : Pt => (B.withUnitSource j (selectedPatchFourierCoord t, r) i i).sourcePrepared
        j [(selectedPatchFourierCoord t, r)] n a x)
      ((jetLocalQuadratic D.p i JetMultiIndex.zero 1).value n a x) := by
  classical
  have hAnchor (t : Pt) : anchor (selectedPatchFourierCoord t, r) = t :=
    (physicalT2_anchor_coord _).trans (physicalT2_flip_coord t)
  simp_rw [B.withUnitSource_sourcePrepared_birth hz]
  by_cases hn : n = 2
  · subst n
    by_cases hx : ∀ l m, x l = x m
    · have hX : x = fun _ => x 0 := funext fun l => hx l 0
      rw [hX]
      refine (hasSum_ite_eq (x 0) _).congr_fun fun t => ?_
      by_cases ht : x 0 = t
      · subst t
        rw [ite_eq_left rfl]
        simpa only [hAnchor] using
          (unitBirth_onsite_value D.p (selectedPatchFourierCoord (x 0), r) i a)
      · rw [ite_eq_right (Ne.symm ht)]
        exact item5_sourceLocal_eq_zero_of_unsupported _ _ _ _
          (fun h => ht ((congrFun h.2 0).trans (hAnchor t)))
    · have hzero (t : Pt) : sourceLocal (selectedPatchFourierCoord t, r)
          (fun u v => if u = i ∧ v = i then 1 else 0) 2 a x = 0 :=
        item5_sourceLocal_eq_zero_of_unsupported _ _ _ _ (fun h => hx (fun l m =>
          (congrFun h.2 l).trans (congrFun h.2 m).symm))
      simp only [hzero, jetLocalQuadratic, JetKernel.onsite_value, ite_eq_right hx]
      exact hasSum_zero
  · simp only [sourceLocal, liftBilinear, sourceRGRawSector, dite_eq_right hn,
      jetLocalQuadratic, JetKernel.onsite]
    exact hasSum_zero

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
