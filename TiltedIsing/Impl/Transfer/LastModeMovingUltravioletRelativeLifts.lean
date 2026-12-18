-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumePeriodization
import TiltedIsing.Impl.RG.InfraredTorusTwistedFourier
import Mathlib.Tactic

/-! # Output lifts based at a varying first site -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- The free lifts of the nonfirst physical sites are in bijection with
the lifts of their relative quotient coordinates. The shift on each
period component is the one determined by the existing representatives
of the absolute sites (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def lastModeUltravioletRelativeOutputLifts
    (Γ : AddSubgroup HexCoord) {e : ℕ} (p : HexCoord ⧸ Γ) (q : Fin e → HexCoord ⧸ Γ) :
    {δ : Fin (e + 1) → Γ // δ 0 = 0} ≃ (Fin e → Γ) :=
  let offset i := ((infraredTorusImageEquiv Γ).symm
    (infraredTorusImageEquiv Γ (q i, 0) - infraredTorusImageEquiv Γ (p, 0))).2
  { toFun := fun δ i => offset i + δ.val i.succ
    invFun := fun ζ => ⟨Fin.cons (α := fun _ => Γ) 0 (fun i => ζ i - offset i), Fin.cons_zero _ _⟩
    left_inv := by
      intro δ
      apply Subtype.ext
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact δ.property.symm
      · simp only [Fin.cons_succ, add_sub_cancel_left]
    right_inv := by
      intro ζ
      funext i
      change offset i + Fin.cons (α := fun _ => Γ) 0 (fun j => ζ j - offset j) i.succ = ζ i
      rw [Fin.cons_succ]
      abel }

/-- Subtracting the first site's actual lift from the complete lifted
word gives precisely the relative row used by the planar image sum.
The bijection preserves the order of the external slots, including
the distinguished first slot (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultraviolet_pinnedOutputLift_eq_relativeImage
    (Γ : AddSubgroup HexCoord) {e : ℕ} (p : HexCoord ⧸ Γ) (q : Fin e → HexCoord ⧸ Γ)
    (δ : {δ : Fin (e + 1) → Γ // δ 0 = 0}) :
    let x i := infraredTorusImageEquiv Γ (Fin.cons (α := fun _ => HexCoord ⧸ Γ) p q i, 0)
    (fun i => x i + (δ.val i).val - x 0) =
      Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv Γ (Fin e)
          (fun i => q i - p, lastModeUltravioletRelativeOutputLifts Γ p q δ)) := by
  intro x
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [δ.property, ZeroMemClass.coe_zero, add_zero, sub_self, Fin.cons_zero]
  · let b := infraredTorusImageEquiv Γ (q i, 0) - infraredTorusImageEquiv Γ (p, 0)
    let z := (infraredTorusImageEquiv Γ).symm b
    have hz : infraredTorusImageEquiv Γ z = b := (infraredTorusImageEquiv Γ).apply_symm_apply b
    have hq : z.1 = q i - p := by
      calc
        z.1 = (↑(infraredTorusImageEquiv Γ z) : HexCoord ⧸ Γ) :=
          (infraredTorusImageEquiv_quotient Γ z.1 z.2).symm
        _ = q i - p := by
          rw [hz]
          unfold b
          rw [QuotientAddGroup.mk_sub, infraredTorusImageEquiv_quotient, infraredTorusImageEquiv_quotient]
    rw [Fin.cons_succ]
    change infraredTorusImageEquiv Γ (q i, 0) + (δ.val i.succ).val -
      infraredTorusImageEquiv Γ (p, 0) = infraredTorusImageEquiv Γ (q i - p, z.2 + δ.val i.succ)
    rw [← hq, infraredTorusImageEquiv_add Γ z.1 (z.2 + δ.val i.succ)]
    change _ = infraredTorusImageEquiv Γ (z.1, 0) + (z.2.val + (δ.val i.succ).val)
    rw [← add_assoc, ← infraredTorusImageEquiv_add Γ z.1 z.2]
    change _ = infraredTorusImageEquiv Γ z + _
    rw [hz]
    unfold b
    abel

end TiltedIsing.Impl.Transfer
