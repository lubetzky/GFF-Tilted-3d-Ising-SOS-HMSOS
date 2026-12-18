-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickRow

import Mathlib.Tactic

/-! # The covariance after all fixed sine displacements in a Wick row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped InnerProductSpace BigOperators

/-- At a displaced endpoint the two branches are the two sine sites.
The unchanged endpoint has only its original site. -/
@[expose] def sineWickSite (axis : Option (Fin 2)) (x : Pt) (plus : Bool) : Pt :=
  axis.elim x (fun a => if plus then x + sineAxis a else x - sineAxis a)

/-- Real weights of the displacement sum. The overall factor
`I` or `-I` belongs to the oriented sine leaf itself. -/
@[expose] noncomputable def sineWickWeight (axis : Option (Fin 2)) (plus : Bool) : ℝ :=
  axis.elim (if plus then 1 else 0) (fun _ => if plus then (2 : ℝ)⁻¹ else -(2 : ℝ)⁻¹)

/-- The independent central differences on the two endpoints preserve a
common Gram representation, with the same positions in all other slots. -/
theorem sineWickPairing_eq_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b : Option (Fin 2)) (U V : Pt → H) (x y : Pt) :
    (∑ i : Bool, ∑ j : Bool, (sineWickWeight a i : ℂ) * (sineWickWeight b j : ℂ) *
      ⟪U (sineWickSite a x i), V (sineWickSite b y j)⟫_ℂ) =
      ⟪a.elim (U x) (fun e => sineCentral e U x), b.elim (V y) (fun e => sineCentral e V y)⟫_ℂ := by
  have hcentral (d : Option (Fin 2)) (F : Pt → H) (z : Pt) :
      (∑ i : Bool, (sineWickWeight d i : ℂ) • F (sineWickSite d z i)) =
        d.elim (F z) (fun e => sineCentral e F z) := by
    cases d <;>
      simp [Fintype.sum_bool, sineWickWeight, sineWickSite, sineCentral, smul_sub,
        ← RCLike.real_smul_eq_coe_smul (K := ℂ), sub_eq_add_neg, neg_smul]
  rw [← hcentral a U x, ← hcentral b V y]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  conv_lhs => rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The simultaneous signed displacement sum is the actual BBF row
with the centered Gram vectors. The occurrence selection and sign are
those of the original history. -/
theorem wickHistory_sum_sineDisplacements
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (a b : Fin q → Option (Fin 2)) (x y : Fin q → Pt) (U V : Fin q → Pt → H) :
    let C (u v : Fin q → Bool) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ⟪U i (sineWickSite (a i) (x i) (u i)),
        V j (sineWickSite (b j) (y j) (v j))⟫_ℂ
    let E : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ⟪(a i).elim (U i (x i)) (fun e => sineCentral e (U i) (x i)),
        (b j).elim (V j (y j)) (fun e => sineCentral e (V j) (y j))⟫_ℂ
    (∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
      ((∏ i, (sineWickWeight (a i) (u i) : ℂ)) * (∏ j, (sineWickWeight (b j) (v j) : ℂ))) *
        renormalizedVertexBBFChannel d (C u v) h.1.val h.2.val) =
      renormalizedVertexBBFChannel d E h.1.val h.2.val := by
  intro C E
  rw [wickHistory_sum_channel d h (fun i u => (sineWickWeight (a i) u : ℂ))
    (fun j v => (sineWickWeight (b j) v : ℂ))
    (fun i j u v => ⟪U i (sineWickSite (a i) (x i) u), V j (sineWickSite (b j) (y j) v)⟫_ℂ)]
  congr 1
  ext i j
  exact sineWickPairing_eq_inner _ _ _ _ _ _

end TiltedIsing.Impl.RG.Packet3
