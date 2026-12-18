-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalColumns
import Mathlib.Tactic

/-! # Reindex the principal receiving columns through the chart image fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The chart coordinate and its period image together enumerate each planar
section point once. -/
@[expose] noncomputable def uvFieldTailImageEquiv {T : RGTorusShape} (S : Finset Pt) :
    (Σ q : Pt ⧸ Γ[T], UVFieldTailImage S q) ≃ S :=
  let e := infraredTorusImageEquiv Γ[T]
  let combine : (Σ q : Pt ⧸ Γ[T], UVFieldTailImage S q) ≃ {p // e p ∈ S} :=
    { toFun := fun u => ⟨(u.1, u.2.val), u.2.property⟩
      invFun := fun p => ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
      left_inv := by rintro ⟨q, ⟨u, h⟩⟩; rfl
      right_inv := by rintro ⟨⟨q, u⟩, h⟩; rfl }
  combine.trans (e.subtypeEquiv (fun _ => Iff.rfl))

/-- Summing the chart label, coordinate and lifted image gives the full jet
column, with the weight on the individual receiving occurrence. -/
theorem uvFieldTailImage_sum_jetColumn {T : RGTorusShape} (S : Finset Pt)
    (weight : JetLeg × S → ℝ) :
    ∑ α : JetLeg, ∑ q : Pt ⧸ Γ[T], ∑ u : UVFieldTailImage S q,
        weight (α, ⟨infraredTorusImageEquiv Γ[T] (q, u.val), u.property⟩) =
      ∑ z : JetLeg × S, weight z := by
  rw [Fintype.sum_prod_type weight]
  apply Finset.sum_congr rfl
  intro α _
  rw [← Fintype.sum_sigma']
  exact (uvFieldTailImageEquiv S).sum_comp (fun z => weight (α, z))

/-- The full ordered receiving sum has one jet sum at the fixed root and
one full jet/image column for every other occurrence. -/
theorem uvFieldTailImage_sum_orderedColumns {T : RGTorusShape} {d : ℕ}
    (S : Finset Pt) (root : JetLeg → ℝ) (column : Fin d → JetLeg × S → ℝ) :
    let f (i : Fin d) (α : JetLeg) (q : Pt ⧸ Γ[T]) :=
      ∑ u : UVFieldTailImage S q,
        column i (α, ⟨infraredTorusImageEquiv Γ[T] (q, u.val), u.property⟩)
    (∑ α : Fin (d+1) → JetLeg, ∑ q : Fin d → Pt ⧸ Γ[T],
      root (α 0) * ∏ i, f i (α i.succ) (q i)) =
        (∑ α : JetLeg, root α) * ∏ i, ∑ z : JetLeg × S, column i z := by
  intro f
  let e := Fin.consEquiv (fun _ : Fin (d+1) => JetLeg)
  rw [← e.sum_comp]
  rw [Fintype.sum_prod_type (fun p : JetLeg × (Fin d → JetLeg) =>
    ∑ q : Fin d → Pt ⧸ Γ[T], root (e p 0) * ∏ i, f i (e p i.succ) (q i))]
  simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
  have hf : (∏ i, ∑ α : JetLeg, ∑ q : Pt ⧸ Γ[T], f i α q) =
      ∏ i, ∑ z : JetLeg × S, column i z :=
    Finset.prod_congr rfl fun i _ => uvFieldTailImage_sum_jetColumn S (column i)
  rw [← hf]
  simp only [Fintype.prod_sum]
  rw [Finset.sum_mul]

end TiltedIsing.Impl.RG.Packet3
