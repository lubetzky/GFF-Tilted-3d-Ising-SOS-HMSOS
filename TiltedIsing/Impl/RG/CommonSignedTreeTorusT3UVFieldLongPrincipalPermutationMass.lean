-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalHistoryColumns
import Mathlib.Tactic

/-! # Cancellation of the principal chart factorial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- One maximal pinned slot bounds all orderings of a kept history. The chart
factorial cancels their count and the other slots retain their full jet/image masses. -/
theorem uvLongPrincipal_historyAlternation_le_of_receivingMass
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k n : ℕ} (j : UVSmallTupleCarrier F T k) (hdeg : j.2.val.degree = n+2)
    (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    {a s M : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hM : 0 ≤ M) :
    let h := uvSmallTupleToField j
    let v p (z : JetLeg × S) := ‖receive p z‖ * s ^ z.1.2.order *
      Real.exp (a * Real.sqrt (s * uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p z.2.val))
    let p i := physicalT3OuterEmittingLabel h.val i
    let L (slot : Fin (n+2)) := j.2.val.regularLength F hT j.1 +
      uvSectionEmitterDistance T 0 (j.2.val.emitter (uvSlotOfDegree n slot j)).2 + 1
    let B := ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖
    let pin (slot : Fin (n+2)) :=
      ∑ α : JetLeg, v (p ((finCongr hdeg).symm slot)) (α, ⟨0, hRoot⟩)
    (∀ e, ∑ z, v e z ≤ M) →
    ∃ slot : Fin (n+2),
      (∑ σ : Equiv.Perm (Fin (n+2)),
        if uvFieldLongPrincipalCut T (uvSectionFieldLength F hT 0 σ h) then
          ∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[T],
            ∑ u : (∀ i, UVFieldTailImage S (q i)),
              let x := @Fin.cons (n+1) (fun _ => JetLeg × S) (α 0, ⟨0, hRoot⟩)
                (fun i => (α i.succ, ⟨infraredTorusImageEquiv Γ[T] (q i,(u i).val),(u i).property⟩))
              s ^ jetWordOrder α * ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h (x ∘ σ)‖
        else 0) / (n+2).factorial ≤
      Real.exp (-a * Real.sqrt (s * (vacuumTreeSystole T / 4))) * B *
        (Real.exp (a * Real.sqrt (s * L slot)) * pin slot) * M ^ (n+1) := by
  intro h v p L B pin hRow
  let price (slot : Fin (n+2)) := Real.exp (a * Real.sqrt (s * L slot)) * pin slot
  obtain ⟨slot, _, hslot⟩ := Finset.exists_max_image Finset.univ price ⟨0, Finset.mem_univ _⟩
  refine ⟨slot, ?_⟩
  have hpin (i : Fin (n+2)) : 0 ≤ pin i :=
    Finset.sum_nonneg fun _ _ => by dsimp only [v]; positivity
  let decay := Real.exp (-a * Real.sqrt (s * (vacuumTreeSystole T / 4)))
  let cap := decay * B * price slot * M ^ (n+1)
  have hcap : 0 ≤ cap := by
    dsimp only [cap, decay, B, price]
    positivity [hpin slot]
  change _ / (n+2).factorial ≤ cap
  have hf : (0 : ℝ) < (n+2).factorial := by positivity
  apply (div_le_iff₀ hf).2
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin (n+2)), cap := by
      refine Finset.sum_le_sum fun σ _ => ?_
      split
      · rename_i hcut
        let π := (finCongr hdeg).trans σ
        have hb := uvLongPrincipal_historyChartSum_le_of_sectionCut β ξ hT cut y C j hdeg σ
          hcut S hRoot receive ha hs
        have ht : ∏ i : Fin (n+1), ∑ z, v (p (π.symm i.succ)) z ≤ M^(n+1) := by
          rw [← Fin.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by
            dsimp only [v]; positivity) (fun _ _ => hRow _)
        have hb' : _ ≤ (decay * Real.exp (a * Real.sqrt (s * L (σ.symm 0))) * B) *
            (pin (σ.symm 0) * ∏ i : Fin (n+1), ∑ z, v (p (π.symm i.succ)) z) := hb
        refine hb'.trans ?_
        have he : 0 ≤ decay * Real.exp (a * Real.sqrt (s * L (σ.symm 0))) * B := by
          dsimp only [decay, B]
          positivity
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (hpin _)) he).trans ?_
        have hDB : 0 ≤ decay * B := mul_nonneg (Real.exp_nonneg _) (show 0 ≤ B from norm_nonneg _)
        have hm : decay * B * price (σ.symm 0) ≤ decay * B * price slot :=
          mul_le_mul_of_nonneg_left (hslot _ (Finset.mem_univ (σ.symm 0))) hDB
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (pow_nonneg hM _))
        dsimp only [decay, price]
        exact le_of_eq (by ring)
      · exact hcap
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      ring

end TiltedIsing.Impl.RG.Packet3
