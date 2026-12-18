-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSectionCut
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalImageSum
import Mathlib.Tactic

/-! # The full principal chart sum at one kept history and ordering -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

private theorem uvPrincipal_norm_prod_scaled {d l : ℕ} (π : Fin l ≃ Fin d)
    (B : ℂ) (f : Fin l → ℂ) (ord : Fin d → ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖B * ∏ j : Fin l, f j * (s : ℂ) ^ ord (π j)‖ =
      s ^ (∑ i, ord i) * ‖B * ∏ j, f j‖ := by
  have hp : (∏ j, s ^ ord (π j)) = s ^ (∑ i, ord i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Equiv.prod_comp π (fun i => s ^ ord i)
  simp only [norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    Finset.prod_mul_distrib, hp]
  ac_rfl

/-- Attach the chart's derivative factor to each receiving occurrence. -/
private theorem uvPrincipal_norm_jetWeighted
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (e : d = physicalT3OuterEmittedDegree h.val)
    (S : Finset Pt) (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    (x : Fin d → JetLeg × S) (σ : Equiv.Perm (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C
        (fun p z => receive p z * (s : ℂ) ^ z.1.2.order) h (x ∘ σ)‖ =
      s ^ jetWordOrder (fun i => (x i).1) *
        ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h (x ∘ σ)‖ := by
  let l := physicalT3OuterEmittedDegree h.val
  let π : Fin l ≃ Fin d := (finCongr e.symm).trans σ
  let B := physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
    (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
  let f (j : Fin l) := receive (physicalT3OuterEmittingLabel h.val j) (x (π j))
  have hp := uvPrincipal_norm_prod_scaled π B f (fun i => (x i).1.2.order) hs
  simpa only [B, f, π, uvFieldPrincipalHistoryRow, dite_eq_left e, jetWordOrder, Equiv.trans_apply,
    finCongr_apply, Function.comp_apply] using hp

/-- Sum the actual principal image row over every jet label and chart position
at matching degree. The pinned slot is the one sent to chart position zero. -/
theorem uvLongPrincipal_historyChartSum_le_of_sectionCut
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k n : ℕ} (j : UVSmallTupleCarrier F T k) (hdeg : j.2.val.degree = n+2)
    (σ : Equiv.Perm (Fin (n+2)))
    (hcut : uvFieldLongPrincipalCut T
      (uvSectionFieldLength F hT 0 σ (uvSmallTupleToField j)) = true)
    (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    let h := uvSmallTupleToField j
    let L := j.2.val.regularLength F hT j.1 +
        uvSectionEmitterDistance T 0 (j.2.val.emitter (uvSlotOfDegree n (σ.symm 0) j)).2 + 1
    let π := (finCongr hdeg).trans σ
    let p i := physicalT3OuterEmittingLabel h.val i
    let v i (z : JetLeg × S) := ‖receive (p i) z‖ * s ^ z.1.2.order *
      Real.exp (a * Real.sqrt (s * uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) (p i) z.2.val))
    (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[T],
      ∑ u : (∀ i, UVFieldTailImage S (q i)),
        let x := @Fin.cons (n+1) (fun _ => JetLeg × S) (α 0, ⟨0, hRoot⟩)
          (fun i => (α i.succ, ⟨infraredTorusImageEquiv Γ[T] (q i,(u i).val),(u i).property⟩))
        s ^ jetWordOrder α * ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h (x ∘ σ)‖) ≤
      ((Real.exp (-a * Real.sqrt (s * (vacuumTreeSystole T / 4))) * Real.exp (a * Real.sqrt (s * L))) *
        ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖) *
      ((∑ α : JetLeg, v (π.symm 0) (α, ⟨0, hRoot⟩)) *
        ∏ i : Fin (n+1), ∑ z : JetLeg × S, v (π.symm i.succ) z) := by
  intro h L π p v
  let B := (Real.exp (-a * Real.sqrt (s * (vacuumTreeSystole T / 4))) * Real.exp (a * Real.sqrt (s * L))) *
    ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖
  let R := fun p (z : JetLeg × S) => receive p z * (s : ℂ) ^ z.1.2.order
  let term (α : Fin (n+2) → JetLeg) (q : Fin (n+1) → Pt ⧸ Γ[T]) :=
    v (π.symm 0) (α 0, ⟨0, hRoot⟩) *
      ∏ i, ∑ u : UVFieldTailImage S (q i),
        v (π.symm i.succ) (α i.succ, ⟨infraredTorusImageEquiv Γ[T] (q i,u.val),u.property⟩)
  have e : n+2 = physicalT3OuterEmittedDegree h.val :=
    hdeg.symm.trans (uvSmallTupleToField_degree j).symm
  calc
    _ ≤ ∑ α, ∑ q, B * term α q := by
      refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun q _ => ?_
      let point (i : Fin (n+1)) (u : UVFieldTailImage S (q i)) : JetLeg × S :=
        (α i.succ, ⟨infraredTorusImageEquiv Γ[T] (q i,u.val),u.property⟩)
      let root : JetLeg × S := (α 0, ⟨0, hRoot⟩)
      have hx (u : ∀ i, UVFieldTailImage S (q i)) :
          (fun i => (@Fin.cons (n+1) (fun _ => JetLeg × S) root (fun i => point i (u i)) i).1) = α := by
        funext i
        refine Fin.cases ?_ (fun r => ?_) i <;> rfl
      have hbound := uvFieldPrincipalHistoryRow_tailImageMass_le_of_sectionCut β ξ hT cut y C j hdeg
        σ hcut S R (fun i => UVFieldTailImage S (q i)) root point ha hs
      simp only [R, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] at hbound
      refine le_trans ?_ hbound
      apply Finset.sum_le_sum
      intro u _
      change s ^ jetWordOrder α *
        ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h
          (@Fin.cons (n+1) (fun _ => JetLeg × S) root (fun i => point i (u i)) ∘ σ)‖ ≤ _
      rw [uvPrincipal_norm_jetWeighted F β ξ hT cut y C h e S receive _ σ hs, hx]
    _ = _ := by
      simp only [← Finset.mul_sum, B]
      congr 1
      exact uvFieldTailImage_sum_orderedColumns S (fun α => v (π.symm 0) (α, ⟨0, hRoot⟩))
        (fun i => v (π.symm i.succ))

end TiltedIsing.Impl.RG.Packet3
