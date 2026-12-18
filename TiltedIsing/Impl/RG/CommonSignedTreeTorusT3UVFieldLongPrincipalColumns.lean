-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalWeighted

/-! # Summation over the ordered principal section receiver -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvPrincipal_sum_orderedReceivingWeights {A : Type*} {d l : ℕ}
    (I : Fin d → Type*) [∀ i, Fintype (I i)]
    (root : A) (point : ∀ i, I i → A) (v : Fin l → A → ℝ) (π : Fin l ≃ Fin (d+1)) :
    (∑ u : (∀ i, I i), ∏ j, v j (@Fin.cons d (fun _ => A) root (fun i => point i (u i)) (π j))) =
      v (π.symm 0) root * ∏ i, ∑ u : I i, v (π.symm i.succ) (point i u) := by
  have hprod (u : ∀ i, I i) :
      (∏ j, v j (@Fin.cons d (fun _ => A) root (fun i => point i (u i)) (π j))) =
        v (π.symm 0) root * ∏ i, v (π.symm i.succ) (point i (u i)) := by
    let f (i : Fin (d+1)) := v (π.symm i) (@Fin.cons d (fun _ => A) root (fun i => point i (u i)) i)
    have h := Equiv.prod_comp π f
    simpa only [f, Function.comp_apply, Equiv.symm_apply_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ] using h
  simp only [hprod, ← Finset.mul_sum]
  exact congrArg (v (π.symm 0) root * ·)
    (Fintype.prod_sum (fun i u => v (π.symm i.succ) (point i u))).symm

/-- At a kept history of the matching degree, sum the extended-cut estimate
over the complete ordered image family. The root has a single weighted entry
and each other occurrence has its own weighted receiving column. -/
theorem uvFieldPrincipalHistoryRow_tailImageMass_le_of_extendedCut
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (e : d+1 = physicalT3OuterEmittedDegree h.val)
    (S : Finset Pt) (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    (I : Fin d → Type) [∀ i, Fintype (I i)] (root : JetLeg × S)
    (point : ∀ i, I i → JetLeg × S) (σ : Equiv.Perm (Fin (d+1)))
    (owner : X[T] → HexCoord) {a s L R : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hL : 0 ≤ L) :
    let π := (finCongr e.symm).trans σ
    let x (u : ∀ i, I i) := @Fin.cons d (fun _ => JetLeg × S) root (fun i => point i (u i))
    let p j := physicalT3OuterEmittingLabel h.val j
    let v j (z : JetLeg × S) := ‖receive (p j) z‖ *
      Real.exp (a * Real.sqrt (s * uvFieldPrincipalOutgoingLength owner (p j) z.2.val))
    (∀ u, R ≤ L + ∑ j, uvFieldPrincipalOutgoingLength owner (p j) (x u (π j)).2.val) →
      (∑ u, ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h (x u ∘ σ)‖) ≤
        ((Real.exp (-a * Real.sqrt (s * R)) * Real.exp (a * Real.sqrt (s * L))) *
          ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
            (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖) *
          (v (π.symm 0) root * ∏ i, ∑ u : I i, v (π.symm i.succ) (point i u)) := by
  intro π x p v hcut
  let B := (Real.exp (-a * Real.sqrt (s * R)) * Real.exp (a * Real.sqrt (s * L))) *
    ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖
  have hrow (u : ∀ i, I i) :
      ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h (x u ∘ σ)‖ ≤
        B * ∏ j, v j (x u (π j)) := by
    have hterm := uvFieldPrincipalHistoryRow_norm_le_of_extendedCut
      F β ξ hT cut y C h e S (x u ∘ σ) receive owner ha hs hL (hcut u)
    exact hterm.trans_eq ((mul_assoc _ _ _).symm)
  let col (u : ∀ i, I i) := ∏ j, v j (x u (π j))
  have hsum : (∑ u, col u) = v (π.symm 0) root * ∏ i, ∑ u : I i, v (π.symm i.succ) (point i u) :=
    uvPrincipal_sum_orderedReceivingWeights I root point v π
  calc
    _ ≤ ∑ u, B * col u := Finset.sum_le_sum fun u _ => hrow u
    _ = B * ∑ u, col u := (Finset.mul_sum Finset.univ col B).symm
    _ = _ := congrArg (B * ·) hsum

end TiltedIsing.Impl.RG.Packet3
