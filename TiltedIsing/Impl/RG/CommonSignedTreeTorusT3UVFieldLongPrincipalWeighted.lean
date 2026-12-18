-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalChart

/-! # Length weights for the ordered long principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

private theorem uvPrincipal_sqrt_sum_le {ι : Type*} (I : Finset ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ I, f i) ≤ ∑ i ∈ I, Real.sqrt (f i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi IH =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add (le_refl _) IH)
    apply (Real.sqrt_le_iff).2
    have hI : 0 ≤ ∑ j ∈ I, f j := Finset.sum_nonneg fun j _ => hf j
    refine ⟨by positivity, ?_⟩
    have hcross := mul_nonneg (Real.sqrt_nonneg (f i))
      (Real.sqrt_nonneg (∑ j ∈ I, f j))
    nlinarith only [Real.sq_sqrt (hf i), Real.sq_sqrt hI, hcross]

/-- The long cut costs one exponential of the extended history length and one
exponential per outgoing slot. The estimate retains every ordered slot. -/
theorem uvPrincipal_longCut_le_lengthWeight_mul_outgoingWeights
    {d : ℕ} {a s L R : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (out : Fin d → ℝ) (hout : ∀ i, 0 ≤ out i) (hcut : R ≤ L + ∑ i, out i) :
    1 ≤ Real.exp (-a * Real.sqrt (s * R)) *
      (Real.exp (a * Real.sqrt (s * L)) *
        ∏ i, Real.exp (a * Real.sqrt (s * out i))) := by
  have hscaled : s * R ≤ s * L + ∑ i, s * out i := by
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left hcut hs
  have hsum : 0 ≤ ∑ i, s * out i := Finset.sum_nonneg fun i _ => mul_nonneg hs (hout i)
  have hsplit : Real.sqrt (s * L + ∑ i, s * out i) ≤
      Real.sqrt (s * L) + Real.sqrt (∑ i, s * out i) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have hcross := mul_nonneg (Real.sqrt_nonneg (s * L))
      (Real.sqrt_nonneg (∑ i, s * out i))
    nlinarith only [Real.sq_sqrt (mul_nonneg hs hL), Real.sq_sqrt hsum, hcross]
  have hlength : Real.sqrt (s * R) ≤ Real.sqrt (s * L) + ∑ i, Real.sqrt (s * out i) :=
    (Real.sqrt_le_sqrt hscaled).trans
      (hsplit.trans (add_le_add (le_refl _)
        (uvPrincipal_sqrt_sum_le Finset.univ (fun i => s * out i) (fun i => mul_nonneg hs (hout i)))))
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum, ← mul_add]
  have hweighted := mul_le_mul_of_nonneg_left hlength ha
  linarith only [hweighted]

/-- Length between the emitting owner and an image of the receiving slot, in
the mode coordinates used by the section. -/
@[expose] noncomputable def uvFieldPrincipalOutgoingLength {T : RGTorusShape}
    (owner : X[T] → HexCoord) (p : Fin (Fintype.card X[T]) × Fin 2) (x : Pt) : ℝ :=
  let z := torusFirstStepModeCoordinates (owner (rgBerezinCoordinateIndex T p.1))
  firstIntegrationLatticeLength (if p.2 = 0 then x - z else z - x)

/-- Put the outgoing length weights on the full ordered principal section
receiver. The choice of the owner lift has the same colour orientation as the
outgoing images. -/
theorem uvFieldPrincipalHistoryRow_norm_mul_outgoingWeights
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (e : d = physicalT3OuterEmittedDegree h.val)
    (S : Finset Pt) (x : Fin d → JetLeg × S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    (owner : X[T] → HexCoord) (a s : ℝ) :
    let p j := physicalT3OuterEmittingLabel h.val j
    let u j := x (Fin.cast e.symm j)
    let w j := Real.exp (a * Real.sqrt (s * uvFieldPrincipalOutgoingLength owner (p j) (u j).2.val))
    ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h x‖ * (∏ j, w j) =
      ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖ *
        ∏ j, (‖receive (p j) (u j)‖ * w j) := by
  intro p u w
  simp only [uvFieldPrincipalHistoryRow, dite_eq_left e, norm_mul, norm_prod,
    Finset.prod_mul_distrib, mul_assoc, p, u]

/-- Apply the extended long cut to one image of the full section row. The
row retains the original BBF factor and uses the weighted receiver at every
emitted occurrence, including the pinned occurrence. -/
theorem uvFieldPrincipalHistoryRow_norm_le_of_extendedCut
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (e : d = physicalT3OuterEmittedDegree h.val)
    (S : Finset Pt) (x : Fin d → JetLeg × S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    (owner : X[T] → HexCoord) {a s L R : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hL : 0 ≤ L) :
    let p j := physicalT3OuterEmittingLabel h.val j
    let u j := x (Fin.cast e.symm j)
    let ℓ j := uvFieldPrincipalOutgoingLength owner (p j) (u j).2.val
    R ≤ L + ∑ j, ℓ j →
    ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h x‖ ≤
      (Real.exp (-a * Real.sqrt (s * R)) * Real.exp (a * Real.sqrt (s * L))) *
        (‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖ *
          ∏ j, (‖receive (p j) (u j)‖ * Real.exp (a * Real.sqrt (s * ℓ j)))) := by
  intro p u ℓ hcut
  have hℓ (j : Fin (physicalT3OuterEmittedDegree h.val)) : 0 ≤ ℓ j :=
    momentumNorm_nonneg _
  have hw := uvPrincipal_longCut_le_lengthWeight_mul_outgoingWeights ha hs hL ℓ hℓ hcut
  let v := ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h x‖
  let D := Real.exp (-a * Real.sqrt (s * R)) * Real.exp (a * Real.sqrt (s * L))
  let w := ∏ j, Real.exp (a * Real.sqrt (s * ℓ j))
  have hWeighted : 1 ≤ D * w := by
    rw [mul_assoc]
    exact hw
  have hBound : v ≤ D * (v * w) := by
    calc
      v = 1 * v := (one_mul _).symm
      _ ≤ (D * w) * v := mul_le_mul_of_nonneg_right hWeighted (norm_nonneg _)
      _ = D * (v * w) := by rw [mul_assoc, mul_comm w v]
  exact hBound.trans_eq (congrArg (D * ·)
    (uvFieldPrincipalHistoryRow_norm_mul_outgoingWeights F β ξ hT cut y C h e S x receive owner a s))

end TiltedIsing.Impl.RG.Packet3
