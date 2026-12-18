-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBBFIntegral
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacedCharge
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Weighted variation of an actual shell placement -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The weighted variation of a balanced contribution is bounded by
the pinned masses of its actual incoming coefficients, the compatible
history count, and the shell's Gram and weighted line masses. -/
theorem referenceUV_torusShellPlacement_steinerVariation_le
    {s d f q : ℕ} [Nonempty (Fin f ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (r' q' f' : Fin (s+1) → ℕ) [∀ i, Nonempty (Fin (r' i+q' i))]
    [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (χ : ∀ i, Fin (q' i) → Bool) (β : ∀ i, Fin (f' i) → Bool × Bool)
    (j : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin f → Fin (2*d)) (a : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f')
      (firstTreeBalancedRoleEnum role hc)
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let X := fun i => (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let μ := fun i => referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ i) (β i) M h n (j i)
    let K := fun i => referenceUV_torusCoefficient (r := r' i) L hL v (χ i) (β i) M h n (j i)
    let D := fun (x : ∀ i, X i) =>
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL (h-1) h M)
          (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let ν := ((referenceUV_coefficientProduct μ).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(referenceUV_wrappedCoefficientReanchor L a ν).variation) ≤
      ∑ S ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
        ((∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K i).variation) *
          ((volume : Measure (ReferenceUVSquareTorus L)) Set.univ * η^s)) *
          ENNReal.ofReal ((1000 * (2 : ℝ)^h)^(m-s)) := by
  classical
  intro role m A E X μ K D keep ν
  let T := ReferenceUVSquareTorus L
  let I : Fin (s+1) → Type := fun i => Fin (f' i) ⊕ Fin (q' i)
  let R := fun (p : (Fin (s+1) → T) × (∀ i, X i)) i =>
    referenceUV_restoreLift L (p.1 i,p.2 i)
  let slot := (jetKernelOneStepInputEnum f').symm ∘ firstTreeBalancedRoleEnum role hc
  let B := fun k : Fin m =>
    slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.castAdd m k))
  let W := fun k : Fin m =>
    slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.natAdd m k))
  let F := fun k : Fin (firstTreeRoleCount role .external) =>
    let z := slot (Fin.natAdd (m+m) k)
    (κ z.1 z.2).elim 0 E
  let K0 : Fin f ⊕ Fin q → Σ i, I i :=
    Sum.elim (fun z => ⟨(e z).1, .inl (e z).2.val⟩) (fun z => ⟨(t z).1, .inr (t z).2⟩)
  let B0 : Fin m → Σ i, I i := fun k => ⟨(B k).1, .inl (B k).2⟩
  let W0 : Fin m → Σ i, I i := fun k => ⟨(W k).1, .inl (W k).2⟩
  have hi (i : Fin (s+1)) : IsFiniteMeasure (K i).variation :=
    referenceUV_torusCoefficient_finiteVariation (r := r' i) L hL v (χ i) (β i) M h n (j i)
  have hH := referenceUV_torusShellPlacement_HaarVariation_le L hL M (h-1) h n v hv
    r' q' f' χ β j κ e t E ((monomialBasis d).coord u) a
    (referenceUV_torusSteinerWeight L δ) (referenceUV_torusSteinerWeight_measurable L δ)
  refine hH.trans ?_
  have hr (x : ∀ i, X i) : D x = gaussianMarkedTreeCoefficient A id id F
      (referenceUV_torusOccurrenceCovariance L hL M (h-1) 1
        (fun k => (β (B k).1 (B k).2).1) (fun k => (β (W k).1 (W k).2).1)
        (fun k => x (B k).1 (.inl (B k).2)) (fun k => x (W k).1 (.inl (W k).2))) u := by
    have hin := referenceUV_torusPlacedCumulant_eq_markedTree_of_balanced L hL M (h-1) 1 β κ E heven hc x u
    have hstep : h - 1 + (↑(1 : ℕ) : ℤ) = h := by omega
    dsimp only at hin
    change (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL (h-1)
        (h-1 + (↑(1 : ℕ) : ℤ)) M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i))) = _ at hin
    rw [hstep] at hin
    exact hin
  have hk (x : ∀ i, X i) : keep x = fun z => x (K0 z).1 (K0 z).2 := by
    funext z
    cases z <;> rfl
  have hbbf := referenceUV_torusShellBBF_integral_le L hL hL₁ M h hh hM δ hδ (K0 a).1
    B0 W0 (fun k => (β (B k).1 (B k).2).1) (fun k => (β (W k).1 (W k).2).1)
    A rfl rfl F u K0 (fun i => (K i).variation) η hη
  refine le_trans ?_ (hbbf.trans ?_)
  · apply lintegral_mono
    intro p
    change ‖D (R p)‖ₑ * referenceUV_torusSteinerWeight L δ
      (referenceUV_wrapReanchor L a (keep (R p))) ≤ _
    rw [referenceUV_torusSteinerWeight_wrap, hr, hk]
    exact le_of_eq (mul_comm _ _)
  refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun H hH' => ?_
  have hF (k : Fin (firstTreeRoleCount role .external)) : ∃ l, F k = E l := by
    let z := slot (Fin.natAdd (m+m) k)
    have hr := firstTreeBalancedRoleEnum_external role hc k
    change (match κ z.1 z.2 with
        | some _ => FirstTreeFieldRole.external
        | none => if (β z.1 z.2).2 then .fastBlack else .fastWhite) = .external at hr
    cases hd : κ z.1 z.2 with
    | none =>
      simp only [hd] at hr
      split at hr <;> contradiction
    | some l => exact ⟨l, by simp [F, z, hd]⟩
  choose c hc using hF
  have heF : F = (Pi.basisFun ℂ (Fin (2*d))) ∘ (b ∘ c) := funext hc
  have hnorm : ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ _ F)‖ ≤ 1 := by
    rw [heF]
    exact (firstTreeExternalBasisWord_coord_norm (b ∘ c) u).trans (by split <;> norm_num)
  gcongr
  exact mul_le_of_le_one_right (by positivity) hnorm

end TiltedIsing.Impl.RG
