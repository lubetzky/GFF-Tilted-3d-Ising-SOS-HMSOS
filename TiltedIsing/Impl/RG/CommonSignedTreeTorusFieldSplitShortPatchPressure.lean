-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortStencilCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeIncompleteStencil
import Mathlib.Tactic

/-! # Pressure bound from complete patch stencils and ordinary Gram mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix
open scoped InnerProductSpace

/-- The hard mixed cofactor has a small loss per fast pair and a
separate loss per incomplete stencil. The full patch determinant
survives the residual deletions. Each cutoff can use its own Gram
space on the plane and on the quotient. -/
theorem physicalField_shellResidualMarkedColumn_mul_patchDet_le_of_completeStencils
    {V X Y H K L R : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    [DecidableEq X] [DecidableEq Y] [Nonempty X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    {p q n : ℕ} (S : Finset (ForestPair V)) (b w : Fin p → V)
    (slotsB slotsW : Fin q ↪ Fin p)
    (h : ContractionHistory q S.toList.length) (hn : n+1 = q-S.toList.length)
    (i j : Fin (n+1)) (C P A : Matrix (Fin p) (Fin p) ℂ)
    (hA : ∀ a k, A a k ≠ 0 → b a = b k)
    (x y : Fin p → X) (π : X → Y) (bad : Finset (Fin p))
    (keep : Fin p → Bool)
    (hkeep : ∀ k : Fin (n+1), keep (slotsW (contractionResidualWhite h (k.cast hn))) = decide (k < j))
    {η M B : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hrow : ∀ a, (∑ k, ‖A a k‖) ≤ B) (hcol : ∀ k, (∑ a, ‖A a k‖) ≤ B)
    (U W : Fin p → H) (U' W' : Fin p → K)
    (V₀ Z₀ : Fin p → L) (V₁ Z₁ : Fin p → R)
    (hC : ∀ a k, C a k = ⟪V₀ a,Z₀ k⟫_ℂ)
    (hP : ∀ a k, P a k = ⟪V₁ a,Z₁ k⟫_ℂ)
    (hU : ∀ a, ‖U a‖ ≤ η/4) (hW : ∀ k, ‖W k‖ ≤ η/4)
    (hU' : ∀ a, ‖U' a‖ ≤ η/4) (hW' : ∀ k, ‖W' k‖ ≤ η/4)
    (hV₀ : ∀ a, ‖V₀ a‖ ≤ M) (hZ₀ : ∀ k, ‖Z₀ k‖ ≤ M)
    (hV₁ : ∀ a, ‖V₁ a‖ ≤ M) (hZ₁ : ∀ k, ‖Z₁ k‖ ≤ M)
    (hgoodC : ∀ a ∉ bad, ∀ k, (A*C) a k =
      (if π (x a) = π (y k) then 1 else 0) + ⟪U a,W k⟫_ℂ)
    (hgoodP : ∀ a ∉ bad, ∀ k, (A*P) a k =
      (if x a = y k then 1 else 0) + ⟪U' a,W' k⟫_ℂ) :
    ‖shellResidualMarkedColumn S (b ∘ slotsB) (w ∘ slotsW) h
      (C.submatrix slotsB slotsW) (P.submatrix slotsB slotsW) (j.cast hn) (Pi.single (i.cast hn) 1)‖ * ‖A.det‖ ≤
      (Real.exp (2*η*p) * (1+(8*(1+M)/η)*(B*M))^bad.card) *
        Real.exp ((B+1) * (p-n : ℕ)) * (4 : ℝ)^(p-n) := by
  classical
  let D₀ : Matrix (Fin p) (Fin p) ℂ := fun a k => if π (x a) = π (y k) then 1 else 0
  let D₁ : Matrix (Fin p) (Fin p) ℂ := fun a k => if x a = y k then 1 else 0
  have hη₂ : 0 < η/2 := by positivity
  have hη₄ : η/4 ≤ η/2 := by linarith
  have hη22 : η/2/2 = η/4 := by ring
  obtain ⟨F₀,G₀,hF₀,hGood₀,hBad₀,hG₀⟩ :=
    vacuumFirstChange_leftStencil_gram_with_incomplete A C D₀ bad U W V₀ Z₀ hη₂ hM
      hrow hC hV₀ hZ₀ (fun a => (hU a).trans hη₄) (by simpa only [hη22] using hW)
      hgoodC
  obtain ⟨F₁,G₁,hF₁,hGood₁,hBad₁,hG₁⟩ :=
    vacuumFirstChange_leftStencil_gram_with_incomplete A P D₁ bad U' W' V₁ Z₁ hη₂ hM
      hrow hP hV₁ hZ₁ (fun a => (hU' a).trans hη₄) (by simpa only [hη22] using hW')
      hgoodP
  let δ (a : Fin p) : ℂ := if a ∈ bad then 0 else 1
  have hC' (a k) : (A*C) a k =
      δ a * (if π (x a) = π (y k) then 1 else 0) * (1 : ℂ) + ⟪F₀ a,G₀ k⟫_ℂ := by
    rw [hF₀]
    by_cases ha : a ∈ bad <;> simp [δ,ha,D₀]
  have hP' (a k) : (A*P) a k =
      δ a * (if x a = y k then 1 else 0) * (1 : ℂ) + ⟪F₁ a,G₁ k⟫_ℂ := by
    rw [hF₁]
    by_cases ha : a ∈ bad <;> simp [δ,ha,D₁]
  obtain ⟨F,G,hMix,hF,hG⟩ :=
    vacuumFirstChange_leftStencilMix_gram A C P x y π keep δ (fun _ => 1)
      F₀ G₀ F₁ G₁ hC' hP'
  let K₀ := (8*(1+M)/η)*(B*M)
  have hprod := vacuumFirstChange_stencilGramProduct_le bad
    (fun a => ‖F a‖) (fun k => ‖G k‖) hη.le (K := K₀) (by positivity)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun a ha => (hF a).trans ((add_le_add (hGood₀ a ha) (hGood₁ a ha)).trans_eq (by ring)))
    (fun a ha => (hF a).trans ((add_le_add (hBad₀ a ha) (hBad₁ a ha)).trans_eq (by
      dsimp only [K₀]; ring)))
    (fun k => (hG k).trans ((max_le (hG₀ k) (hG₁ k)).trans (by linarith)))
  have hb := physicalField_shellResidualMarkedColumn_mul_patchDet_le_of_leftStencil S b w slotsB slotsW h hn i j
    C P A hA keep hkeep x y π δ (fun _ => 1)
    (fun a => by by_cases ha : a ∈ bad <;> simp [δ,ha]) (fun _ => by simp) F G hcol hMix
  simp only [Fintype.card_fin] at hprod
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)) (by positivity))

end TiltedIsing.Impl.RG.Packet3

