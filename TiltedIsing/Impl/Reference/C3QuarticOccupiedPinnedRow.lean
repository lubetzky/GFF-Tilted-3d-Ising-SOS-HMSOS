-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedRowPinning
public import TiltedIsing.Impl.RG.JetKernelOneStepColorData
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import Mathlib.Tactic

/-! # Exact common-translation pinning of a signed occupied row -/

public section

open MeasureTheory Metric
open scoped Matrix.Norms.Elementwise

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- A signed occupied row evaluated on its labelled input slots. The
enumeration lists the black, white and surviving blocks in that order. -/
@[expose] noncomputable def packet7C3OccupiedSignedRow
    {n m t : ℕ} {f : Fin n → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (j : ℕ) (z : ℂ)
    (A : GaussianOccurrenceFamily (Fin n) (m+m+t))
    (e : Fin (m+m+t) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (S : Finset (ForestPair (Fin n))) (H : ContractionHistory m S.toList.length)
    (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  let b (i : Fin m) := e (Fin.castAdd t (Fin.castAdd m i))
  let w (i : Fin m) := e (Fin.castAdd t (Fin.natAdd m i))
  let v (i : Fin t) := e (Fin.natAdd (m+m) i)
  let p (i : JetKernelOneStepInputSlots f) := x i.1 (.inl i.2)
  let C := packet7C3OccupiedProbeMatrix P s L j z
    (fun i => (β (b i).1 (b i).2).1) (fun i => (β (w i).1 (w i).2).1) (p ∘ b) (p ∘ w)
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let E (i : Fin t) := phiGen (shiftGen
    (packet7C3RetainedPositionProbe (2*s) L (s*L) a (β (v i).1 (v i).2) (p (v i))))
  referenceUV_markedDensity A id id E C u S H

/-- The image character of an occupied row is the product over the
original input slots, with no dependence on the choice of fast slots. -/
theorem packet7C3OccupiedSignedRow_add_images
    {n m t : ℕ} {f : Fin n → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) (j : ℕ) (z : ℂ)
    (A : GaussianOccurrenceFamily (Fin n) (m+m+t))
    (e : Fin (m+m+t) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (S : Finset (ForestPair (Fin n))) (H : ContractionHistory m S.toList.length)
    (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (γ : ∀ i, (Fin (f i) ⊕ Fin 0) → ℤ × ℤ) :
    packet7C3OccupiedSignedRow P s L j z A e β u S H
      (fun i k => x i k + referenceUV_imageDisplacement (s*L) (γ i k)) =
      (∏ i, referenceUV_liftSign (γ i)) * packet7C3OccupiedSignedRow P s L j z A e β u S H x := by
  let b (i : Fin m) := e (Fin.castAdd t (Fin.castAdd m i))
  let w (i : Fin m) := e (Fin.castAdd t (Fin.natAdd m i))
  let v (i : Fin t) := e (Fin.natAdd (m+m) i)
  let g (i : JetKernelOneStepInputSlots f) := γ i.1 (.inl i.2)
  let σ i := referenceDensityTorusImageSign (g i)
  have hProd := Fintype.prod_equiv e (σ ∘ e) σ (fun _ => rfl)
  rw [Fin.prod_univ_add, Fin.prod_univ_add, Fintype.prod_sigma] at hProd
  change ((∏ i, σ (b i)) * ∏ i, σ (w i)) * ∏ i, σ (v i) =
    ∏ i, referenceUV_liftSign (γ i) at hProd
  rw [← hProd]
  unfold packet7C3OccupiedSignedRow
  dsimp only
  apply packet7C3OccupiedMarkedDensity_mul_slotFactors
  · exact packet7C3OccupiedProbeMatrix_add_images P s L hs hL j z _ _ _ _ (g ∘ b) (g ∘ w)
  · exact packet7C3OccupiedSlowWedge_coord_add_images _ _ _ (mul_pos hs hL) _ _ _ _ (g ∘ v)

/-- A local occupied row is invariant under a common translation.
The fast positions enter by differences, and each local probe has
zero total momentum. -/
theorem packet7C3OccupiedSignedRow_translate_of_neutral
    {n m t : ℕ} {f : Fin n → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) (j : ℕ) (z : ℂ)
    (A : GaussianOccurrenceFamily (Fin n) (m+m+t))
    (e : Fin (m+m+t) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (S : Finset (ForestPair (Fin n))) (H : ContractionHistory m S.toList.length)
    (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (y : ℝ × ℝ)
    (hNeutral : (∏ k ∈ u, packet7C3SlowTranslationWeight (2*s) L (s*L) y k) = 1) :
    packet7C3OccupiedSignedRow P s L j z A e β u S H (fun i k => x i k + y) =
      packet7C3OccupiedSignedRow P s L j z A e β u S H x := by
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let b (i : Fin m) := e (Fin.castAdd t (Fin.castAdd m i))
  let w (i : Fin m) := e (Fin.castAdd t (Fin.natAdd m i))
  let v (i : Fin t) := e (Fin.natAdd (m+m) i)
  let p (x : X) (i : JetKernelOneStepInputSlots f) := x i.1 (.inl i.2)
  let C (x : X) := packet7C3OccupiedProbeMatrix P s L j z
    (fun i => (β (b i).1 (b i).2).1) (fun i => (β (w i).1 (w i).2).1)
    (p x ∘ b) (p x ∘ w)
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let E (x : X) (i : Fin t) := phiGen (shiftGen
    (packet7C3RetainedPositionProbe (2*s) L (s*L) a (β (v i).1 (v i).2) (p x (v i))))
  let x' : X := fun i k => x i k + y
  have hC : C x' = C x := by
    ext i k
    simp only [C, packet7C3OccupiedProbeMatrix_apply P s L hs hL, Function.comp_apply, p, x',
      add_sub_add_right_eq_sub]
  let G := gaussianDiagonalScale (packet7C3SlowTranslationWeight (2*s) L (s*L) y)
  have hE : E x' = G ∘ E x := by
    funext i
    exact packet7C3SlowProbe_translate (2*s) L (s*L) a (β (v i).1 (v i).2) (p x (v i)) y
  have hCoord : (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ t (E x')) =
      1 * (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ t (E x)) := by
    rw [hE, ← ExteriorAlgebra.map_apply_ιMulti, initialEndpoint_diagonal_coordinate, hNeutral]
  change referenceUV_markedDensity A id id (E x') (C x') u S H =
    referenceUV_markedDensity A id id (E x) (C x) u S H
  have h := packet7C3OccupiedMarkedDensity_mul_slotFactors A (E x) (E x') (C x) (C x')
    u S H (fun _ => 1) (fun _ => 1) 1
    (fun i k => by rw [hC, one_mul, mul_one]) hCoord
  simpa only [Finset.prod_const_one, mul_one, one_mul] using h

end TiltedIsing.Impl.Reference
