-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledPeriodSigns
public import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
import Mathlib.Tactic

/-! # Signed restoration of labelled shell placements -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The test of an occupied history on the restored C.3 carrier.
The retained coordinates carry the wrap character in Wick order.
The test is relative to the specified retained occurrence. -/
@[expose] noncomputable def nativeOrdinaryLabelledRestoredWordTest
    {r q t d : ℕ} {f : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  let T := packet7InitialRadius D/2*L
  let pos k := y (pick k).1 (.inl (pick k).2)
  let out := Sum.elim (pos ∘ Sum.inr ∘ Sum.inr) Fin.elim0
  let K := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
    (pos ∘ Sum.inl) (pos ∘ Sum.inr ∘ Sum.inl)
    (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
    (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)
  (referenceUV_liftSign (referenceUV_wrapImages T anchor out) *
    F (referenceUV_wrapReanchor T anchor out)) * referenceUV_markedDensity A id id e K u S H

/-- Shifting an original slot by its period image contributes its
fermion sign, independently of whether it survives or is contracted. -/
theorem nativeOrdinaryLabelledRestoredWordTest_add_images
    {r q t d : ℕ} {f : Fin (r+1) → ℕ} (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (k : ∀ i, Fin (f i) → ℤ × ℤ) :
    let T := packet7InitialRadius D / 2 * L
    let word := nativeOrdinaryLabelledRestoredWordTest D g j L A e u S H pick χ ψ dirs anchor F
    word (fun i l => match l with
      | .inl l => y i (.inl l) + referenceUV_imageDisplacement T (k i l)
      | .inr l => Fin.elim0 l) =
        (∏ i, ∏ l, referenceDensityTorusImageSign (k i l)) * word y := by
  intro T word
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  let pos p := y (pick p).1 (.inl (pick p).2)
  let γ p := k (pick p).1 (pick p).2
  let pos' p := pos p + referenceUV_imageDisplacement T (γ p)
  let out (z : Fin q ⊕ (Fin q ⊕ Fin t) → ℝ × ℝ) :=
    Sum.elim (z ∘ Sum.inr ∘ Sum.inr) Fin.elim0
  let ε : Fin t ⊕ Fin 0 → ℤ × ℤ := Sum.elim (γ ∘ Sum.inr ∘ Sum.inr) Fin.elim0
  let test z := referenceUV_liftSign (referenceUV_wrapImages T anchor z) *
    F (referenceUV_wrapReanchor T anchor z)
  let K (z : Fin q ⊕ (Fin q ⊕ Fin t) → ℝ × ℝ) :=
    nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
      (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl)
      (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
      (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)
  let B i := referenceDensityTorusImageSign (γ (.inl i))
  let W i := referenceDensityTorusImageSign (γ (.inr (.inl i)))
  have hK (i l : Fin q) : K pos' i l = B i * K pos i l * W l := by
    exact nativeOrdinaryLabelledPlacementCovariance_add_images D g j L hT χ ψ
      (pos ∘ Sum.inl) (pos ∘ Sum.inr ∘ Sum.inl) _ _
      (γ ∘ Sum.inl) (γ ∘ Sum.inr ∘ Sum.inl) i l
  have hout : out pos' = fun i => out pos i + referenceUV_imageDisplacement T (ε i) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact Fin.elim0 i
  have htest : test (out pos') = referenceUV_liftSign ε * test (out pos) := by
    unfold test
    rw [hout]
    have hp := referenceUV_wrapReanchor_add_images T anchor (out pos) 0 ε
    have hs := referenceUV_wrapSign_add_images_of_even T ht anchor (out pos) 0 ε
    simp only [add_zero] at hp hs
    rw [hp, hs, mul_assoc]
  have hProd : ((∏ i, B i) * ∏ i, W i) * referenceUV_liftSign ε =
      ∏ i, ∏ l, referenceDensityTorusImageSign (k i l) := by
    let v (p : Σ i, Fin (f i)) := referenceDensityTorusImageSign (k p.1 p.2)
    change ((∏ i, v (pick (.inl i))) * ∏ i, v (pick (.inr (.inl i)))) *
        (∏ i, v (pick (.inr (.inr i)))) = _
    calc
      _ = ∏ i, v (pick i) := by simp only [Fintype.prod_sum_type, mul_assoc]
      _ = _ := (pick.prod_comp v).trans (Fintype.prod_sigma' (fun i l =>
        referenceDensityTorusImageSign (k i l)))
  change test (out pos') * referenceUV_markedDensity A id id e (K pos') u S H =
    _ * (test (out pos) * referenceUV_markedDensity A id id e (K pos) u S H)
  rw [htest, projectedMarkedDensity_mul_endpointFactors A e u S H _ _ B W hK, ← hProd]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
