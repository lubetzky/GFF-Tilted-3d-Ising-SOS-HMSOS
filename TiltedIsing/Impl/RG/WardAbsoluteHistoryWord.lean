-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeMixedSignedWord
public import TiltedIsing.Impl.Reference.LabelledRetainedRead
import TiltedIsing.Impl.Reference.LabelledPeriodSigns
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
import Mathlib.Tactic

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Evaluate an absolute outgoing probe on one signed native history.
Its covariance uses the same ordered slots as the wrapped position
construction. -/
@[expose] noncomputable def wardAbsoluteHistoryWordTest
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i))
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) : ℂ :=
  let pos k := y (pick k).1 (.inl (pick k).2)
  let out := Sum.elim (pos ∘ Sum.inr ∘ Sum.inr)
    (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let K := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
    (pos ∘ Sum.inl) (pos ∘ Sum.inr ∘ Sum.inl)
    (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
    (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)
  F out * referenceUV_markedDensity A id id e K u S H

/-- The contracted covariance and the retained probe together produce
the period sign of each original field occurrence. -/
theorem wardAbsoluteHistoryWordTest_add_images
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i))
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ)
    (hF : ∀ z (k : Fin t ⊕ Fin s → ℤ × ℤ),
      F (fun l => z l + referenceUV_imageDisplacement (packet7InitialRadius D/2*L) (k l)) =
        referenceUV_liftSign k * F z)
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) (k : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℤ × ℤ) :
    let T := packet7InitialRadius D / 2 * L
    let word := wardAbsoluteHistoryWordTest D g j L A e u S H pick χ ψ dirs keepSource F
    word (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, ∏ l, referenceDensityTorusImageSign (k i (.inl l))) * word y := by
  intro T word
  have hT : 0 < T := Fact.out
  let pos p := y (pick p).1 (.inl (pick p).2)
  let γ p := k (pick p).1 (.inl (pick p).2)
  let pos' p := pos p + referenceUV_imageDisplacement T (γ p)
  let out (z : Fin q ⊕ (Fin q ⊕ Fin t) → ℝ × ℝ)
      (J : Fin s → ℝ × ℝ) := Sum.elim (z ∘ Sum.inr ∘ Sum.inr) J
  let J l := y (keepSource l).1 (.inr (keepSource l).2)
  let J' l := J l + referenceUV_imageDisplacement T (k (keepSource l).1 (.inr (keepSource l).2))
  let ε : Fin t ⊕ Fin s → ℤ × ℤ := Sum.elim (γ ∘ Sum.inr ∘ Sum.inr)
    (fun l => k (keepSource l).1 (.inr (keepSource l).2))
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
  have hout : out pos' J' = fun i => out pos J i + referenceUV_imageDisplacement T (ε i) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => rfl
  have htest : F (out pos' J') = referenceUV_liftSign ε * F (out pos J) := by
    rw [hout]
    exact hF (out pos J) ε
  have hProd : ((∏ i, B i) * ∏ i, W i) * referenceUV_liftSign ε =
      ∏ i, ∏ l, referenceDensityTorusImageSign (k i (.inl l)) := by
    let v (p : Σ i, Fin (f i)) := referenceDensityTorusImageSign (k p.1 (.inl p.2))
    change ((∏ i, v (pick (.inl i))) * ∏ i, v (pick (.inr (.inl i)))) *
        (∏ i, v (pick (.inr (.inr i)))) = _
    calc
      _ = ∏ i, v (pick i) := by simp only [Fintype.prod_sum_type, mul_assoc]
      _ = _ := (pick.prod_comp v).trans (Fintype.prod_sigma' (fun i l =>
        referenceDensityTorusImageSign (k i (.inl l))))
  change F (out pos' J') * referenceUV_markedDensity A id id e (K pos') u S H =
    _ * (F (out pos J) * referenceUV_markedDensity A id id e (K pos) u S H)
  rw [htest, projectedMarkedDensity_mul_endpointFactors A e u S H _ _ B W hK, ← hProd]
  ring

/-- The native retained coordinate test transforms by the output field
period signs. Source coordinates do not enter this exterior readout. -/
theorem wardRetainedRead_add_images
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    {t s : ℕ} (β : Fin t → Bool × Bool) (dirs : Fin t → List (ℝ × ℝ))
    (x : (Fin t ⊕ Fin s) → ℝ × ℝ) (k : (Fin t ⊕ Fin s) → ℤ × ℤ) :
    nativeOrdinaryLabelledRetainedRead c L T a read β dirs
      (fun l => x (.inl l) + referenceUV_imageDisplacement T (k (.inl l))) =
      referenceUV_liftSign k *
        nativeOrdinaryLabelledRetainedRead c L T a read β dirs (x ∘ Sum.inl) := by
  unfold nativeOrdinaryLabelledRetainedRead
  simp only [nativeOrdinaryOccurrenceJet_add_image c L T hT, Function.comp_apply]
  rw [AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
  rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
