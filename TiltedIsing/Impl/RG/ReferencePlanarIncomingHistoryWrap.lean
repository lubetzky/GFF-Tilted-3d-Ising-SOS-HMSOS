-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarIncomingHistorySign
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoreLift
import Mathlib.Tactic

/-! # Testing a shell history after wrapping its incoming blocks -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Wrapping every pinned incoming block before contraction multiplies
the tested torus history integral by the product of the incoming 
characters. The ordinary coordinate test is evaluated after signed
outgoing wrapping. The occurrence equivalence accounts for every
incoming fermion exactly once. -/
theorem referencePlanar_torusHistory_integral_wrap_incoming_of_pinned
    {V Y : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Y]
    {q n q' d : ℕ} (a : GaussianOccurrenceFamily V (q+q+n)) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (χ ψ : Fin q → Bool)
    (f g : V → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i))
    (i₀ : ∀ i, Fin (f i) ⊕ Fin (g i))
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) (hv : ∀ i, v i (i₀ i) = 0)
    (j : Fin n ⊕ Fin q') (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (μ : Measure Y) (Z : Y → V → ℝ × ℝ) :
    let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let field (u : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) (k : Fin (q+q+n)) :=
      u (pick k).1 (.inl (pick k).2)
    let out (u : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
      Sum.elim (fun i : Fin n => field u (Fin.natAdd (q+q) i))
        (fun i => u (src i).1 (.inr (src i).2))
    let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) (fun i => (src i).1)
    let eval (u' : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) (t : Y) :=
      let o := fun i => out u' i + Z t (owner i)
      let T := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
        (fun i => field u' (b i) + Z t (a.blackVertex i))
        (fun i => field u' (w i) + Z t (a.whiteVertex i))
      (referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)) *
        referenceUV_markedDensity a id id e T u S H
    let v' (i : V) := referenceUV_wrapReanchor L (i₀ i) (v i)
    (∫ t, eval v' t ∂μ) =
      (∏ i, referenceUV_liftSign (referenceUV_wrapImages L (i₀ i) (v i))) * ∫ t, eval v t ∂μ := by
  classical
  intro b w field out owner eval v'
  let A (i : V) := referenceUV_wrapImages L (i₀ i) (v i)
  let γ (k : Fin (q+q+n)) := A (pick k).1 (.inl (pick k).2)
  let γsrc (i : Fin q') := A (src i).1 (.inr (src i).2)
  let E := Sum.elim (fun i : Fin n => γ (Fin.natAdd (q+q) i)) γsrc
  have hV (i : V) (k : Fin (f i) ⊕ Fin (g i)) :
      v' i k = v i k + referenceUV_imageDisplacement L (A i k) := by
    have he := referenceUV_wrapReanchor_apply_eq_add_image L (i₀ i) (v i) k
    rw [hv i, sub_zero] at he
    simpa only [v', A, referenceUV_wrapImages, hv i, sub_zero] using he
  have hField (k : Fin (q+q+n)) :
      field v' k = field v k + referenceUV_imageDisplacement L (γ k) :=
    hV (pick k).1 _
  have hOut (i : Fin n ⊕ Fin q') :
      out v' i = out v i + referenceUV_imageDisplacement L (E i) := by
    cases i with
    | inl i => exact hField _
    | inr i => exact hV (src i).1 _
  have hs : (∏ i, referenceDensityTorusImageSign (γ i)) = ∏ i, referenceUV_liftSign (A i) := by
    calc
      _ = ∏ x : Σ i, Fin (f i), referenceDensityTorusImageSign (A x.1 (.inl x.2)) :=
        Fintype.prod_equiv pick _ _ (fun _ => rfl)
      _ = _ := by rw [Fintype.prod_sigma]; rfl
  rw [← hs]
  simp only [eval, hOut, hField]
  exact referencePlanar_torusHistory_integral_add_slot_images_of_even a hn e u S H L hL M h N
    χ ψ (fun i => field v (b i)) (fun i => field v (w i)) j (out v)
    (fun i => (src i).1) F γ γsrc μ Z

/-- The signs of all Haar-restored incoming blocks cancel in a
tested history against the signs of the actual integrated and retained
slots. The resulting integrand uses one ordinary lift for each incoming
translation, as in the pinned-chart comparison. -/
theorem referencePlanar_torusHistory_restore_sign_cancel
    {V : Type*} [Fintype V] [LinearOrder V]
    {q n q' d : ℕ} (a : GaussianOccurrenceFamily V (q+q+n)) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (χ ψ : Fin q → Bool)
    (f g : V → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i))
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (z : V → ReferenceUVSquareTorus L)
    (j : Fin n ⊕ Fin q') (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) :
    let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let field (x : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) (k : Fin (q+q+n)) :=
      x (pick k).1 (.inl (pick k).2)
    let out (x : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
      Sum.elim (fun i : Fin n => field x (Fin.natAdd (q+q) i)) (fun i => x (src i).1 (.inr (src i).2))
    let eval (x : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
      let o := out x
      let T := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
        (fun i => field x (b i)) (fun i => field x (w i))
      (referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)) *
        referenceUV_markedDensity a id id e T u S H
    let v' := fun i => referenceUV_restoreLift L (z i, v i)
    let v₀ := fun i k => v i k + referenceUV_squareCellLift L (z i)
    (∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages L (z i, v i))) * eval v' = eval v₀ := by
  classical
  intro b w field out eval v' v₀
  let A (i : V) := referenceUV_restoreLiftImages L (z i, v i)
  let γ (k : Fin (q+q+n)) := A (pick k).1 (.inl (pick k).2)
  let γsrc (i : Fin q') := A (src i).1 (.inr (src i).2)
  let E := Sum.elim (fun i : Fin n => γ (Fin.natAdd (q+q) i)) γsrc
  let C := ∏ i, referenceUV_liftSign (A i)
  have hField (k : Fin (q+q+n)) :
      field v' k = field v₀ k + referenceUV_imageDisplacement L (γ k) :=
    referenceUV_restoreLift_apply_eq_add_image L (z (pick k).1, v (pick k).1) _
  have hOut (i : Fin n ⊕ Fin q') :
      out v' i = out v₀ i + referenceUV_imageDisplacement L (E i) := by
    cases i with
    | inl i => exact hField _
    | inr i => exact referenceUV_restoreLift_apply_eq_add_image L (z (src i).1, v (src i).1) _
  have hs : (∏ i, referenceDensityTorusImageSign (γ i)) = C := by
    calc
      _ = ∏ x : Σ i, Fin (f i), referenceDensityTorusImageSign (A x.1 (.inl x.2)) :=
        Fintype.prod_equiv pick _ _ (fun _ => rfl)
      _ = _ := by rw [Fintype.prod_sigma]; rfl
  have he := referencePlanar_torusHistory_integral_add_slot_images_of_even a hn e u S H L hL M h N
    χ ψ (fun i => field v₀ (b i)) (fun i => field v₀ (w i)) j (out v₀)
    (fun i => (src i).1) F γ γsrc (Measure.dirac ()) (fun _ _ => 0)
  simp only [add_zero, integral_const, Measure.dirac_apply_of_mem (Set.mem_univ ()), ENNReal.toReal_one,
    one_smul, Measure.real_def] at he
  rw [hs] at he
  have hEval : eval v' = C * eval v₀ := by
    simp only [eval, hField, funext hOut]
    exact he
  have hC : C ^ 2 = 1 := by
    unfold C referenceUV_liftSign
    simp_rw [← Finset.prod_pow, referenceUV_imageSign_sq, Finset.prod_const_one]
  change C * eval v' = eval v₀
  rw [hEval, ← mul_assoc, ← pow_two, hC, one_mul]

end TiltedIsing.Impl.RG
