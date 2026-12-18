-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryIncomingWrap
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryIncomingWrap
import all TiltedIsing.Impl.RG.ReferencePlanarHistorySigns
import TiltedIsing.Impl.RG.ReferencePlanarHistoryHaarPin

/-! # Haar translation and restoration signs for the native shell -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- A common translation of the input vertices leaves the tested density
unchanged on the torus, including the signed output wrap. -/
private theorem nativeUVC3ShellHistory_add_vertex_images_of_even
    {V : Type*} [Fintype V] [LinearOrder V] {q n d : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+n)) (ha : ∀ v, Even (a.words v).length)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ) (γ : V → ℤ × ℤ) :
    let A (i : Fin q) := γ (a.blackVertex i)
    let B (j : Fin q) := γ (a.whiteVertex j)
    let E := ∏ j : Fin n, referenceDensityTorusImageSign (γ (a.owner (Fin.natAdd (q+q) j)))
    let C := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ x y
    let D := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
      (fun i => x i + (L * ((A i).1 : ℝ), L * ((A i).2 : ℝ)))
      (fun j => y j + (L * ((B j).1 : ℝ), L * ((B j).2 : ℝ)))
    E * referenceUV_markedDensity a id id e D u S H = referenceUV_markedDensity a id id e C u S H := by
  intro A B E C D
  have h := nativeUVC3ShellMarkedDensity_add_images a e u S H L hL M h χ ψ x y A B
  change referenceUV_markedDensity a id id e D u S H =
    ((∏ i, referenceDensityTorusImageSign (A i)) * ∏ j, referenceDensityTorusImageSign (B j)) *
      referenceUV_markedDensity a id id e C u S H at h
  rw [h, ← mul_assoc]
  suffices hcancel : E * ((∏ i, referenceDensityTorusImageSign (A i)) *
        ∏ j, referenceDensityTorusImageSign (B j)) = 1 by rw [hcancel, one_mul]
  have hsign := completeVertexSigns_eq_one a ha γ
  rw [Fin.prod_univ_add, Fin.prod_univ_add (a := q) (b := q)] at hsign
  rw [mul_comm E]
  exact hsign

/-- A wrapped output test paired with a signed history is unchanged by
independent period shifts of the input vertices. The input and output
signs cancel before testing the common quotient position. -/
private theorem nativeUVC3ShellHistory_wrappedTest_add_vertex_images_of_even
    {V : Type*} [Fintype V] [LinearOrder V] {q n q' d : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+n)) (ha : ∀ v, Even (a.words v).length)
    (hn : Even n) (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ) (γ : V → ℤ × ℤ)
    (j : Fin n ⊕ Fin q') (out : (Fin n ⊕ Fin q') → ℝ × ℝ) (σ : Fin q' → ℤ × ℤ)
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) :
    let A (i : Fin q) := γ (a.blackVertex i)
    let B (i : Fin q) := γ (a.whiteVertex i)
    let τ := Sum.elim (fun i : Fin n => γ (a.owner (Fin.natAdd (q+q) i))) σ
    let out' := fun i => out i + referenceUV_imageDisplacement L (τ i)
    let C := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ x y
    let D := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
      (fun i => x i + (L * ((A i).1 : ℝ), L * ((A i).2 : ℝ)))
      (fun i => y i + (L * ((B i).1 : ℝ), L * ((B i).2 : ℝ)))
    let test := fun v => referenceUV_liftSign (referenceUV_wrapImages L j v) *
      F (referenceUV_wrapReanchor L j v)
    test out' * referenceUV_markedDensity a id id e D u S H =
      test out * referenceUV_markedDensity a id id e C u S H := by
  intro A B τ out' C D test
  have h := nativeUVC3ShellHistory_add_vertex_images_of_even a ha e u S H L hL M h χ ψ x y γ
  change referenceUV_liftSign τ * referenceUV_markedDensity a id id e D u S H =
    referenceUV_markedDensity a id id e C u S H at h
  have hpos := referenceUV_wrapReanchor_add_images L j out 0 τ
  have hsign := referenceUV_wrapSign_add_images_of_even L hn j out 0 τ
  simp only [add_zero] at hpos hsign
  change referenceUV_wrapReanchor L j out' = referenceUV_wrapReanchor L j out at hpos
  change referenceUV_liftSign (referenceUV_wrapImages L j out') =
    referenceUV_liftSign τ * referenceUV_liftSign (referenceUV_wrapImages L j out) at hsign
  dsimp only [test]
  rw [hpos, hsign]
  calc
    _ = (referenceUV_liftSign (referenceUV_wrapImages L j out) * F (referenceUV_wrapReanchor L j out)) *
        (referenceUV_liftSign τ * referenceUV_markedDensity a id id e D u S H) := by ring
    _ = _ := by rw [h]

/-- In a wrapped test of a complete even history, one can substitute the
coherent translations for the original Haar representatives using only
their equality in the quotient. -/
private theorem nativeUVC3ShellHistory_wrappedTest_eq_of_quotientTranslations
    {V : Type*} [Fintype V] [LinearOrder V] {q n q' d : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+n)) (ha : ∀ v, Even (a.words v).length)
    (hn : Even n) (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin q') (out : (Fin n ⊕ Fin q') → ℝ × ℝ) (own : Fin q' → V)
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (Z Z' : V → ℝ × ℝ)
    (hZ : ∀ v, referenceUV_toSquareTorus L (Z' v) = referenceUV_toSquareTorus L (Z v)) :
    let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) own
    let pair (z : V → ℝ × ℝ) :=
      let v := fun i => out i + z (owner i)
      let C := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
        (fun i => x i + z (a.blackVertex i)) (fun j => y j + z (a.whiteVertex j))
      (referenceUV_liftSign (referenceUV_wrapImages L j v) * F (referenceUV_wrapReanchor L j v)) *
        referenceUV_markedDensity a id id e C u S H
    pair Z' = pair Z := by
  intro owner pair
  let γ (v : V) := referenceUV_liftImageIndex L (Z v) (Z' v)
  have himage (v : V) : Z' v = Z v + referenceUV_imageDisplacement L (γ v) :=
    referenceUV_add_image_of_quotient_eq L (Z v) (Z' v) (hZ v)
  have hx := nativeUVC3ShellHistory_wrappedTest_add_vertex_images_of_even a ha hn e u S H
    L hL M h χ ψ (fun i => x i + Z (a.blackVertex i)) (fun k => y k + Z (a.whiteVertex k)) γ
    j (fun i => out i + Z (owner i)) (γ ∘ own) F
  let τ := Sum.elim (fun i : Fin n => γ (a.owner (Fin.natAdd (q+q) i))) (γ ∘ own)
  have hτ (i : Fin n ⊕ Fin q') : τ i = γ (owner i) := by cases i <;> rfl
  have hpos (i : Fin n ⊕ Fin q') :
      (out i + Z (owner i)) + referenceUV_imageDisplacement L (τ i) = out i + Z' (owner i) := by
    rw [hτ, add_assoc, ← himage]
  have hshift (v : V) (w : ℝ × ℝ) :
      (w + Z v) + (L * ((γ v).1 : ℝ), L * ((γ v).2 : ℝ)) = w + Z' v := by
    change (w + Z v) + referenceUV_imageDisplacement L (γ v) = _
    rw [add_assoc, ← himage]
  let test (v : (Fin n ⊕ Fin q') → ℝ × ℝ) := referenceUV_liftSign (referenceUV_wrapImages L j v) *
    F (referenceUV_wrapReanchor L j v)
  change test (fun i => (out i + Z (owner i)) + referenceUV_imageDisplacement L (τ i)) *
    referenceUV_markedDensity a id id e (nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
      (fun i => (x i + Z (a.blackVertex i)) +
        (L * ((γ (a.blackVertex i)).1 : ℝ), L * ((γ (a.blackVertex i)).2 : ℝ)))
      (fun i => (y i + Z (a.whiteVertex i)) +
        (L * ((γ (a.whiteVertex i)).1 : ℝ), L * ((γ (a.whiteVertex i)).2 : ℝ)))) u S H =
    pair Z at hx
  simp_rw [hpos, hshift] at hx
  exact hx

theorem nativeUVC3ShellHistory_jointTranslation
    {V : Type*} [Fintype V] [LinearOrder V] {q n q' d : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+n)) (ha : ∀ v, Even (a.words v).length)
    (hn : Even n) (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin q') (out : (Fin n ⊕ Fin q') → ℝ × ℝ) (own : Fin q' → V)
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (Z : V → ReferenceUVSquareTorus L) (t : ReferenceUVSquareTorus L) :
    let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) own
    let pair (z : V → ℝ × ℝ) :=
      let v := fun i => out i + z (owner i)
      let C := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
        (fun i => x i + z (a.blackVertex i)) (fun j => y j + z (a.whiteVertex j))
      (referenceUV_liftSign (referenceUV_wrapImages L j v) * F (referenceUV_wrapReanchor L j v)) *
        referenceUV_markedDensity a id id e C u S H
    pair (fun v => referenceUV_squareCellLift L (Z v + t)) =
      pair (fun v => referenceUV_squareCellLift L (Z v)) := by
  intro owner pair
  let z := fun v => referenceUV_squareCellLift L (Z v)
  let b := referenceUV_squareCellLift L t
  let z' := fun v => z v + b
  have hquot (v : V) : referenceUV_toSquareTorus L (referenceUV_squareCellLift L (Z v + t)) =
      referenceUV_toSquareTorus L (z' v) := by
    rw [referenceUV_squareCellLift_quotient]
    change Z v + t = referenceUV_toSquareTorus L (z v) + referenceUV_toSquareTorus L b
    rw [show referenceUV_toSquareTorus L (z v) = Z v from referenceUV_squareCellLift_quotient L _,
      show referenceUV_toSquareTorus L b = t from referenceUV_squareCellLift_quotient L _]
  have hLift := nativeUVC3ShellHistory_wrappedTest_eq_of_quotientTranslations
    a ha hn e u S H L hL M h χ ψ x y j out own F z'
    (fun v => referenceUV_squareCellLift L (Z v + t)) hquot
  change pair (fun v => referenceUV_squareCellLift L (Z v + t)) = pair z' at hLift
  change pair (fun v => referenceUV_squareCellLift L (Z v + t)) = pair z
  rw [hLift]
  let v (z : V → ℝ × ℝ) := fun i => out i + z (owner i)
  have hv (i : Fin n ⊕ Fin q') : v z' i = v z i + b := (add_assoc _ _ _).symm
  have hr : referenceUV_wrapReanchor L j (v z') = referenceUV_wrapReanchor L j (v z) := by
    funext i
    change referenceUV_squareCellLift L (referenceUV_toSquareTorus L (v z' i - v z' j)) = _
    rw [hv i, hv j, add_sub_add_right_eq_sub]
    rfl
  have hs : referenceUV_wrapImages L j (v z') = referenceUV_wrapImages L j (v z) := by
    funext i
    unfold referenceUV_wrapImages
    rw [hr, hv i, hv j, add_sub_add_right_eq_sub]
  have hc : nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
      (fun i => x i + z' (a.blackVertex i)) (fun i => y i + z' (a.whiteVertex i)) =
      nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
      (fun i => x i + z (a.blackVertex i)) (fun i => y i + z (a.whiteVertex i)) := by
    ext i k
    simp only [nativeUVC3ShellOccurrenceCovariance,
      Matrix.of_apply, z', ← add_assoc, add_sub_add_right_eq_sub]
  let C (z : V → ℝ × ℝ) := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
    (fun i => x i + z (a.blackVertex i)) (fun k => y k + z (a.whiteVertex k))
  change (referenceUV_liftSign (referenceUV_wrapImages L j (v z')) *
    F (referenceUV_wrapReanchor L j (v z'))) * referenceUV_markedDensity a id id e (C z') u S H =
    (referenceUV_liftSign (referenceUV_wrapImages L j (v z)) *
      F (referenceUV_wrapReanchor L j (v z))) * referenceUV_markedDensity a id id e (C z) u S H
  have hC : C z' = C z := hc
  rw [hr, hs, hC]

/-- Restoring all incoming translations cancels the lift signs against
the contracted and retained slots of the tested native history. -/
theorem nativeUVC3ShellHistory_restore_sign_cancel
    {V : Type*} [Fintype V] [LinearOrder V]
    {q n q' d : ℕ} (a : GaussianOccurrenceFamily V (q+q+n)) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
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
      let T := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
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
  have he := nativeUVC3ShellHistory_integral_add_slot_images a hn e u S H L hL M h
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

end TiltedIsing.Impl.Reference
