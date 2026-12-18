-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistorySigns
public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
import all TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistorySigns
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns

/-! # Pulling the signed wraps back through the native shell histories -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem nativeUVC3ShellMarkedDensity_add_images
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) (a b : Fin q → ℤ × ℤ) :
    referenceUV_markedDensity A id id e
      (nativeUVC3ShellOccurrenceCovariance L hL h M χ χ'
        (fun i => x i + referenceUV_imageDisplacement L (a i))
        (fun i => y i + referenceUV_imageDisplacement L (b i))) u S H =
      ((∏ i, referenceDensityTorusImageSign (a i)) *
        ∏ j, referenceDensityTorusImageSign (b j)) *
        referenceUV_markedDensity A id id e
          (nativeUVC3ShellOccurrenceCovariance L hL h M χ χ' x y) u S H := by
  let C := nativeUVC3ShellOccurrenceCovariance L hL h M χ χ' x y
  let C' := nativeUVC3ShellOccurrenceCovariance L hL h M χ χ'
    (fun i => x i + referenceUV_imageDisplacement L (a i))
    (fun i => y i + referenceUV_imageDisplacement L (b i))
  let F := (∏ i, referenceDensityTorusImageSign (a i)) *
    ∏ j, referenceDensityTorusImageSign (b j)
  let K := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  have hcontract :
      contractionCovarianceProduct C' H *
        (∫ s in K, (wickResidualMatrix S A.blackVertex A.whiteVertex C' s H).det) =
      F * (contractionCovarianceProduct C H *
        ∫ s in K, (wickResidualMatrix S A.blackVertex A.whiteVertex C s H).det) := by
    simp only [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s _
    have hC : C' = twistMatrix (referenceDensityTorusImageSign ∘ a)
        (referenceDensityTorusImageSign ∘ b) C :=
      shellOccurrence_add_images L hL M h χ χ' x y a b
    refine referenceUV_bbfContraction_mul_endpointFactors S H A.blackVertex A.whiteVertex
      C C' (referenceDensityTorusImageSign ∘ a) (referenceDensityTorusImageSign ∘ b) ?_ s
    intro i j
    rw [hC]
    simp only [twistMatrix, Matrix.of_apply, Function.comp_apply]
  change referenceUV_markedDensity A id id e C' u S H =
    F * referenceUV_markedDensity A id id e C u S H
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  rw [mul_assoc (A.wickSign * (contractionHistorySign H : ℂ)), hcontract]
  ring

/-- The contracted and retained endpoint signs together give the sign of
the full incoming word, including after integration over translations. -/
theorem nativeUVC3ShellHistory_integral_add_slot_images
    {V Y : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Y]
    {q n q' d : ℕ} (a : GaussianOccurrenceFamily V (q+q+n)) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin q') (out : (Fin n ⊕ Fin q') → ℝ × ℝ) (own : Fin q' → V)
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (γ : Fin (q+q+n) → ℤ × ℤ) (γsource : Fin q' → ℤ × ℤ)
    (μ : Measure Y) (Z : Y → V → ℝ × ℝ) :
    let A (i : Fin q) := γ (Fin.castAdd n (Fin.castAdd q i))
    let B (i : Fin q) := γ (Fin.castAdd n (Fin.natAdd q i))
    let E := Sum.elim (fun i : Fin n => γ (Fin.natAdd (q+q) i)) γsource
    let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) own
    let tested (x' y' : Fin q → ℝ × ℝ) (out' : (Fin n ⊕ Fin q') → ℝ × ℝ) (z : V → ℝ × ℝ) :=
      let o := fun i => out' i + z (owner i)
      let C := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
        (fun i => x' i + z (a.blackVertex i)) (fun i => y' i + z (a.whiteVertex i))
      (referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)) *
        referenceUV_markedDensity a id id e C u S H
    (∫ t, tested (fun i => x i + referenceUV_imageDisplacement L (A i))
        (fun i => y i + referenceUV_imageDisplacement L (B i))
        (fun i => out i + referenceUV_imageDisplacement L (E i)) (Z t) ∂μ) =
      (∏ i, referenceDensityTorusImageSign (γ i)) * ∫ t, tested x y out (Z t) ∂μ := by
  intro A B E owner tested
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  let X (i : Fin q) := x i + Z t (a.blackVertex i)
  let Y (i : Fin q) := y i + Z t (a.whiteVertex i)
  let o (i : Fin n ⊕ Fin q') := out i + Z t (owner i)
  let o' (i : Fin n ⊕ Fin q') := o i + referenceUV_imageDisplacement L (E i)
  let C (X Y : Fin q → ℝ × ℝ) := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ X Y
  let D (X Y : Fin q → ℝ × ℝ) := referenceUV_markedDensity a id id e (C X Y) u S H
  let test (x : (Fin n ⊕ Fin q') → ℝ × ℝ) :=
    referenceUV_liftSign (referenceUV_wrapImages L j x) * F (referenceUV_wrapReanchor L j x)
  have hshift (x y : ℝ × ℝ) (g : ℤ × ℤ) :
      x + referenceUV_imageDisplacement L g + y = x + y + referenceUV_imageDisplacement L g := by
    abel
  have hterm : tested (fun i => x i + referenceUV_imageDisplacement L (A i))
      (fun i => y i + referenceUV_imageDisplacement L (B i))
      (fun i => out i + referenceUV_imageDisplacement L (E i)) (Z t) =
      test o' * D (fun i => X i + referenceUV_imageDisplacement L (A i))
        (fun i => Y i + referenceUV_imageDisplacement L (B i)) := by
    simp only [tested, o', o, X, Y, D, C, test, hshift]
  have hx : D (fun i => X i + referenceUV_imageDisplacement L (A i))
      (fun i => Y i + referenceUV_imageDisplacement L (B i)) =
      ((∏ i, referenceDensityTorusImageSign (A i)) *
        ∏ i, referenceDensityTorusImageSign (B i)) * D X Y :=
    nativeUVC3ShellMarkedDensity_add_images a e u S H L hL M h χ ψ X Y A B
  have hw := referenceUV_wrapSign_add_images_of_even L hn j o 0 E
  have hp := referenceUV_wrapReanchor_add_images L j o 0 E
  simp only [add_zero] at hw hp
  change referenceUV_liftSign (referenceUV_wrapImages L j o') =
    referenceUV_liftSign E * referenceUV_liftSign (referenceUV_wrapImages L j o) at hw
  change referenceUV_wrapReanchor L j o' = referenceUV_wrapReanchor L j o at hp
  have htest : test o' = referenceUV_liftSign E * test o := by
    simp only [test, hp, hw, mul_assoc]
  have hprod : (∏ i, referenceDensityTorusImageSign (γ i)) =
      ((∏ i, referenceDensityTorusImageSign (A i)) *
        ∏ i, referenceDensityTorusImageSign (B i)) * referenceUV_liftSign E := by
    rw [Fin.prod_univ_add, Fin.prod_univ_add (a := q) (b := q)]
    rfl
  rw [hterm, hx, htest, hprod]
  change _ = _ * (test o * D X Y)
  ring

/-- A signed input wrap contributes one character at each incoming slot.
The rooted history can then be evaluated on its original planar inputs. -/
theorem nativeUVC3ShellHistory_integral_wrap_incoming
    {V Y : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Y]
    {q n q' d : ℕ} (a : GaussianOccurrenceFamily V (q+q+n)) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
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
      let T := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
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
  exact nativeUVC3ShellHistory_integral_add_slot_images a hn e u S H L hL M h
    χ ψ (fun i => field v (b i)) (fun i => field v (w i)) j (out v)
    (fun i => (src i).1) F γ γsrc μ Z

end TiltedIsing.Impl.Reference
