-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledRestoredHaar
import all TiltedIsing.Impl.Reference.LabelledRestoredHaar
import all TiltedIsing.Impl.Reference.SelectedCenteredPinnedPair
import Mathlib.Tactic

/-! # Signed native histories with retained periodic source slots -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem mixedWrap_translate {t s : ℕ} (T : ℝ) [Fact (0 < T)]
    (anchor : Fin t ⊕ Fin s) (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ)
    (y : (Fin t ⊕ Fin s) → ℝ × ℝ) (v : ℝ × ℝ) :
    referenceUV_liftSign (referenceUV_wrapImages T anchor (fun i => y i + v)) *
        F (referenceUV_wrapReanchor T anchor (fun i => y i + v)) =
      referenceUV_liftSign (referenceUV_wrapImages T anchor y) *
        F (referenceUV_wrapReanchor T anchor y) := by
  have hwrap : referenceUV_wrapReanchor T anchor (fun i => y i + v) =
      referenceUV_wrapReanchor T anchor y := by
    unfold referenceUV_wrapReanchor referenceUV_relativeTorusPositions
    simp only [Function.comp_def, add_sub_add_right_eq_sub]
  have himage : referenceUV_wrapImages T anchor (fun i => y i + v) =
      referenceUV_wrapImages T anchor y := by
    funext i
    unfold referenceUV_wrapImages
    rw [hwrap, add_sub_add_right_eq_sub]
  rw [himage, hwrap]

/-- The test of an occupied history on the restored C.3 carrier.
The retained coordinates carry the wrap character in Wick order.
The test is relative to the specified retained occurrence. -/
@[expose] noncomputable def nativeMixedLabelledRestoredWordTest
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) : ℂ :=
  let T := packet7InitialRadius D/2*L
  let pos k := y (pick k).1 (.inl (pick k).2)
  let out := Sum.elim (pos ∘ Sum.inr ∘ Sum.inr)
    (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let K := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
    (pos ∘ Sum.inl) (pos ∘ Sum.inr ∘ Sum.inl)
    (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
    (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)
  (referenceUV_liftSign (referenceUV_wrapImages T anchor out) *
    F (referenceUV_wrapReanchor T anchor out)) * referenceUV_markedDensity A id id e K u S H

/-- Shifting an original slot by its period image contributes its
fermion sign, independently of whether it survives or is contracted. -/
theorem nativeMixedLabelledRestoredWordTest_add_images
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ} (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) (k : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℤ × ℤ) :
    let T := packet7InitialRadius D / 2 * L
    let word := nativeMixedLabelledRestoredWordTest D g j L A e u S H pick χ ψ dirs keepSource anchor F
    word (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, ∏ l, referenceDensityTorusImageSign (k i (.inl l))) * word y := by
  intro T word
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  let pos p := y (pick p).1 (.inl (pick p).2)
  let γ p := k (pick p).1 (.inl (pick p).2)
  let pos' p := pos p + referenceUV_imageDisplacement T (γ p)
  let out (z : Fin q ⊕ (Fin q ⊕ Fin t) → ℝ × ℝ)
      (J : Fin s → ℝ × ℝ) := Sum.elim (z ∘ Sum.inr ∘ Sum.inr) J
  let J l := y (keepSource l).1 (.inr (keepSource l).2)
  let J' l := J l + referenceUV_imageDisplacement T (k (keepSource l).1 (.inr (keepSource l).2))
  let ε : Fin t ⊕ Fin s → ℤ × ℤ := Sum.elim (γ ∘ Sum.inr ∘ Sum.inr)
    (fun l => k (keepSource l).1 (.inr (keepSource l).2))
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
  have hout : out pos' J' = fun i => out pos J i + referenceUV_imageDisplacement T (ε i) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => rfl
  have htest : test (out pos' J') = referenceUV_liftSign ε * test (out pos J) := by
    unfold test
    rw [hout]
    have hp := referenceUV_wrapReanchor_add_images T anchor (out pos J) 0 ε
    have hs := referenceUV_wrapSign_add_images_of_even T ht anchor (out pos J) 0 ε
    simp only [add_zero] at hp hs
    rw [hp, hs, mul_assoc]
  have hProd : ((∏ i, B i) * ∏ i, W i) * referenceUV_liftSign ε =
      ∏ i, ∏ l, referenceDensityTorusImageSign (k i (.inl l)) := by
    let v (p : Σ i, Fin (f i)) := referenceDensityTorusImageSign (k p.1 (.inl p.2))
    change ((∏ i, v (pick (.inl i))) * ∏ i, v (pick (.inr (.inl i)))) *
        (∏ i, v (pick (.inr (.inr i)))) = _
    calc
      _ = ∏ i, v (pick i) := by simp only [Fintype.prod_sum_type, mul_assoc]
      _ = _ := (pick.prod_comp v).trans (Fintype.prod_sigma' (fun i l =>
        referenceDensityTorusImageSign (k i (.inl l))))
  change test (out pos' J') * referenceUV_markedDensity A id id e (K pos') u S H =
    _ * (test (out pos J) * referenceUV_markedDensity A id id e (K pos) u S H)
  rw [htest, projectedMarkedDensity_mul_endpointFactors A e u S H _ _ B W hK, ← hProd]
  ring

/-- For a signed history with even incoming blocks, multiplying the
restored readout by the free Haar area exactly cancels the common
translation. All the incoming coefficient measures are paired in the
original signed charts. The two transformation laws are used before
integrating the resulting pinned test. -/
theorem centeredMixedHistory_pair_eq_pinned
    {n : ℕ} {f src : Fin (n+1) → ℕ} (hEven : ∀ i, Even (f i))
    (T : ℝ) [Fact (0 < T)] (hT : 0 < T) (root : Fin (n+1))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (F : (∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) → ℂ)
    (hF : Measurable F) (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (hImage : ∀ y (k : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, ∏ l, referenceDensityTorusImageSign (k i (.inl l))) * F y)
    (hTrans : ∀ y (t : ℝ × ℝ), F (fun i l => y i l + t) = F y) :
    let I := {i : Fin (n+1) // i ≠ root}
    let Z (z : I → ReferenceUVSquareTorus T) (i : Fin (n+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let M := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ y, F y ∂[M; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (U i))]) =
      ∫ᵛ y, (∫ z, (T : ℂ)^2 * F (fun i l => y i l + Z z i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T))))
        ∂[M; referenceUV_coefficientProduct U] := by
  classical
  intro I Z M
  rw [referencePlanar_restoredCoefficientProduct_complexPair T U F hF B hB]
  congr 1
  funext y
  let G := ReferenceUVSquareTorus T
  let φ (z : Fin (n+1) → G) := F (fun i l => y i l + referenceUV_squareCellLift T (z i))
  have hφ : Measurable φ :=
    hF.comp (Measurable.of_eval fun i => Measurable.of_eval fun l =>
      measurable_const.add ((referenceUV_squareCellLift_measurable T).comp (measurable_pi_apply i)))
  have hsign (z : Fin (n+1) → G) :
      F (fun i => referenceUV_restoreLift T (z i, y i)) *
        (∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i,y i))) = φ z := by
    let k (i : Fin (n+1)) := referenceUV_restoreLiftImages T (z i, y i)
    have hlift : (fun i => referenceUV_restoreLift T (z i,y i)) =
        fun i l => y i l + referenceUV_squareCellLift T (z i) +
          referenceUV_imageDisplacement T (k i l) := by
      funext i l
      exact referenceUV_restoreLift_apply_eq_add_image T (z i,y i) l
    let e : ℂ := ∏ i, ∏ l : Fin (f i), referenceDensityTorusImageSign (k i (.inl l))
    have he : (∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i,y i))) = e := by
      simp [e, k, referenceUV_liftSign]
    have he2 : e^2 = 1 := by
      simp only [e, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ =>
        Finset.prod_eq_one fun l _ => referenceUV_imageSign_sq _
    rw [hlift, hImage (fun i l => y i l + referenceUV_squareCellLift T (z i)) k, he]
    change (e * φ z) * e = φ z
    rw [mul_right_comm, ← pow_two, he2, one_mul]
  have htrans (z : Fin (n+1) → G) (t : G) : φ (fun i => z i + t) = φ z := by
    let v (i : Fin (n+1)) := referenceUV_squareCellLift T (z i) + referenceUV_squareCellLift T t
    let k (i : Fin (n+1)) := referenceUV_liftImageIndex T (v i)
      (referenceUV_squareCellLift T (z i+t))
    have hlift (i : Fin (n+1)) : referenceUV_squareCellLift T (z i+t) =
        v i + referenceUV_imageDisplacement T (k i) := by
      apply referenceUV_add_image_of_quotient_eq
      rw [referenceUV_squareCellLift_quotient]
      have hAdd (a b : ℝ × ℝ) : referenceUV_toSquareTorus T (a+b) =
          referenceUV_toSquareTorus T a + referenceUV_toSquareTorus T b :=
        Prod.ext (AddCircle.coe_add T a.1 b.1) (AddCircle.coe_add T a.2 b.2)
      dsimp only [v]
      rw [hAdd, referenceUV_squareCellLift_quotient, referenceUV_squareCellLift_quotient]
    have himage : (fun i l => y i l + referenceUV_squareCellLift T (z i+t)) =
        fun i l => y i l + v i + referenceUV_imageDisplacement T (k i) := by
      funext i l
      simp only [hlift, add_assoc]
    change F (fun i l => y i l + referenceUV_squareCellLift T (z i+t)) = φ z
    rw [himage, hImage (fun i l => y i l + v i) (fun i _ => k i),
      Finset.prod_eq_one (fun i _ => even_image_product (hEven i) (k i)), one_mul]
    simpa only [v, add_assoc] using
      hTrans (fun i l => y i l + referenceUV_squareCellLift T (z i))
        (referenceUV_squareCellLift T t)
  simp_rw [hsign]
  rw [referencePlanar_squareTorus_integral_eq_area_mul_pinned T hT root φ hφ B
    (fun _ => hB _) htrans, ← integral_const_mul]

private theorem mixedRestoredWordTest_translate
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) (v : ℝ × ℝ) :
    let word := nativeMixedLabelledRestoredWordTest D g j L A e u S H pick χ ψ dirs keepSource anchor F
    word (fun i l => y i l + v) = word y := by
  intro word
  let T := packet7InitialRadius D / 2 * L
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let pos (k : Fin q ⊕ (Fin q ⊕ Fin t)) (y : Y) := y (pick k).1 (.inl (pick k).2)
  let out (y : Y) := Sum.elim (fun i => pos (.inr (.inr i)) y)
    (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let C y := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
    (fun i => pos (.inl i) y) (fun i => pos (.inr (.inl i)) y)
    (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
    (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)
  have hO : out (fun i l => y i l + v) = fun l => out y l + v := by
    funext l
    rcases l with l | l
    · rfl
    · rfl
  have hCv : C (fun i l => y i l + v) = C y := by
    ext i l : 1
    simp only [C, pos, nativeOrdinaryLabelledPlacementCovariance, Matrix.of_apply,
      nativeOrdinaryOccurrenceJet_contract_units D g hL j, add_sub_add_right_eq_sub]
  let J z := referenceUV_liftSign (referenceUV_wrapImages T anchor z) *
    F (referenceUV_wrapReanchor T anchor z)
  change J (out (fun i l => y i l + v)) *
    referenceUV_markedDensity A id id e (C (fun i l => y i l + v)) u S H =
    J (out y) * referenceUV_markedDensity A id id e (C y) u S H
  rw [hO, hCv]
  exact congrArg (· * referenceUV_markedDensity A id id e (C y) u S H)
    (mixedWrap_translate T anchor F (out y) v)

private theorem mixedRestoredWordTest_measurable_bounded
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B) :
    let word := nativeMixedLabelledRestoredWordTest D g j L A e u S H pick χ ψ dirs keepSource anchor F
    Measurable word ∧ ∃ M, ∀ y, ‖word y‖ ≤ M := by
  intro word
  let T := packet7InitialRadius D/2*L
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let pos (k : Fin q ⊕ (Fin q ⊕ Fin t)) (y : Y) := y (pick k).1 (.inl (pick k).2)
  let out (y : Y) := Sum.elim (fun i => pos (.inr (.inr i)) y)
    (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let du (i : Fin q) := dirs (pick (.inl i)).1 (pick (.inl i)).2
  let dv (i : Fin q) := dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2
  let bs (y : Y) (i : Fin q) := pos (.inl i) y
  let ws (y : Y) (i : Fin q) := pos (.inr (.inl i)) y
  let bw (y : Y) := (bs y, ws y)
  let K (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :=
    nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ p.1 p.2 du dv
  let C := K ∘ bw
  let H₀ (C : Fin q → Fin q → ℂ) := referenceUV_markedDensity A id id e (Matrix.of C) u S H
  let test y := referenceUV_liftSign (referenceUV_wrapImages T anchor y) *
    F (referenceUV_wrapReanchor T anchor y)
  have hpos (i : Fin q ⊕ (Fin q ⊕ Fin t)) : Continuous (pos i) :=
    (continuous_apply _).comp (continuous_apply _)
  have hbw : Continuous bw :=
    (continuous_pi fun i => hpos (.inl i)).prodMk (continuous_pi fun i => hpos (.inr (.inl i)))
  have hK (i l : Fin q) : Continuous (fun p => K p i l) :=
    continuous_nativeOrdinaryLabelledPlacementCovariance D g j hL χ ψ du dv i l
  have hC (i l : Fin q) : Continuous (fun y : Y => C y i l) := (hK i l).comp hbw
  have hH₀ : Continuous H₀ := referenceUV_markedDensity_continuous A e u Matrix.of
    (fun i l => (continuous_apply l).comp (continuous_apply i)) S hS H
  have hCont : Continuous (fun y : Y => H₀ (C y)) :=
    hH₀.comp (continuous_pi fun i => continuous_pi (hC i))
  have hOut : Measurable out := Measurable.of_eval fun i => by
    rcases i with i | i
    · exact (hpos _).measurable
    · change Measurable (fun y : Y => y (keepSource i).1 (.inr (keepSource i).2))
      exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hTest : Measurable test :=
    ((measurable_of_countable referenceUV_liftSign).comp (referenceUV_wrapImages_measurable _ _)).mul
      (hF.comp (referenceUV_wrapReanchor_measurable _ _))
  have hMeas : Measurable (fun y : Y => test (out y) * H₀ (C y)) :=
    (hTest.comp hOut).mul hCont.measurable
  have hEntry (i l : Fin q) : ∃ Γ : ℝ, ∀ y : Y, ‖C y i l‖ ≤ Γ := by
    obtain ⟨K, hK⟩ := labelledCovariance_entry_bounded D g j hL χ ψ du dv i l
    exact ⟨K, fun y => hK (bs y) (ws y)⟩
  obtain ⟨B₀, hh⟩ := exists_norm_bound_of_matrix_entries C hEntry H₀ hH₀
  have hnorm (y : (Fin t ⊕ Fin s) → ℝ × ℝ) : ‖test y‖ ≤ B := by
    have hsign : ‖referenceUV_liftSign (referenceUV_wrapImages T anchor y)‖ = 1 := by
      simpa only [toReal_enorm, ENNReal.toReal_one] using
        congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_wrapImages T anchor y))
    simpa only [test, norm_mul, hsign, one_mul] using hB (referenceUV_wrapReanchor T anchor y)
  refine ⟨hMeas, B * B₀, fun y => ?_⟩
  change ‖test (out y) * H₀ (C y)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (hnorm _) (hh y) (norm_nonneg _) ((norm_nonneg _).trans (hnorm (out y)))

/-- The common Haar translation can be removed for the actual restored
covariance and every bounded measurable even-degree retained test.
The original signed input measures remain in the pairing. -/
theorem nativeMixedLabelledRestoredWordTest_pair_eq_pinned
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ} (hEven : ∀ i, Even (f i)) (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (root : Fin (r+1))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := packet7InitialRadius D / 2 * L
    let word := nativeMixedLabelledRestoredWordTest D g j L A e u S H pick χ ψ dirs keepSource anchor F
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → ReferenceUVSquareTorus T) (i : Fin (r+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let M := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ y, word y ∂[M; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (U i))]) =
      ∫ᵛ y, (∫ z, (T : ℂ)^2 * word (fun i l => y i l + Z z i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T))))
        ∂[M; referenceUV_coefficientProduct U] := by
  intro T word I Z M
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  obtain ⟨hMeas, B₀, hBound⟩ := mixedRestoredWordTest_measurable_bounded
    D g j L hL A e u S hS H pick χ ψ dirs keepSource anchor F hF B hB
  exact centeredMixedHistory_pair_eq_pinned hEven T hT root U word hMeas B₀ hBound
    (nativeMixedLabelledRestoredWordTest_add_images ht D g j L hL A e u S H pick χ ψ dirs keepSource anchor F)
    (mixedRestoredWordTest_translate D g j L hL A e u S H pick χ ψ dirs keepSource anchor F)

private theorem mixedRestoredWordTest_add_vertex_images
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ} (hEven : ∀ i, Even (f i)) (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) (z : Fin (r+1) → ℝ × ℝ)
    (k : Fin (r+1) → ℤ × ℤ) :
    let T := packet7InitialRadius D / 2 * L
    let word := nativeMixedLabelledRestoredWordTest D g j L A e u S H pick χ ψ dirs keepSource anchor F
    word (fun i l => y i l + (z i + referenceUV_imageDisplacement T (k i))) =
      word (fun i l => y i l + z i) := by
  intro T word
  have h := nativeMixedLabelledRestoredWordTest_add_images ht D g j L hL A e u S H
    pick χ ψ dirs keepSource anchor F (fun i l => y i l + z i) (fun i _ => k i)
  dsimp only at h
  rw [Finset.prod_eq_one (fun i _ => even_image_product (hEven i) (k i)), one_mul] at h
  simpa only [add_assoc] using h

/-- The pinned restored test is the same signed history in coherent
central tree coordinates. This holds for every positive even retained
degree and uses the actual black and white offsets of the selected
lines. -/
theorem nativeMixedLabelledRestoredWordTest_pinned_eq_central
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ} (hEven : ∀ i, Even (f i)) (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :
    let T := packet7InitialRadius D/2*L
    let G := ReferenceUVSquareTorus T
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hJ := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J hJ root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let off (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let Z (z : I → G) (v : Fin (r+1)) := if hv : v ≠ root then z ⟨v,hv⟩ else 0
    let P (z : I → ℝ × ℝ) :=
      continuumTreeTranslation root (fun i => J.dist i root) p
        (renormalizedAnchorParent_decreases J hJ root) fwd 0 z off
    let central := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2))
    let word := nativeMixedLabelledRestoredWordTest D g j L A e u S H.2.val pick χ ψ dirs keepSource anchor F
    let test (z : Fin (r+1) → ℝ × ℝ) := word (fun i l => y i l + z i)
    (∫ z : I → G, test (fun i => referenceUV_squareCellLift T (Z z i))
      ∂Measure.pi (fun _ : I => (volume : Measure G))) =
      ∫ z : I → ℝ × ℝ in central, test (P z) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))) := by
  intro T G S J hJ I p k b w off fwd Z P central word test
  let rank (i : Fin (r+1)) := J.dist i root
  have hr (i : Fin (r+1)) (hi : i ≠ root) : rank root < rank i := by
    simp only [rank, SimpleGraph.dist_self]
    exact hJ.pos_dist_of_ne hi
  have hp := renormalizedAnchorParent_decreases J hJ root
  have hWord : Measurable word := (mixedRestoredWordTest_measurable_bounded
    D g j L hL A e u S H.1.property H.2.val pick χ ψ dirs keepSource anchor F hF B hB).1
  let shift (z : Fin (r+1) → ℝ × ℝ) (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) :=
    y i l + z i
  have hSlot (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) : Measurable (fun z => shift z i l) :=
    measurable_const.add (measurable_pi_apply i)
  have hShift : Measurable shift :=
    Measurable.of_eval fun i => Measurable.of_eval (hSlot i)
  have hTest : Measurable (word ∘ shift) :=
    Measurable.comp (g := word) (f := shift) hWord hShift
  have hImage (z : Fin (r+1) → ℝ × ℝ) (k : Fin (r+1) → ℤ × ℤ) :
      (word ∘ shift) (fun i => z i + referenceUV_imageDisplacement T (k i)) = (word ∘ shift) z :=
    mixedRestoredWordTest_add_vertex_images hEven ht D g j L hL A e u S H.2.val
      pick χ ψ dirs keepSource anchor F y z k
  exact integral_projectedTest_central T root rank hr p hp off fwd (word ∘ shift) hTest hImage

end TiltedIsing.Impl.Reference.Packet7R1
