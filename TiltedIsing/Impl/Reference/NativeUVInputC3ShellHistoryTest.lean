-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryIncomingWrap
import TiltedIsing.Impl.RG.ReferencePlanarRestoredHistoryPair

/-! # The native finite-band history as a bounded test of its incoming positions -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- One marked BBF density, tested after signed re-anchoring of the output. -/
@[expose] noncomputable def nativeUVC3ShellHistoryTest
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) : ℂ :=
  let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let field (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
  let out := Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i))
      (fun i => v (src i).1 (.inr (src i).2))
  let T := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
    (fun i => field (b i)) (fun i => field (w i))
  (referenceUV_liftSign (referenceUV_wrapImages L j out) * F (referenceUV_wrapReanchor L j out)) *
    referenceUV_markedDensity a id id e T u S H

/-- A finite-band history paired with a bounded measurable output test
is itself measurable and bounded on the independent input positions. -/
theorem nativeUVC3ShellHistoryTest_measurable_bounded
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (hS : S ∈ wickSpanningTrees)
    (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    let G := nativeUVC3ShellHistoryTest a e u S H L hL M h χ ψ f g pick src j F
    Measurable G ∧ ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C := by
  classical
  intro E
  let X := ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ
  let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let field (x : X) (k : Fin (q+q+n)) := x (pick k).1 (.inl (pick k).2)
  let T (x : X) := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
    (fun i => field x (b i)) (fun i => field x (w i))
  let o (x : X) := Sum.elim (fun i : Fin n => field x (Fin.natAdd (q+q) i))
    (fun i => x (src i).1 (.inr (src i).2))
  let D (C : Fin q → Fin q → ℂ) := referenceUV_markedDensity a id id e (Matrix.of C) u S H
  have hd : Continuous D :=
    referenceUV_markedDensity_continuous a e u (fun C => Matrix.of C)
      (fun i l => (continuous_apply l).comp (continuous_apply i)) S hS H
  have hf (k : Fin (q+q+n)) : Measurable (fun x : X => field x k) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have ht : Measurable (fun x : X => fun i l => T x i l) := Measurable.of_eval fun i =>
    Measurable.of_eval fun l => by
      simp only [T, nativeUVC3ShellOccurrenceCovariance,
        Matrix.of_apply]
      split_ifs
      · have hcont : Continuous (nativeUVC3FiniteShellKernel L hL M h (χ i)) := by
          unfold nativeUVC3FiniteShellKernel referenceDensityTorusRawFourierPhase
          fun_prop
        exact hcont.neg.measurable.comp ((hf (b i)).sub (hf (w l)))
      · exact measurable_const
  have ho : Measurable o := Measurable.of_eval fun i => by
    cases i with
    | inl i => exact hf (Fin.natAdd (q+q) i)
    | inr i => exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  refine ⟨(((measurable_of_countable referenceUV_liftSign).comp
    ((referenceUV_wrapImages_measurable L j).comp ho)).mul
      (hF.comp ((referenceUV_wrapReanchor_measurable L j).comp ho))).mul (hd.measurable.comp ht), ?_⟩
  let cap (ω : Bool) : ℝ := ‖((L : ℂ)^2)⁻¹‖ *
    ∑ k ∈ nativeUVC3ShellActive L hL M h,
      ‖nativeUVC3ShellPropagator h ω (referenceDensityShellMomentum L k.1)‖
  let R := max (cap true) (cap false)
  have hR : 0 ≤ R := (by unfold cap; positivity : 0 ≤ cap true).trans (le_max_left _ _)
  have hband (ω : Bool) (x : ℝ × ℝ) : ‖nativeUVC3FiniteShellKernel L hL M h ω x‖ ≤ R := by
    have hcap : cap ω ≤ R := by cases ω <;> simp [R]
    refine le_trans ?_ hcap
    unfold nativeUVC3FiniteShellKernel cap
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      (norm_nonneg _)
    rw [norm_mul]
    have he : ‖Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x)‖ = 1 := by
      rw [Complex.norm_exp]
      simp [referenceDensityTorusRawFourierPhase]
    rw [he, mul_one]
  have hnorm (x : X) : ‖(fun i l => T x i l : Fin q → Fin q → ℂ)‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro l
    simp only [T, nativeUVC3ShellOccurrenceCovariance,
      Matrix.of_apply]
    split_ifs
    · rw [norm_neg]
      exact hband _ _
    · simpa using hR
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin q → Fin q → ℂ) R).bddAbove_image hd.norm.continuousOn
  refine ⟨B*C, fun x => ?_⟩
  have hn₀ : ‖referenceUV_liftSign (referenceUV_wrapImages L j (o x))‖ = 1 := by
    apply (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) zero_le_one).mp
    rw [ofReal_norm, ENNReal.ofReal_one]
    exact referenceUV_liftSign_enorm _
  have hd₀ : ‖D (fun i l => T x i l)‖ ≤ C :=
    hC ⟨_, by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm x, rfl⟩
  change ‖(referenceUV_liftSign (referenceUV_wrapImages L j (o x)) *
    F (referenceUV_wrapReanchor L j (o x))) * D (fun i l => T x i l)‖ ≤ B*C
  rw [norm_mul, norm_mul, hn₀, one_mul]
  exact mul_le_mul (hB _) hd₀ (norm_nonneg _) ((norm_nonneg (F (fun _ => 0))).trans (hB _))

theorem nativeUVC3ShellHistoryTest_add
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (owner_place : ∀ k, a.owner k = (pick k).1)
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (z : Fin (r+1) → ℝ × ℝ) :
    let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let field (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
    let srcPos (i : Fin q') := v (src i).1 (.inr (src i).2)
    let out := Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i)) srcPos
    let own := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) (fun i => (src i).1)
    let o := fun i => out i + z (own i)
    let D := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
      (fun i => field (b i) + z (a.blackVertex i)) (fun i => field (w i) + z (a.whiteVertex i))
    nativeUVC3ShellHistoryTest a e u S H L hL M h χ ψ f g pick src j F
        (fun i k => v i k + z i) =
      (referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)) *
        referenceUV_markedDensity a id id e D u S H := by
  intro b w field srcPos out own o D
  have ho : Sum.elim
      (fun i : Fin n => field (Fin.natAdd (q+q) i) + z (pick (Fin.natAdd (q+q) i)).1)
      (fun i => srcPos i + z (src i).1) = fun i => out i + z (own i) := by
    funext i
    cases i with
    | inl i => exact congrArg (fun x => field (Fin.natAdd (q+q) i) + z x) (owner_place _).symm
    | inr i => rfl
  simp only [nativeUVC3ShellHistoryTest, o]
  change (_ * _) * referenceUV_markedDensity a id id e _ u S H = _
  rw [ho]
  have hD : nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
      (fun i => field (b i) + z (pick (b i)).1) (fun i => field (w i) + z (pick (w i)).1) = D := by
    dsimp only [D, GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex, b, w]
    simp only [owner_place]
  rw [hD]

end TiltedIsing.Impl.Reference
