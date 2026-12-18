-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryFiber
import Mathlib.Tactic

/-! # Summability of the signed low-test values -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- The contracted and sampled absolute masses supply summability of the
signed differences on the original history index. This allows regrouping
those differences by Wick histories before reading the cumulant
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_adaptedTest_summable_of_masses
    {ι : Type*} {n : ℕ} (D : AdaptedInfraredCutoffData) (j : ℕ)
    (y : ι → Fin n → ℤ × ℤ) (slot : Fin n) (source : ℤ × ℤ)
    (original centered : ι → ℂ) (weight : (Fin n → ℤ × ℤ) → ℝ)
    (hw : ∀ x, 1 ≤ weight x) :
    let K (t : ℤ × ℤ) :=
      shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement t)
    let update (i : ι) (t : ℤ × ℤ) := Function.update (y i) slot t
    let a (i : ι) := original i - centered i
    let sample (u : ι × (ℤ × ℤ)) :=
      centered u.1 * (K (y u.1 slot - u.2) - K (source - u.2))
    let A (i : ι) := weight (y i) * ‖a i‖
    let B (u : ι × (ℤ × ℤ)) := weight (update u.1 u.2) * ‖sample u‖
    Summable A → Summable B →
    ∀ (α : Fin n → Fin 4) (m : Fin n → JetMultiIndex) {R : ℝ}
      (φ : (i : Fin n) → JetLowFunction R (α i)),
      R ≤ Real.pi →
      ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi →
      (∀ᵐ q ∂(φ slot).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      let test (x : Fin n → ℤ × ℤ) := ∏ i, ((φ i).jet (m i)).value (jetShellSite (x i))
      Summable (fun i => original i * test (y i) - centered i * test (update i source)) := by
  intro K update a sample A B hA hB α m R φ hR hmargin hφ test
  let b := ∏ i, ∫ q, ‖((φ i).jet (m i)).density q‖ ∂((φ i).jet (m i)).spectralMeasure
  have hb : 0 ≤ b := Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  have hbound (x : Fin n → ℤ × ℤ) : ‖test x‖ ≤ b := by
    rw [show test x = ∏ i, ((φ i).jet (m i)).value (jetShellSite (x i)) from rfl, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => ((φ i).jet (m i)).norm_value_le _)
  have hTestMass (z : ℂ) (x : Fin n → ℤ × ℤ) :
      ‖z * test x‖ ≤ (weight x * ‖z‖) * b := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) (hw x)) hb)
  have h1 : Summable (fun i => a i * test (y i)) :=
    ((hA.mul_right b).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => hTestMass (a i) (y i))).of_norm
  have h2 : Summable (fun u : ι × (ℤ × ℤ) => sample u * test (update u.1 u.2)) :=
    ((hB.mul_right b).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun u => hTestMass (sample u) (update u.1 u.2))).of_norm
  refine (h1.add h2.prod).congr ?_
  intro i
  change a i * test (y i) + (∑' t, sample (i, t) * test (update i t)) = _
  have hrow := sourceRGRetainedHistory_test_sub_eq_of_adaptedCutoff D j (y i) slot source
    α m φ hR hmargin hφ (original i) (centered i)
  change HasSum (fun t => sample (i, t) * test (update i t))
    (original i * test (y i) - centered i * test (update i source) - a i * test (y i)) at hrow
  rw [hrow.tsum_eq]
  abel

/-- The restricted signed Wick test series is summable on each
retained word, without taking absolute values before the centering
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRetainedWickFiber_test_summable_of_summable
    {ι : Type*} {r q n : ℕ} (D : AdaptedInfraredCutoffData) (j : ℕ) (κ : ℝ) (hκ : 0 ≤ κ)
    (g : JetKernelOneStepPairingData D.shell.p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (history : ι → JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : ι → Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (factor : ι → ℂ)
    (contracted : Fin (q + q + n)) (hc : contracted.val < q + q)
    (slot : Fin n) (source : ℤ × ℤ) (α : Fin n → JetLeg) :
    let retained := sourceRetainedBlock q n
    let y (i : ι) := fun l => (z i (retained l)).2
    let jet (i : ι) := fun l => (z i (retained l)).1
    let center (i : ι) := Function.update (z i) contracted ((z i contracted).1, source)
    let both (i : ι) :=
      Function.update (center i) (retained slot) ((center i (retained slot)).1, source)
    let value (i : ι) (u : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      let h := history i
      factor i * sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val
        (fun b w => g.value (u (sourceBlackBlock q n b)) (u (sourceWhiteBlock q n w)))
    let K (t : ℤ × ℤ) :=
      shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement t)
    let weight (x : Fin n → ℤ × ℤ) :=
      jetPositionWeight κ (infraredScale D.shell j) (Fin.cons source x)
    let A (i : ι) := weight (y i) * ‖value i (z i) - value i (center i)‖
    let B (u : ι × (ℤ × ℤ)) := weight (Function.update (y u.1) slot u.2) *
      ‖value u.1 (center u.1) * (K (y u.1 slot - u.2) - K (source - u.2))‖
    Summable A → Summable B →
    ∀ {R : ℝ} (φ : (l : Fin n) → JetLowFunction R (α l).1),
      R ≤ Real.pi →
      ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi →
      (∀ᵐ k ∂(φ slot).spectralMeasure, k ∈ jetAdaptedLowRegion D j) →
      let test (x : Fin n → ℤ × ℤ) := ∏ l, ((φ l).jet (α l).2).value (jetShellSite (x l))
      Summable (fun i : {i // jet i = α} =>
        value i.val (z i.val) * test (y i.val) - value i.val (both i.val) *
          test (fun l => (both i.val (retained l)).2)) := by
  classical
  intro retained y jet center both value K weight A B hA hB
  let I := {i // jet i = α}
  let lift : I × (ℤ × ℤ) → ι × (ℤ × ℤ) := fun u => (u.1.val, u.2)
  have hinj : Function.Injective lift := by
    intro u v huv
    exact Prod.ext (Subtype.ext (congrArg Prod.fst huv)) (congrArg (fun x : ι × (ℤ × ℤ) => x.2) huv)
  have hwt (x : Fin n → ℤ × ℤ) : 1 ≤ weight x := by
    unfold weight jetPositionWeight
    exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hAF := hA.subtype {i | jet i = α}
  have hBF := hB.comp_injective hinj
  intro R φ hR hmargin hφ test
  have htest := sourceRGRetainedHistory_adaptedTest_summable_of_masses D j
    (fun i : I => y i.val) slot source (fun i : I => value i.val (z i.val))
    (fun i : I => value i.val (center i.val)) weight hwt hAF hBF
      (fun l => (α l).1) (fun l => (α l).2) φ hR hmargin hφ
  have heq (i : I) :
      value i.val (both i.val) = value i.val (center i.val) ∧
        (fun l => (both i.val (retained l)).2) = Function.update (y i.val) slot source := by
    obtain ⟨hb, hw, _, hy⟩ :=
      sourceRGRetainedHistory_centeredAssignment (z i.val) contracted slot hc source
    refine ⟨?_, hy⟩
    dsimp only [value]
    apply congrArg (factor i.val * ·)
    apply congrArg (sourceShellHistoryValue (history i.val).1.val
      a.blackVertex a.whiteVertex (history i.val).2.val)
    funext b w
    exact congrArg₂ g.value (congrFun hb b) (congrFun hw w)
  simpa only [(fun i : I => (heq i).1), (fun i : I => (heq i).2)] using htest

end TiltedIsing.Impl.RG
