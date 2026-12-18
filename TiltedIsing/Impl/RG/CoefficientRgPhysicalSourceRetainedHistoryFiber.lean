-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryOutput
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryAssignment
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredHistory
import Mathlib.Tactic

/-! # Signed one-retained Wick subtraction at a fixed output jet word -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- Restrict the contracted and sampled masses to the same retained jet
word and assemble a single lattice representative. The bound only spends
the mass in that word’s fiber. The input multiplier
can carry the Wick sign, the endpoint coefficients and the engineering
factor. The signed action uses the actual two moves to the source site
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedWickFiber_output_of_summable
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
    ∃ W : (Fin n → ℤ × ℤ) → ℂ,
      (Summable (fun x => weight x * ‖W x‖) ∧
        (∑' x, weight x * ‖W x‖) ≤
          (∑' i : {i // jet i = α}, A i.val) +
            (∑' u : {i // jet i = α} × (ℤ × ℤ), B (u.1.val, u.2))) ∧
      ∀ {R : ℝ} (φ : (l : Fin n) → JetLowFunction R (α l).1),
        R ≤ Real.pi →
        ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi →
        (∀ᵐ k ∂(φ slot).spectralMeasure, k ∈ jetAdaptedLowRegion D j) →
        let test (x : Fin n → ℤ × ℤ) := ∏ l, ((φ l).jet (α l).2).value (jetShellSite (x l))
        HasSum (fun x => W x * test x)
          (∑' i : {i // jet i = α},
            (value i (z i) * test (y i) - value i (both i) *
              test (fun l => (both i (retained l)).2))) := by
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
  obtain ⟨W, ⟨hW, hle⟩, htest⟩ := sourceRGRetainedHistory_adaptedOutput_of_summable D j
    (fun i : I => y i.val) slot source (fun i : I => value i.val (z i.val))
    (fun i : I => value i.val (center i.val)) weight hwt hAF hBF
  refine ⟨W, ⟨hW, hle⟩, ?_⟩
  intro R φ hR hmargin hφ test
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
  simpa only [(fun i : I => (heq i).1), (fun i : I => (heq i).2)] using
    htest (fun l => (α l).1) (fun l => (α l).2) φ hR hmargin hφ

/-- Summing the exact fiber budgets over retained jet words spends each
contracted and sampled mass once (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRetainedWickFiber_mass_hasSum
    {ι L X : Type*} (jet : ι → L) (A : ι → ℝ) (B : ι × X → ℝ)
    (hA : Summable A) (hB : Summable B) :
    HasSum (fun α =>
      (∑' i : {i // jet i = α}, A i.val) +
        (∑' u : {i // jet i = α} × X, B (u.1.val, u.2)))
      ((∑' i, A i) + ∑' u, B u) := by
  have h := (hA.hasSum.tsum_fiberwise jet).add
    (hB.hasSum.tsum_fiberwise (fun u => jet u.1))
  refine h.congr_fun fun α => congrArg₂ (· + ·) rfl ?_
  let fiber : ({i // jet i = α} × X) ≃ {u : ι × X // jet u.1 = α} :=
    { toFun := fun u => ⟨(u.1.val, u.2), u.1.property⟩
      invFun := fun u => (⟨u.val.1, u.property⟩, u.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact fiber.tsum_eq (fun u => B u.val)

end TiltedIsing.Impl.RG
