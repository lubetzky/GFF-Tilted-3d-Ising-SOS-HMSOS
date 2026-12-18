-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryFiber
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryAssembly
import Mathlib.Tactic

/-! # Two-contracted Wick subtraction at a fixed output jet word -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- When both marked legs are contracted, the signed centered difference
acts at the original retained sites and jet word. Its absolute mass is
spent once, with the same fiber convention as the one-retained sector
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGContractedWickFiber_output_of_summable
    {ι : Type*} {q n : ℕ} (z : ι → Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (value : ι → (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) → ℂ)
    (first second : Fin (q + q + n)) (hf : first.val < q + q) (hs : second.val < q + q)
    (source : ℤ × ℤ) (α : Fin n → JetLeg)
    (weight : (Fin n → ℤ × ℤ) → ℝ) (hw : ∀ x, 1 ≤ weight x) :
    let retained := sourceRetainedBlock q n
    let y (i : ι) (l : Fin n) := (z i (retained l)).2
    let jet (i : ι) (l : Fin n) := (z i (retained l)).1
    let moved (i : ι) := Function.update (z i) first ((z i first).1, source)
    let centered (i : ι) :=
      Function.update (moved i) second ((moved i second).1, source)
    let A (i : ι) := weight (y i) * ‖value i (z i) - value i (centered i)‖
    Summable A →
    ∃ W : (Fin n → ℤ × ℤ) → ℂ,
      (Summable (fun x => weight x * ‖W x‖) ∧
        (∑' x, weight x * ‖W x‖) ≤ ∑' i : {i // jet i = α}, A i.val) ∧
      ∀ (test : (Fin n → ℤ × ℤ) → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖test x‖ ≤ B) →
        HasSum (fun x => W x * test x)
          (∑' i : {i // jet i = α}, (value i (z i) * test (y i) - value i (centered i) *
            test (fun l => (centered i (retained l)).2))) := by
  intro retained y jet moved centered A hA
  let I := {i // jet i = α}
  obtain ⟨hW, htest⟩ := sourceRGRetainedOutputKernel_assembly_of_summable
    (fun i : I => y i.val) (fun i : I => value i.val (z i.val) - value i.val (centered i.val))
    weight hw (hA.subtype {i | jet i = α})
  refine ⟨_, hW, ?_⟩
  intro test B hB ht
  have heq (i : I) : (fun l => (centered i.val (retained l)).2) = y i.val := by
    funext l
    exact congrArg Prod.snd (congrFun
      (sourceRGContractedHistory_centeredAssignment (z i.val) first second hf hs source) l)
  simpa only [sub_mul, heq] using htest test hB ht

end TiltedIsing.Impl.RG
