-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Summing the signed marked defect over all quotient words -/

public section

namespace TiltedIsing.Impl.Transfer

/-- A signed comparison on each quotient fiber gives the comparison
after readout and summation over all quotient words. The readout is
constant on a fiber, and the defect stays signed until the sum is
formed. A finite history label can be included in both carriers.
This is the reindexing used in the proof of Lemma 5.47 [`lem:one-insertion-rg`]. -/
theorem witnessEndpoint_sum_signedDefect_of_fibers {Z W : Type*} [Fintype Z]
    (project : W → Z) (readout torus : Z → ℂ) (planar defect : W → ℂ)
    (hs : ∀ z, Summable (fun w : {w // project w = z} => ‖defect w.val‖))
    (heq : ∀ z, torus z - (∑' w : {w // project w = z}, planar w.val) =
      ∑' w : {w // project w = z}, defect w.val) :
    let D := fun w => readout (project w) * defect w
    Summable (fun w => ‖D w‖) ∧
      (∑ z, readout z * (torus z - ∑' w : {w // project w = z}, planar w.val)) =
        ∑' w, D w := by
  intro D
  let E := Equiv.sigmaFiberEquiv project
  let G (p : Σ z, {w // project w = z}) := readout p.1 * defect p.2.val
  have hG : ∀ z, Summable (fun w : {w // project w = z} => ‖G ⟨z,w⟩‖) := by
    intro z
    simpa only [G, norm_mul] using (hs z).mul_left ‖readout z‖
  have hnorm : Summable (fun p => ‖G p‖) :=
    (summable_sigma_of_nonneg (fun p => norm_nonneg (G p))).mpr
      ⟨hG, Summable.of_finite⟩
  have hE (p : Σ z, {w // project w = z}) : D (E p) = G p := by
    change readout (project p.2.val) * defect p.2.val = readout p.1 * defect p.2.val
    rw [p.2.property]
  have hcomp : (fun p => ‖D (E p)‖) = (fun p => ‖G p‖) := funext (fun p => congrArg norm (hE p))
  refine ⟨E.summable_iff.mp ?_, ?_⟩
  · change Summable (fun p => ‖D (E p)‖)
    rwa [hcomp]
  · calc
      _ = ∑ z, ∑' w : {w // project w = z}, G ⟨z,w⟩ := by
        apply Finset.sum_congr rfl
        intro z _
        simp only [G, heq z, tsum_mul_left]
      _ = ∑' p, G p := by rw [hnorm.of_norm.tsum_sigma, tsum_fintype]
      _ = _ := (tsum_congr hE).symm.trans (E.tsum_eq D)

end TiltedIsing.Impl.Transfer
