-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
public import TiltedIsing.Impl.RG.TorusFirstStepImageJointBudget

/-! # Closing all images of a signed BBF tree coefficient -/

public section

open MeasureTheory
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Assemble the tree-line products, the assigned external-line products,
and the signed residual image integral for one BBF coordinate summand.
Both closing rules act on the same image. The exterior ordering factor
and the contraction signs remain outside the lift sums. -/
theorem torusFirstStep_bbfCoordinateSummand_hasSum_of_jointImages
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) (C : Matrix (Fin q) (Fin q) ℂ)
    (e : Fin t → GeneratorSpace d) (U : Finset (Fin (2 * d)))
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length)
    (label : Fin t → Fin (2 * d)) {A B I : Type*}
    (fast : A → ℂ) (ext : B → ℂ) (W : A × B → ℝ)
    (residual : A × B → I → ℂ) (w : A × B → I → ℝ)
    (torusClosed planarClosed : A × B → I → Prop)
    (planar : A × B → ℂ) (R : ℝ)
    (hW : ∀ p, 1 ≤ W p) (hw : ∀ p k, 1 ≤ w p k)
    (hline : Summable (fun p => W p * ‖fast p.1 * ext p.2‖))
    (hfast : HasSum fast (contractionCovarianceProduct C h))
    (hext : HasSum ext (∏ j, e j (label j)))
    (habs : ∀ p, Summable (fun k => w p k * ‖residual p k‖) ∧
      (∑' k, w p k * ‖residual p k‖) ≤ R)
    (hT : ∀ p, HasSum (fun k => if torusClosed p k then residual p k else 0)
      (∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex C s h).det))
    (hP : ∀ p, HasSum (fun k => if planarClosed p k then residual p k else 0) (planar p)) :
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1))
    let line (p : A × B) := fast p.1 * ext p.2
    let value (i : Σ _ : A × B, I) := factor * (line i.1 * residual i.1 i.2)
    let mass (i : Σ _ : A × B, I) := W i.1 * w i.1 i.2 * ‖value i‖
    HasSum (fun i => if torusClosed i.1 i.2 then value i else 0)
      (torusFirstStepBBFCoordinateSummand a C e U S h label) ∧
    HasSum (fun i => if planarClosed i.1 i.2 then value i else 0)
      (factor * ∑' p, line p * planar p) ∧
    Summable mass ∧ (∑' i, mass i) ≤ ‖factor‖ * ((∑' p, W p * ‖line p‖) * R) := by
  intro factor line value mass
  let D := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S a.blackVertex a.whiteVertex C s h).det
  have hL : Summable (fun p => ‖line p‖) := hline.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
    le_mul_of_one_le_left (norm_nonneg _) (hW p)
  have hb := torusFirstStep_jointLift_budget line residual W w R
    (fun p => zero_le_one.trans (hW p)) (fun p i => zero_le_one.trans (hw p i)) hline habs
  have hs : Summable (fun i : Σ _ : A × B, I => ‖line i.1 * residual i.1 i.2‖) :=
    hb.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun i =>
      le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (hW i.1) (hw i.1 i.2))
  have htorus := torusFirstStep_jointLift_hasSum_of_residualRows line residual
    torusClosed (fun _ => D) hs hT
  have hplanar := torusFirstStep_jointLift_hasSum_of_residualRows line residual planarClosed planar hs hP
  have hsign : factor * (∑' p, line p * D) =
      torusFirstStepBBFCoordinateSummand a C e U S h label := by
    rw [tsum_mul_right, ← hfast.summable.tsum_mul_tsum hext.summable hL.of_norm,
      hfast.tsum_eq, hext.tsum_eq]
    unfold torusFirstStepBBFCoordinateSummand
    dsimp only [factor, D]
    ring
  have hp : mass = fun i : Σ _ : A × B, I =>
      ‖factor‖ * (W i.1 * w i.1 i.2 * ‖line i.1 * residual i.1 i.2‖) := by
    funext i
    simp only [mass, value, norm_mul, mul_left_comm ‖factor‖]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [value, mul_ite, mul_zero, hsign] using htorus.mul_left factor
  · simpa only [value, mul_ite, mul_zero] using hplanar.mul_left factor
  · rw [hp, tsum_mul_left]
    exact ⟨hb.1.mul_left _, mul_le_mul_of_nonneg_left hb.2 (norm_nonneg _)⟩

end TiltedIsing.Impl.RG
