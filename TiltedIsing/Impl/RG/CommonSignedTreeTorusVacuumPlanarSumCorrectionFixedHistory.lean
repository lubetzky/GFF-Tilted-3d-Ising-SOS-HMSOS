-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionDatumMass
import Mathlib.Tactic

/-! # Absolute histories at arbitrary outgoing positions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- Translating all fields in a selected correction history preserves
its norm if the input children have the same norm after translation. -/
theorem vacuumPlanarCorrectionHistory_norm_translate_of_children
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (K K' : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (t : Pt)
    (hg : ∀ l b, g (l.1,l.2+t) (b.1,b.2+t) = g l b)
    (hK : ∀ i α x, ‖K' i α (fun j => x j+t)‖ = ‖K i α x‖)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (j : (Fin (q+q) → JetLeg × Pt) × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    ‖correctionRetainedHistoryRow a g K' α (fun k => x k+t)
      (fun k => ((j.1 k).1,(j.1 k).2+t),j.2)‖ =
      ‖correctionRetainedHistoryRow a g K α x j‖ := by
  let newWord (k : Fin (q+q)) := ((j.1 k).1,(j.1 k).2+t)
  let old := jetKernelOneStepOccurrences j.1 α x
  let new := jetKernelOneStepOccurrences newWord α (fun k => x k+t)
  have hnew (k : Fin (q+q+n)) : new k = ((old k).1,(old k).2+t) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
      simp only [newWord, new, old, jetKernelOneStepOccurrences, Fin.append_left, Fin.append_right]
  have hprod :
      ‖jetKernelOneStepInputProduct a K' new‖ =
      ‖jetKernelOneStepInputProduct a K old‖ := by
    simp only [jetKernelOneStepInputProduct, norm_prod, hnew]
    exact Finset.prod_congr rfl (fun i _ => hK i _ _)
  have hcov : jetKernelOneStepCovariance g newWord = jetKernelOneStepCovariance g j.1 := by
    ext l b
    exact hg _ _
  unfold correctionRetainedHistoryRow
  change ‖jetKernelOneStepDatumNormalization a * (jetKernelOneStepInputProduct a K' new *
    renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g newWord) j.2.1.val j.2.2.val)‖ = _
  simp only [norm_mul, hprod, hcov]
  rfl

/-- A rooted relative estimate controls the complete internal history
fiber of any outgoing word. Translate the outgoing fields, every source
position and every internal field by the same vector. -/
theorem vacuumPlanarCorrectionDatum_histories_summable_of_translate_and_rootedMass
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (K : (Fin m → Pt) → (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (hg : ∀ t l b, g (l.1,l.2+t) (b.1,b.2+t) = g l b)
    (hK : ∀ t marks i α x,
      ‖K (fun j => marks j + t) i α (fun j => x j + t)‖ = ‖K marks i α x‖)
    (κ : ℝ) {s : ℝ} (hs : 0 < s) (pin : Fin n)
    (marks : Fin m → Pt) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (h : Summable (correctionRootedHistoryMass a g K κ s pin)) :
    Summable (fun j => ‖correctionRetainedHistoryRow a g (K marks) α x j‖) := by
  let t := -x pin
  let z : CorrectionRetainedWord pin m :=
    (⟨fun j => (α j,x j+t), add_neg_cancel _⟩, fun j => marks j+t)
  let J := (Fin (q+q) → JetLeg × Pt) × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let shift : JetLeg × Pt ≃ JetLeg × Pt := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight t)
  let e : J ≃ J := Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) shift) (Equiv.refl _)
  let row (j : J) := ‖correctionRetainedHistoryRow a g (K marks) α x j‖
  let shifted (j : J) :=
    ‖correctionRetainedHistoryRow a g (K z.2) (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val) j‖
  have hshifted : Summable shifted := by
    simpa only [shifted, Equiv.Perm.one_def, Equiv.coe_refl, Function.comp_id] using
      vacuumPlanarCorrectionDatum_histories_summable_of_rootedMass a g K κ hs pin z 1
        (by simpa only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply] using h)
  have hrow (j : J) : shifted (e j) = row j :=
    vacuumPlanarCorrectionHistory_norm_translate_of_children a g (K marks) (K z.2) t
      (hg t) (hK t marks) α x j
  exact (e.summable_iff.mpr hshifted).congr hrow

end TiltedIsing.Impl.RG.Packet3

