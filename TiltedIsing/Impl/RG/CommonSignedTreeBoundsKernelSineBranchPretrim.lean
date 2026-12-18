-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchExterior
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchComponent

import Mathlib.Tactic

/-! # Actual component pre-trim mass with the canonical assignment count -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The complete-label branching count bounds the pre-trim norm
of the actual signed, exterior-projected component. The exterior
average, field and sibling factorial, the old-unit ratio, and the
assignment multiplicity appear on the same component. -/
theorem KernelChart.sineComponent_pretrimMass_le_of_joined [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p) (gap : ℕ),
        JetSamplingKernel.Valid D.shell (j + 1 + (gap + 1)) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance (D.oldUnitPair H).value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ {r q m : ℕ} [Nontrivial (Fin (r + 1))]
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m))
            (hm : 2 ≤ m)
            (heven : ∀ i, Even (d.words i).length)
            (_hdeg : ∀ i, 2 ≤ (d.words i).length)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (⟨0, by omega⟩ : Fin m))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
            (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
            (ζ : ℂ),
        let K i := D.sineInputComponent H R (a i) (u i)
        let A (i : Fin (r + 1)) (word : Fin (d.words i).length → JetLeg) :=
          (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
            (if mask i word then D.sineComponentLabelBudget H R (a i) (u i) κ s word else 0)
        let W := b ^ m * (s / 2) ^ ((m : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (m / 2)‖ *
          ‖((r + 1).factorial : ℂ)⁻¹‖ *
          (‖jetKernelOneStepDatumNormalization d‖ / (m.factorial : ℝ))
        let C₀ := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r
        let N := (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim d.blackVertex d.whiteVertex j = v})) : ℝ)
        let o := ((JetKernel.oneStepMaskedContraction (D.oldUnitPair H) d hm heven mask K).smul
          ((r + 1).factorial : ℂ)⁻¹).normalize ζ
        (wickJoinedReweight o κ s).pretrimNorm κ b s ≤
          if Nonempty (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) then
            ENNReal.ofReal (W * (N * (C₀ * ∏ i, ∑ word, A i word))) else 0 := by
  obtain ⟨cap, hcap, hbound⟩ := KernelChart.sineComponent_completeLabelSum_le_of_joined
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D j H R gap hvalid s c₁ cΓ radius b S hS hr hs hb hR hline r q m _ d hm
  obtain ⟨n, rfl⟩ : ∃ n, m = (n + 1) + 1 := ⟨m - 2, by omega⟩
  intro heven hdeg root pivot hpin mask a u ζ K A W C₀ N o
  have hfin i : (K i).FiniteAt κ b s :=
    D.sineInputComponent_finiteAt_of_joined H R κ b s hκ.le S.scale_pos hR (a i) (u i)
  have H₁ := sineBranch_pretrim_le_completeLabelSum_of_finite d S mask K hκ.le hb hfin
    hdeg heven root pivot hpin ζ
  have H₂ := (hbound D H R gap hvalid S hS hr hs hb hR hline d hdeg root pivot hpin mask a u
    0 (fun _ => 1) (fun _ => by simp)).1
  have hW : 0 ≤ W := by
    have hs' := S.scale_pos
    dsimp only [W]
    positivity
  by_cases h : Nonempty (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
  · rw [ite_eq_left h]
    exact H₁.trans ((mul_le_mul_right H₂ (ENNReal.ofReal W)).trans_eq (ENNReal.ofReal_mul hW).symm)
  · rw [ite_eq_right h]
    haveI : IsEmpty (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) := not_nonempty_iff.mp h
    exact H₁.trans (by simp)

end TiltedIsing.Impl.RG.Packet3
