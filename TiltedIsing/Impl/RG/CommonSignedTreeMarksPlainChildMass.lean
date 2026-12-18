-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksIncomingMass
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentBudget

import Mathlib.Tactic

/-! # Marked incoming mass with ordinary child kernels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem sineWickCovariance_none
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l m : JetLeg × Pt) :
    sineWickCovariance g none none l m = g l m := by
  simp [sineWickCovariance, sineWickWeight, sineWickSite]

private theorem pinnedOrdinaryChild {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ b s : ℝ) (hb : 0 < b) (hs : 0 < s)
    (hK : wickJoinedNormAt K κ b s < ⊤)
    {m : ℕ} (hm : 2 ≤ m) (pivot : Fin m) (mask : (Fin m → JetLeg) → Prop) (w : Fin m → JetLeg) :
    let A (y : {y : Fin m → JetLeg × Pt // (y pivot).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun j => (y.val j).2))) *
        ‖if mask (fun j => (y.val j).1) ∧ (fun j => (y.val j).1) = w then
          (K.rescaleJets s).value m (fun j => (y.val j).1) (fun j => (y.val j).2)
        else 0‖
    Summable A ∧ (∑' y, A y) = if mask w then wickChildLabelBudget K κ s w else 0 := by
  obtain ⟨v, rfl⟩ : ∃ v, m = v + 2 := ⟨m - 2, by omega⟩
  have hf := wickChildLabelSlice_lt_top_of_joinedNormAt_lt_top K κ b s hb hs hK v w
  exact wickChildPinnedLabel_summable_of_slice_lt_top K κ s pivot mask w hf

/-- At a complete label with ordinary children, the original pinned
slices control the marked coefficient mass. This includes a single
child, where only a signed residual cofactor can contribute. -/
theorem wickMarkedCompleteCoefficient_incomingMass_le_of_plainChildren [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ R η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) (η * c₁) (η * cΓ))
    (hS : S.HasDisplacementBound R) (hT : T.HasDisplacementBound R) (hR : 0 < R) (hη : 0 < η)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin (q + q + (n + 1)) → JetLeg)
    (hdeg : ∀ i, 2 ≤ (d.words i).length) :
    let s := infraredScale D k
    (∀ i, wickJoinedNormAt (K i) κ b s < ⊤) →
    let L i := fun j => α ((d.words i).get j)
    let B i := if mask i (L i) then wickChildLabelBudget (K i) κ s (L i) else 0
    (∑ o, ENNReal.ofReal ((4 / 5 : ℝ) ^ q) *
      wickSineCompleteRetainedMass κ s (wickSineMarkedCompleteCoefficient d h g dg s o mask K α)) ≤
      ENNReal.ofReal (250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) * ∏ i, B i) := by
  intro s hK w B
  let L (i : Fin (r + 1)) : Option (WickSineLeaf d i) := none
  have hfin i : (K i).FiniteAt κ b s :=
    (wickNormAt_le_joinedNormAt _ _ _ _ hκ S.scale_pos.le).trans_lt (hK i)
  have hpinned (i : Fin (r + 1)) :=
    pinnedOrdinaryChild (K i) κ b s hb S.scale_pos (hK i) (hdeg i) (pivot i) (mask i) (w i)
  have hline {G : JetKernelOneStepPairingData p} {c G₀ : ℝ}
      (P : JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c G₀) (l m : JetLeg) :
      let F (x : Pt) := ‖sineWickCovariance G.value none none (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
      Summable F ∧ (∑' x, F x) ≤ (c / s) * s ^ l.2.order * s ^ m.2.order := by
    dsimp only
    simp_rw [sineWickCovariance_none]
    refine ⟨P.line_summable l m, (P.line_bound l m).trans_eq ?_⟩
    rw [pow_add]
    ring
  have hmass := wickSineMarkedCompleteCoefficient_incomingMass_le_of_rows D k hκ S T
    hS hT hR hη d h root pivot hpin mask K L α q le_rfl B hb hfin hdeg
    (fun _ _ he => by cases he) (fun _ _ he => by cases he)
    (fun i j => by
      simpa only [L, wickSineAxis, Option.bind_none, Option.elim_none, one_mul] using hline S _ _)
    (fun i j => by
      simpa only [L, wickSineAxis, Option.bind_none, Option.elim_none, one_mul] using hline T _ _)
    (fun i => by
      have hl : wickCompleteLabelsEquiv d α i = w i := rfl
      simpa only [L, wickSinePivot, Option.elim_none, wickSineCenteredInput,
        wickCompleteLabelMask, hl, jetKernelOneStepMaskedInput] using (hpinned i).1)
    (fun i => by
      have hl : wickCompleteLabelsEquiv d α i = w i := rfl
      simpa only [L, wickSinePivot, Option.elim_none, wickSineCenteredInput,
        wickCompleteLabelMask, hl, jetKernelOneStepMaskedInput] using (hpinned i).2.le)
    rfl
  simpa only [L, Option.elim_none, Finset.prod_const_one, mul_one] using hmass

end TiltedIsing.Impl.RG.Packet3
