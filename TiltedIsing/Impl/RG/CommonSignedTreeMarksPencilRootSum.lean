-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilRoots
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksInheritedChartSum

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSignedSum
import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
import Mathlib.Tactic

/-! # Signed reassembly of the varied production prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Once the ordinary occurrence norms on the pencil have been bounded,
their signed sum reassembles the production action at every visited shell.
The literal trim transports the same sum into the next production input. -/
theorem KernelChart.primitivePencilRootOut_sum_of_finiteMass
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (u : ℂ) (θ : ℕ → ℂ)
    (J : ℕ) {κ b ρ : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b) (hρ : 0 < ρ)
    (hStep : ∀ j ≤ J,
      let H : Hist j := fun i => h i.val
      let s := infraredScale D.shell j
      let t := infraredScale D.shell (j + 1)
      let V' := V.add (K.smul u)
      let g := D.primitivePencilPair h dg θ
      let U := D.rootInput H (D.pairedRootFull V' h g j)
      let O := D.pairedRootOut V' h g j
      (∃ c₁ cΓ : ℝ, Nonempty (JetKernelTreeShellControl (g j) κ s c₁ cΓ)) ∧
      @JetSamplingKernel.Valid D.sampler D.shell (j + 1) ∧
      (∑' i, (U.term i).normAt κ ρ s) < ⊤ ∧
      (∑' i, (O.term i).normAt κ ρ t) < ⊤ ∧
      (∑' i, (O.term i).normAt κ b t) < ⊤ ∧
      (∑' i, (D.rem (j + 1) (O.term i)).normAt κ b t) < ⊤) :
    ∀ j ≤ J,
      let O := D.pairedRootOut (V.add (K.smul u)) h (D.primitivePencilPair h dg θ) j
      let B := D.primitivePencilAction V K h dg u θ j
      JetKernel.tsum O.term = B ∧
        (∀ n a x, HasSum (fun i => (O.term i).value n a x) (B.value n a x)) ∧
        (∀ n a x, HasSum (fun i => (D.rem (j + 1) (O.term i)).value n a x)
          ((D.rem (j + 1) B).value n a x)) := by
  let V' := V.add (K.smul u)
  let g := D.primitivePencilPair h dg θ
  let H (j : ℕ) : Hist j := fun i => h i.val
  let U (j : ℕ) := D.rootInput (H j) (D.pairedRootFull V' h g j)
  let O (j : ℕ) := D.pairedRootOut V' h g j
  let B (j : ℕ) := D.primitivePencilAction V K h dg u θ j
  let X : ℕ → JetKernel D.p
    | 0 => V'
    | j + 1 => D.next (H (j + 1)) (B j)
  have hB (j : ℕ) :
      B j = (jetKernelCanonicalIntegration (fun _ => g j)).integration 0 (D.input (H j) (X j)) := by
    cases j <;> rfl
  have hX (j : ℕ) (hprev : ∀ k, j = k + 1 →
      ∀ n a x, HasSum (fun i => (D.rem (k + 1) ((O k).term i)).value n a x)
        ((D.rem (k + 1) (B k)).value n a x)) :
      JetKernel.tsum (U j).term = D.input (H j) (X j) := by
    cases j with
    | zero => exact D.initialRootInput_tsum V' (H 0)
    | succ k =>
      let R := (O k).map (D.rem (k + 1))
      let L := D.oldLocal (H (k + 1))
      let W := R.insert L
      have hp n a x := hprev k rfl n a x
      have hr : JetKernel.tsum R.term = D.rem (k + 1) (B k) := by
        apply JetKernel.ext_value
        funext n a x
        exact (hp n a x).tsum_eq
      have hW : JetKernel.tsum W.term = X (k + 1) :=
        (R.insert_tsum_of_summable L (fun n a x => (hp n a x).summable)).trans
          (congrArg (JetKernel.add L) hr)
      have hWs n a x : Summable (fun i => (W.term i).value n a x) := by
        have he : (fun i => (W.term i).value n a x) =
            Sum.elim (fun _ : Unit => L.value n a x) (fun i => (R.term i).value n a x) := by
          funext i
          cases i <;> rfl
        rw [he]
        exact Summable.sum _ (hasSum_fintype _).summable (hp n a x).summable
      change JetKernel.tsum (D.rootInput (H (k + 1)) W).term = _
      rw [D.rootInput_tsum_of_summable _ _ hWs, hW]
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    obtain ⟨⟨c₁, cΓ, ⟨S⟩⟩, hv, hU, hOρ, hOb, hR⟩ := hStep j hj
    have ht : 0 < infraredScale D.shell (j + 1) :=
      div_pos D.shell.dStar.property (by positivity)
    have hIn := hX j (fun k hk => by
      have hlt : k < j := by omega
      exact (ih k hlt (hlt.le.trans hj)).2.2)
    have hOut : JetKernel.tsum (O j).term = B j := by
      have he := (U j).contract_tsum_of_finiteMass (g j) S hρ ht hU hOρ
      exact he.trans ((congrArg (fun A => (jetKernelCanonicalIntegration
        (fun _ => g j)).integration 0 A) hIn).trans (hB j).symm)
    have hRem := (D.rem_tsum_of_sum_normAt_lt_top (O j).term (j + 1) κ b hκ hb hv hOb).trans
      (congrArg (D.rem (j + 1)) hOut)
    refine ⟨hOut, ?_, ?_⟩
    · intro n a x
      change HasSum (fun i => ((O j).term i).value n a x) ((B j).value n a x)
      rw [← hOut]
      exact (jetKernelTree_coefficient_summable_all (O j).term κ b _ (zero_lt_one.trans_le hb)
        ht hOb n a x).hasSum
    · intro n a x
      change HasSum (fun i => (D.rem (j + 1) ((O j).term i)).value n a x)
        ((D.rem (j + 1) (B j)).value n a x)
      rw [← hRem]
      exact (jetKernelTree_coefficient_summable_all (fun i => D.rem (j + 1) ((O j).term i)) κ b _
        (zero_lt_one.trans_le hb) ht hR n a x).hasSum

end TiltedIsing.Impl.RG.Packet3
