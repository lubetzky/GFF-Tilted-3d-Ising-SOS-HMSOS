-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksInheritedShellSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineSuffix
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineRemainderSeries

import TiltedIsing.Impl.RG.JetKernelSamplingTrimSeries
import Mathlib.Tactic

/-! # Signed reassembly of the recursively propagated marked addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

private def preparedIndexEquiv
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) :
    Unit ⊕ Unit ⊕ Unit ⊕ R.Ix ≃ (D.rootInput H (R.insert (D.oldLocal H))).Ix :=
  Equiv.refl _

private def markedBranchIndexEquiv {I J M : Type} (e : I ≃ J) :
    SingleMarkBranchIx I M ≃ SingleMarkBranchIx J M :=
  Equiv.sigmaCongrRight fun r =>
    (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
      ((Equiv.refl _).prodCongr (Equiv.piCongrRight fun _ : Fin (r + 1) => e)))

/-- The two descriptions of the marked address agree without identifying
any two ordered tuples. Only the ordinary sibling addresses are reindexed. -/
def KernelChart.inheritedMarkedStepEquiv
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) (I : Type) :
    SingleMarkStepIx R.Ix I ≃ EndpointMarkStepIx (D.rootInput H (R.insert (D.oldLocal H))).Ix I :=
  (Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (markedBranchIndexEquiv (preparedIndexEquiv D H R)))

private theorem preparedMarkChild_apply
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {I : Type} (K : I → JetKernel D.p) {r : ℕ} (slot : Fin (r + 1))
    (i : I) (siblings : Fin r → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) :
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let Q := D.rootInput H ((R.withMarked K).insert (D.oldLocal H))
    let e := preparedIndexEquiv D H R
    let e' := preparedIndexEquiv D H (R.withMarked K)
    (fun v => Q.term (e' (singleMarkChildren markPreparedOrdinary markPreparedDistinguished
      slot i siblings v))) =
      singleMarkChildren U.term (fun u => (K u).normalize (1 + KernelChart.z H))
        slot i (e ∘ siblings) := by
  intro U Q e e'
  have ho (a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) :
      Q.term (e' (markPreparedOrdinary a)) = U.term (e a) := by
    rcases a with u | u | u | a <;> rfl
  have hm : Q.term (e' (markPreparedDistinguished i)) = (K i).normalize (1 + KernelChart.z H) := rfl
  funext v
  cases v using Fin.succAboveCases slot with
  | x =>
    have he := congrArg (fun a => Q.term (e' a))
      (Fin.insertNth_apply_same (α := fun _ => Unit ⊕ Unit ⊕ Unit ⊕ (R.Ix ⊕ I))
        slot (markPreparedDistinguished i) (fun a => markPreparedOrdinary (siblings a)))
    exact he.trans (hm.trans (Fin.insertNth_apply_same (α := fun _ => JetKernel D.p) slot
      ((K i).normalize (1 + KernelChart.z H)) (fun a => U.term (e (siblings a)))).symm)
  | p v =>
    have he := congrArg (fun a => Q.term (e' a))
      (Fin.insertNth_apply_succAbove (α := fun _ => Unit ⊕ Unit ⊕ Unit ⊕ (R.Ix ⊕ I))
        slot (markPreparedDistinguished i) (fun a => markPreparedOrdinary (siblings a)) v)
    exact he.trans ((ho (siblings v)).trans (Fin.insertNth_apply_succAbove (α := fun _ => JetKernel D.p)
      slot ((K i).normalize (1 + KernelChart.z H)) (fun a => U.term (e (siblings a))) v).symm)

/-- The later-shell marked term is the prepared canonical single-child
replacement. This uses the original sibling factorial and the same local
preparation addresses on both charts. -/
theorem KernelChart.sineMarkedStep_eq_preparedMarkedContract
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {I : Type} (K : I → JetKernel D.p) (a : SingleMarkStepIx R.Ix I) :
    D.sineMarkedStep H R K a =
      (D.rootInput H (R.insert (D.oldLocal H))).endpointMarkedContract (D.pair H)
        (fun i => (K i).normalize (1 + KernelChart.z H)) (D.inheritedMarkedStepEquiv H R I a) := by
  cases a with
  | inl i =>
    simp only [KernelChart.sineMarkedStep, KernelChart.inheritedMarkedStepEquiv,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, KernelRoots.endpointMarkedContract, Sum.elim_inl]
  | inr a =>
    cases a with
    | inl a =>
      simp only [KernelChart.sineMarkedStep, KernelChart.inheritedMarkedStepEquiv,
        Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.refl_apply,
        KernelRoots.endpointMarkedContract, Sum.elim_inr, Sum.elim_inl, JetKernel.oneStepCanonicalSelf]
    | inr a =>
      obtain ⟨r, d, slot, i, siblings⟩ := a
      have hh := preparedMarkChild_apply D H R K slot i siblings
      simp only [KernelChart.sineMarkedStep, KernelChart.inheritedMarkedStepEquiv,
        Equiv.sumCongr_apply, Sum.map_inr, markedBranchIndexEquiv, Equiv.sigmaCongrRight_apply,
        Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
        KernelRoots.endpointMarkedContract, Sum.elim_inr]
      exact congrArg (fun L : Fin (r + 2) → JetKernel D.p =>
        (JetKernel.oneStepColorContraction (D.pair H) (r + 2) d L).smul ((r + 2).factorial : ℂ)⁻¹) hh

/-- Collapse the actual positive-shell marked addresses to the
canonical carry, unary and ordered child differential. -/
theorem KernelChart.sineMarkedStep_tsum_of_finiteMass
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {I : Type} (K : I → JetKernel D.p) {κ b s t ρ c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (D.pair H) κ s c₁ cΓ) (hb : 0 < b) (ht : 0 < t) (hρ : 0 < ρ) :
    let U := D.rootInput H (R.insert (D.oldLocal H))
    (∑' a, (U.term a).normAt κ b s) < ⊤ →
    (∑' i, ((K i).normalize (1 + KernelChart.z H)).normAt κ b s) < ⊤ →
    (∑' a, (D.sineMarkedStep H R K a).normAt κ ρ t) < ⊤ →
    JetKernel.tsum (D.sineMarkedStep H R K) =
      canonicalChildVariation (D.pair H) (JetKernel.tsum U.term)
        ((JetKernel.tsum K).normalize (1 + KernelChart.z H)) := by
  intro U hU hK hO
  let e := D.inheritedMarkedStepEquiv H R I
  let L (i : I) := (K i).normalize (1 + KernelChart.z H)
  let F := U.endpointMarkedContract (D.pair H) L
  have he (a : SingleMarkStepIx R.Ix I) : D.sineMarkedStep H R K a = F (e a) :=
    D.sineMarkedStep_eq_preparedMarkedContract H R K a
  have hF : (∑' a, (F a).normAt κ ρ t) < ⊤ := by
    rw [← e.tsum_eq]
    simpa only [← he] using hO
  have hs := U.endpointMarkedContract_tsum_of_finiteMass S hb ht hρ L hU hK hF
  have heq : JetKernel.tsum (D.sineMarkedStep H R K) = JetKernel.tsum F := by
    apply JetKernel.ext_value
    funext n α x
    simp only [jetKernelTree_tsum_value]
    rw [← e.tsum_eq (fun a => (F a).value n α x)]
    exact tsum_congr (fun a => congrArg (fun (L : JetKernel D.p) => L.value n α x) (he a))
  rw [heq, hs, ← JetKernel.normalize_tsum]

/-- The fixed chart trim preserves an absolutely convergent signed
kernel series at the outgoing scale. -/
theorem KernelChart.rem_tsum_of_sum_normAt_lt_top
    (D : KernelChart) {I : Type} (K : I → JetKernel D.p) (k : ℕ)
    (κ b : ℝ) (hκ : 0 < κ) (hb : 1 ≤ b)
    (hv : @JetSamplingKernel.Valid D.sampler D.shell k)
    (hK : (∑' a, (K a).normAt κ b (infraredScale D.shell k)) < ⊤) :
    JetKernel.tsum (fun i => D.rem k (K i)) = D.rem k (JetKernel.tsum K) := by
  cases hloc : D.loc with
  | sine => exact D.sineRem_tsum_of_sum_normAt_lt_top hloc K k κ b hκ hb hv hK
  | taylor =>
    simp only [KernelChart.rem, hloc]
    exact (@JetKernel.trim_tsum_of_sum_normAt_lt_top D.sampler I D.p K κ b (infraredScale D.shell k)
      hκ (zero_lt_one.trans_le hb) (div_pos D.shell.dStar.property (by positivity))
      hK D.shell k hv).symm

end TiltedIsing.Impl.RG.Packet3
