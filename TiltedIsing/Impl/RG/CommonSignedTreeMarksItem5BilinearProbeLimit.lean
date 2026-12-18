-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearMajorant
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ContractObservations

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveField
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredStepChange
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionBilinear

/-! # The positive-shell bilinear observation on the common exhaustion -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- At a positive shell the production carry at zero jets is supported
on the two fields sitting at the source edge's anchor. -/
theorem summable_bilinearCarry_succ (B : Item5PrimitivePrefix D) (j : ℕ)
    (e : CoefficientRgEdge) (a : Fin 2 → Fin 4) :
    Summable (fun x => bilinear e (B.sourcePrepared (j + 1) [e]) a
      (fun _ => JetMultiIndex.zero) x) := by
  let l : Fin 2 → JetLeg := fun i => (a i, JetMultiIndex.zero)
  let f (x : Fin 2 → Pt) := bilinear e (B.sourcePrepared (j + 1) [e]) a
    (fun _ => JetMultiIndex.zero) x
  refine ((hasSum_ite_eq (0 : Fin 2 → Pt) (f 0)).congr_fun fun x => ?_).summable
  by_cases hx : x = 0
  · subst x
    exact (ite_eq_left rfl).symm
  · rw [ite_eq_right hx]
    change B.sourcePrepared (j + 1) [e] 2 l (fun i => x i + anchor e) = 0
    rw [B.sourcePrepared_succ_zero_bilinear j e a]
    -- The production trim has killed the inherited zero-jet coefficient.
    apply item5_sourceLocal_eq_zero_of_unsupported
    intro h
    apply hx
    funext i
    exact add_right_cancel ((congrFun h.2 i).trans (zero_add (anchor e)).symm)

/-- The carry-subtracted bilinear at a positive shell
converges from the pointwise field limit and the weighted occurrence
envelope of its actual Wick rows. The singleton carry needs no additional
summability input at this shell. -/
theorem tendsto_bilinearObservation_succ_of_fieldLimit_and_occurrenceEnvelopes
    (B : Item5PrimitivePrefix D) (j : ℕ) (hz : (B.history 0).2 = 0)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (e : CoefficientRgEdge) (v w : Fin 2)
    (κ b s t : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) {τ : ℝ} (hτ : 0 ≤ τ)
    {cap : ENNReal} (hcap : cap < ⊤) :
    let k := j + 1
    let l : Fin 2 → JetLeg :=
      fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i, JetMultiIndex.zero)
    let A (p : Item5RemainderSlot) := B.addressFieldRows k p (B.addressRemainder k)
    let T : Item5RelativeOccurrenceTransport A := fun _ u r =>
      (B.translateFieldRows k u (B.translateRemainder u k) (r.atAnchor 0)).trans
        (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
    (∀ F, Env (item5RelativeOccurrenceRow A (T 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t) cap) →
    (∀ x : Fin 2 → Pt, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 k).field (j := k)
        (fun i => B.history i.val) (B.source k) (F.1.lattice k) (B.paired k) [e] 2 l x)
      Item5Cutoff.exhaustion
      (𝓝 (orderedField (B.paired k) (B.sourcePrepared k) [e] 2 l x))) →
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite B F.1 F.2 k (.bilinear e v w))
      Item5Cutoff.exhaustion (𝓝 (Item5Observation.production B k (.bilinear e v w))) := by
  intro k l A T henv hfield
  let H : Hist k := fun i => B.history i.val
  let a : Fin 2 → Fin 4 := ![jetBlackLabel v, jetWhiteLabel w]
  let K (F : Item5Cutoff) (f : SourceWord) : Raw := fun n β x =>
    jetKernelOneStepAlternating
      ((B.centeredPrefix F.1 k).unalternated H (B.source k) (F.1.lattice k) (B.paired k) f n) β x
  let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  have hw (tags lines edges) : 1 ≤ weight tags lines edges := by
    simp only [weight, Item5AddressFamily.allSegmentsWeight, ite_eq_left trivial]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hτ
      (add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))))
  have hA (p : Item5RemainderSlot) : (A p).Nested :=
    B.nested_addressFieldRows k p (fun p => B.nested_addressRemainder k p)
  have hval (F : Item5Cutoff) (u : Pt) (r : Item5RelativeSourceSlot 0) :
      (((A (r.atAnchor u)).restrict F).value) =
        K F (r.atAnchor u).word (r.atAnchor u).degree (r.atAnchor u).legs
          (r.atAnchor u).positions := by
    let p := r.atAnchor u
    have hp : p.word ≠ [] := by
      intro h
      have hlen : p.word.length = 1 := List.length_ofFn
      rw [h] at hlen
      exact Nat.zero_ne_one hlen
    change ((A p).restrict F).value = K F p.word p.degree p.legs p.positions
    rw [B.restrict_addressFieldRows]
    rw [B.value_expandFieldRows F.1 k p _ (fun q =>
      (congrArg Item5FiniteExpansion.value (B.restrict_addressRemainder hValid k q F)).trans
        (B.value_expandRemainder F.1 hValid k q))]
    rw [p.sum_exteriorProbe D]
    generalize p.word = f at hp ⊢
    cases f with
    | nil => exact (hp rfl).elim
    | cons _ _ => rfl
  have hK : Env (fun u (r : Item5RelativeSourceSlot 0) => ⨆ F : Item5Cutoff,
      r.weight κ b s t u * ‖K F (r.atAnchor u).word (r.atAnchor u).degree
        (r.atAnchor u).legs (r.atAnchor u).positions‖ₑ) cap :=
    (item5_relativeSigned_env_exhaustion_of_occurrences A T weight κ b s t
      hA hw henv).of_le (fun u r => iSup_mono fun F => by rw [hval F u r]) le_rfl
  obtain ⟨M, hM, hM₀, hdom⟩ :=
    item5_bilinear_norm_majorant_of_env K e a κ b s t hκ hb ht hcap hK
  have hp (F : Item5Cutoff) (x : Fin 2 → Pt) :
      (B.centeredPrefix F.1 k).prepared H (B.source k) [e] 2 l x =
        B.sourcePrepared k [e] 2 l x :=
    (B.centeredPrepared_succ_bilinear F.1 j e a x).trans
      (B.sourcePrepared_succ_zero_bilinear j e a x).symm
  refine B.tendsto_centeredBilinearIncrement_of_dominated k hz e v w
    (B.summable_bilinearCarry_succ j e a) ?_ M hM hM₀ ?_
  · intro x
    let y := fun i => x i + anchor e
    have h := (hfield y).sub
      (tendsto_const_nhds (x := B.sourcePrepared k [e] 2 l y))
    refine h.congr fun F => ?_
    rw [Item5CenteredState.field, ← hp F y, add_sub_cancel_left]
  · exact Eventually.of_forall (fun F x _ => hdom F x)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
