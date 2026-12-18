-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldOccurrenceProduction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceProductionEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ScalarBilinearHasSum

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearExhaustion
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearMajorant
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveField

/-! # The initial bilinear observation on the common occurrence exhaustion -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- At shell zero the exact endpoint carry is summable by the positive
endpoint budget. Together with a complete Wick-row envelope and the
pointwise field limit this gives the production bilinear increment on
the common exhaustion, with the prescribed outgoing divisor. -/
theorem tendsto_bilinearObservation_zero_of_endpointMass_and_occurrenceEnvelope
    (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (hB : SourceTranslation D.p B.initial)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (e : CoefficientRgEdge) (v w : Fin 2)
    {κ b ρ τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    {C cap : ENNReal} (hC : C < ⊤) (hcap : cap < ⊤)
    (hMass : item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b
      (infraredScale D.shell 0) ρ ≤ C) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let l : Fin 2 → JetLeg :=
      fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i, JetMultiIndex.zero)
    let A (p : Item5RemainderSlot) := B.addressFieldRows 0 p (B.addressRemainder 0)
    (∀ F, Env (item5RelativeOccurrenceRow A (B.fieldRowsTransport 0 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t) cap) →
    (∀ x : Fin 2 → Pt, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 0).field (j := 0)
        (fun i => B.history i.val) (B.source 0) (F.1.lattice 0) (B.paired 0) [e] 2 l x)
      Item5Cutoff.exhaustion
      (𝓝 (orderedField (B.paired 0) (B.sourcePrepared 0) [e] 2 l x))) →
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite B F.1 F.2 0 (.bilinear e v w))
      Item5Cutoff.exhaustion (𝓝 (Item5Observation.production B 0 (.bilinear e v w))) := by
  intro s t l A henv hfield
  let a : Fin 2 → Fin 4 := ![jetBlackLabel v, jetWhiteLabel w]
  let H : Hist 0 := fun i => B.history i.val
  let K (F : Item5Cutoff) (f : SourceWord) : Raw := fun n β x =>
    jetKernelOneStepAlternating
      ((B.centeredPrefix F.1 0).unalternated H (B.source 0) (F.1.lattice 0) (B.paired 0) f n) β x
  let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  have hw (tags lines edges) : 1 ≤ weight tags lines edges := by
    simp only [weight, Item5AddressFamily.allSegmentsWeight, ite_eq_left trivial]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hτ
      (add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))))
  have hA (p : Item5RemainderSlot) : (A p).Nested :=
    B.nested_addressFieldRows 0 p (B.nested_addressRemainder 0)
  have hval (F : Item5Cutoff) (p : Item5RemainderSlot) (hp : p.word ≠ []) :
      ((A p).restrict F).value = K F p.word p.degree p.legs p.positions := by
    rw [B.restrict_addressFieldRows]
    rw [B.value_expandFieldRows F.1 0 p _ (fun q =>
      (congrArg Item5FiniteExpansion.value (B.restrict_addressRemainder hValid 0 q F)).trans
        (B.value_expandRemainder F.1 hValid 0 q))]
    rw [p.sum_exteriorProbe D]
    generalize p.word = f at hp ⊢
    cases f with
    | nil => exact (hp rfl).elim
    | cons _ _ => rfl
  have hK : Env (fun u (r : Item5RelativeSourceSlot 0) => ⨆ F : Item5Cutoff,
      r.weight κ b s t u * ‖K F (r.atAnchor u).word (r.atAnchor u).degree
        (r.atAnchor u).legs (r.atAnchor u).positions‖ₑ) cap := by
    refine (item5_relativeSigned_env_exhaustion_of_occurrences A (B.fieldRowsTransport 0) weight
      κ b s t hA hw henv).of_le (fun u r => iSup_mono fun F => ?_) le_rfl
    have hp : (r.atAnchor u).word ≠ [] := by
      intro h
      have hlen : (r.atAnchor u).word.length = 1 := List.length_ofFn
      rw [h] at hlen
      exact Nat.zero_ne_one hlen
    rw [hval F (r.atAnchor u) hp]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨M, hM, hM₀, hdom⟩ :=
    item5_bilinear_norm_majorant_of_env K e a κ b s t hκ hb ht hcap hK
  let I := Item5Expansion.positiveWords B.initial
  have hI : Env (fun u (r : Item5RelativeSourceSlot 0) => ⨆ _ : Item5Cutoff,
      r.weight κ b s s u * ‖I (r.atAnchor u).word (r.atAnchor u).degree
        (r.atAnchor u).legs (r.atAnchor u).positions‖ₑ) (C / ENNReal.ofReal (ρ ^ 1)) := by
    have h := B.sourcePrefix_zero_env_of_endpointMass hB hκ hb.le hρ 0 hMass
    exact h.of_le (fun u r => iSup_le fun _ => le_rfl) le_rfl
  have hc : C / ENNReal.ofReal (ρ ^ 1) < ⊤ :=
    ENNReal.div_lt_top hC.ne (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hρ _)))
  obtain ⟨M₀, hm₀, _, hdom₀⟩ :=
    item5_bilinear_norm_majorant_of_env (fun _ => I) e a κ b s s hκ hb hs hc hI
  have hinit : B.sourcePrepared 0 [e] = I [e] := B.sourcePrepared_zero_eq_endpoint hz [e]
  have hcarry : Summable (fun x : Fin 2 → Pt =>
      B.sourcePrepared 0 [e] 2 l (fun i => x i + anchor e)) := by
    simp only [hinit]
    exact Summable.of_norm_bounded hm₀ (hdom₀ Item5Cutoff.empty)
  have hp (F : Item5Cutoff) (x : Fin 2 → Pt) :
      (B.centeredPrefix F.1 0).prepared H (B.source 0) [e] 2 l x =
        B.sourcePrepared 0 [e] 2 l x :=
    congrFun (congrFun (congrFun (congrFun (B.centeredProductionState_prepared 0).symm [e]) 2) l) x
  refine B.tendsto_centeredBilinearIncrement_of_dominated 0 hz e v w
    hcarry ?_ M hM hM₀ (Eventually.of_forall (fun F x _ => hdom F x))
  intro x
  let y := fun i => x i + anchor e
  have h := (hfield y).sub (tendsto_const_nhds (x := B.sourcePrepared 0 [e] 2 l y))
  refine h.congr fun F => ?_
  rw [Item5CenteredState.field, ← hp F y, add_sub_cancel_left]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

/-- The absolute finite local-sector bound identifies the signed
chronological series with the difference of the two shell-zero production
bilinears. The same positive endpoint budget supplies the carry on each
side; the movement of the probe is controlled by the Wick-row envelopes. -/
theorem hasSum_bilinear_zero_of_endpointMass_and_occurrenceEnvelopes
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (e : CoefficientRgEdge) (v w : Fin 2)
    {κ b ρ τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    {C cap markCap : ENNReal} (hC : C < ⊤) (hcap : cap < ⊤) (hmark : markCap < ⊤) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let l : Fin 2 → JetLeg :=
      fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i, JetMultiIndex.zero)
    (∀ F : Item5Cutoff, jointSectorMass (finiteMassKernel X Y F.1 F.2 hValid 0 2)
      κ b t 2 0 ≤ markCap) →
    (∀ B ∈ ({X, Y} : Set (Item5PrimitivePrefix D)),
      (B.history 0).2 = 0 ∧ SourceTranslation D.p B.initial ∧
        item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b s ρ ≤ C ∧
        (∀ F, Env (item5RelativeOccurrenceRow
          (fun p => B.addressFieldRows 0 p (B.addressRemainder 0)) (B.fieldRowsTransport 0 0) F
          (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t) cap) ∧
        ∀ x : Fin 2 → Pt, Tendsto
          (fun F : Item5Cutoff => (B.centeredPrefix F.1 0).field (j := 0)
            (fun i => B.history i.val) (B.source 0) (F.1.lattice 0) (B.paired 0) [e] 2 l x)
          Item5Cutoff.exhaustion
          (𝓝 (orderedField (B.paired 0) (B.sourcePrepared 0) [e] 2 l x))) →
    let o := Item5Observation.bilinear e v w
    let A := addressChronological X Y 0 o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y 0 o - production X 0 o) := by
  intro s t l hmarked hside o A
  have hlim (B : Item5PrimitivePrefix D) (hB : B ∈ ({X, Y} : Set (Item5PrimitivePrefix D))) :
      Tendsto (fun F : Item5Cutoff => finite B F.1 F.2 0 o)
        Item5Cutoff.exhaustion (𝓝 (production B 0 o)) := by
    obtain ⟨hz, htrans, hmass, henv, hfield⟩ := hside B hB
    exact B.tendsto_bilinearObservation_zero_of_endpointMass_and_occurrenceEnvelope hz htrans
      hValid e v w hκ hb hρ hτ hC hcap hmass henv hfield
  exact hasSum_bilinear_of_finiteMass_and_sideLimits X Y hValid 0 e v w κ b hb hmark hmarked
    (hlim X (Set.mem_insert _ _)) (hlim Y (Set.mem_insert_of_mem _ rfl))

end TiltedIsing.Impl.RG.Packet3.Item5Observation
