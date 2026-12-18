-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearOccurrenceProduction

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearExhaustion
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearMajorant
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionBilinear
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredStepChange
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveField
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource

/-! # Production of the signed fixed-edge unit column -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The actual unit insertion has a summable on-site carry even when
born in the initial endpoint. The moving bilinear probe converges at
every shell from the predecessor limits and complete Wick envelope
of that same unit-inserted prefix. -/
theorem tendsto_bilinearObservation_withUnitSource_of_predecessorEnvelopes
    (B₀ : Item5PrimitivePrefix D) (hValid : ∀ i, D.sampler.Valid D.shell (i + 1))
    (j k : ℕ) (hz : (B₀.history 0).2 = 0)
    (e : CoefficientRgEdge) (vin win v w : Fin 2)
    {κ b τ c₁ cΓ R : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hτ : 0 ≤ τ)
    {C₀ cap : ENNReal} (hC₀ : C₀ < ⊤) (hcap : cap < ⊤) :
    let B := B₀.withUnitSource k e vin win
    (D.loc = .sine → j ≠ 0 →
      Nonempty (SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R)) →
    (∀ n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n a x)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n a x))) →
    (∀ f n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f n a x)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f n a x))) →
    wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤ →
    (∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow (B.addressRemainder j)
      (D.item5PositiveAddressTransport.remainder B j 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b
      (infraredScale D.shell j) (infraredScale D.shell j)) C₀) →
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let A (p : Item5RemainderSlot) := B.addressFieldRows j p (B.addressRemainder j)
    (∀ F, Env (item5RelativeOccurrenceRow A (B.fieldRowsTransport j 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t) cap) →
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite B F.1 F.2 j (.bilinear e v w))
      Item5Cutoff.exhaustion (𝓝 (Item5Observation.production B j (.bilinear e v w))) := by
  intro B hS ho hs hO hE s t A henv
  let a : Fin 2 → Fin 4 := ![jetBlackLabel v, jetWhiteLabel w]
  let l : Fin 2 → JetLeg := fun i => (a i, JetMultiIndex.zero)
  let H : Hist j := fun i => B.history i.val
  let K (F : Item5Cutoff) (f : SourceWord) : Raw := fun n β x =>
    jetKernelOneStepAlternating
      ((B.centeredPrefix F.1 j).unalternated H (B.source j) (F.1.lattice j) (B.paired j) f n) β x
  let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  have hw (tags lines edges) : 1 ≤ weight tags lines edges := by
    simp only [weight, Item5AddressFamily.allSegmentsWeight, ite_eq_left trivial]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hτ
      (add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))))
  have hA (p : Item5RemainderSlot) : (A p).Nested :=
    B.nested_addressFieldRows j p (B.nested_addressRemainder j)
  have hval (F : Item5Cutoff) (p : Item5RemainderSlot) (hp : p.word ≠ []) :
      ((A p).restrict F).value = K F p.word p.degree p.legs p.positions := by
    rw [B.restrict_addressFieldRows]
    rw [B.value_expandFieldRows F.1 j p _ (fun q =>
      (congrArg Item5FiniteExpansion.value (B.restrict_addressRemainder hValid j q F)).trans
        (B.value_expandRemainder F.1 hValid j q))]
    rw [p.sum_exteriorProbe D]
    generalize p.word = f at hp ⊢
    cases f with
    | nil => exact (hp rfl).elim
    | cons _ _ => rfl
  have hK : Env (fun u (r : Item5RelativeSourceSlot 0) => ⨆ F : Item5Cutoff,
      r.weight κ b s t u * ‖K F (r.atAnchor u).word (r.atAnchor u).degree
        (r.atAnchor u).legs (r.atAnchor u).positions‖ₑ) cap := by
    refine (item5_relativeSigned_env_exhaustion_of_occurrences A (B.fieldRowsTransport j) weight
      κ b s t hA hw henv).of_le (fun u r => iSup_mono fun F => ?_) le_rfl
    have hp : (r.atAnchor u).word ≠ [] := by
      intro h
      have hlen : (r.atAnchor u).word.length = 1 := List.length_ofFn
      rw [h] at hlen
      exact Nat.zero_ne_one hlen
    rw [hval F (r.atAnchor u) hp]
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨M, hM, hM₀, hdom⟩ :=
    item5_bilinear_norm_majorant_of_env K e a κ b s t hκ hb ht hcap hK
  have hp (F : Item5Cutoff) (x : Fin 2 → Pt) :
      (B.centeredPrefix F.1 j).prepared H (B.source j) [e] 2 l x =
        B.sourcePrepared j [e] 2 l x := by
    cases j with
    | zero =>
      exact congrFun (congrFun (congrFun (congrFun (B.centeredProductionState_prepared 0).symm [e]) 2) l) x
    | succ k =>
      exact (B.centeredPrepared_succ_bilinear F.1 k e a x).trans
        (B.sourcePrepared_succ_zero_bilinear k e a x).symm
  have hfield := B.tendsto_singletonField_of_predecessorEnvelopes hValid j e hκ hb hτ
    hC₀ hcap hS ho hs hO hE henv 2 l
  refine B.tendsto_centeredBilinearIncrement_of_dominated j hz e v w
    (B₀.summable_bilinearCarry_withUnitSource hz j k e vin win a) ?_ M hM hM₀
    (Eventually.of_forall (fun F x _ => hdom F x))
  intro x
  let y := fun i => x i + anchor e
  have h := (hfield y).sub (tendsto_const_nhds (x := B.sourcePrepared j [e] 2 l y))
  refine h.congr fun F => ?_
  rw [Item5CenteredState.field, ← hp F y, add_sub_cancel_left]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

/-- The signed finite masses and one-sided predecessor envelopes give
the production series for the actual fixed-edge unit column. The
tilted source coefficient on each side is read with its own prescribed
outgoing divisor. -/
theorem hasSum_unit_of_predecessorEnvelopes
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ i, D.sampler.Valid D.shell (i + 1))
    (j k : ℕ) (e : CoefficientRgEdge) (vin win v w : Fin 2)
    {κ b τ c₁ cΓ R : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hτ : 0 ≤ τ)
    {C₀ cap : ENNReal} (hC₀ : C₀ < ⊤) (hcap : cap < ⊤) {markCap : ℝ} :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let o := Item5Observation.unit k e vin win v w
    (∀ F : Item5Cutoff, (expandChronological X Y F.1 F.2 hValid j o).mass ≤ markCap) →
    (∀ B₀ ∈ ({X, Y} : Set (Item5PrimitivePrefix D)),
      let B := B₀.withUnitSource k e vin win
      (B₀.history 0).2 = 0 ∧
      (D.loc = .sine → j ≠ 0 → Nonempty (SineBranchShellControl (B.paired j) κ s c₁ cΓ R)) ∧
      (∀ n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n a x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n a x))) ∧
      (∀ f n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f n a x)
        Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f n a x))) ∧
      wickJoinedNormAt (B.ordinaryRemainder j) κ b s < ⊤ ∧
      (∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow (B.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder B j 0) F weight κ b s s) C₀) ∧
      (∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow
        (fun p => B.addressFieldRows j p (B.addressRemainder j))
        (B.fieldRowsTransport j 0) F weight κ b s t) cap)) →
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro s t weight o hmark hside A
  let p := Item5Observation.bilinear e v w
  have hlim (B₀ : Item5PrimitivePrefix D) (hB : B₀ ∈ ({X, Y} : Set (Item5PrimitivePrefix D))) :
      let B := B₀.withUnitSource k e vin win
      Tendsto (fun F : Item5Cutoff => finite B F.1 F.2 j p) Item5Cutoff.exhaustion
        (𝓝 (production B j p)) := by
    obtain ⟨hz, hS, ho, hs, hO, hE, hrows⟩ := hside B₀ hB
    exact B₀.tendsto_bilinearObservation_withUnitSource_of_predecessorEnvelopes
      hValid j k hz e vin win v w hκ hb hτ hC₀ hcap hS ho hs hO hE hrows
  exact hasSum_unit_of_finiteMass_and_bilinearLimits X Y hValid j k e vin win v w hmark
    (hlim X (Set.mem_insert _ _)) (hlim Y (Set.mem_insert_of_mem _ rfl))

end TiltedIsing.Impl.RG.Packet3.Item5Observation
