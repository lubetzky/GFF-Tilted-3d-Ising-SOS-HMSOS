-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedCarry
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedUntrimmedSymbol
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneCarry
import all TiltedIsing.Impl.RG.SelectedReceiverLocalReadouts
import all TiltedIsing.Impl.Reference.PositionPlaneSubsetEngineering
import TiltedIsing.Impl.Reference.PlaneTrimLabel

/-! # Pairless part of the generated conserved ordinary series -/

public section

open Set MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem pairlessDegree (p : Pairless) :
    (finiteWindowGroupedCut p.val.1 p.val.2).degree = (p.val.1 0).1.val := by
  let K := finiteWindowGroupedCut p.val.1 p.val.2
  change K.degree = _
  rw [K.degree_eq, Fin.sum_univ_one, K.slots_eq_univ_of_pairs_eq_zero p.property,
    Finset.card_univ, Fintype.card_fin]

private theorem disconnectedRemainder_zero
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (q : Σ r, FiniteWindowGroupedCutIndex r)
    (hr : 0 < q.1) (hz : (finiteWindowGroupedCut q.2.1 q.2.2).pairs = 0)
    (α : Fin (finiteWindowGroupedCut q.2.1 q.2.2).degree → Bool × Bool)
    (μ : Slots (finiteWindowGroupedCut q.2.1 q.2.2).degree 0 → Plane) :
    packet9RouteB_ordinaryCutRemainder D g j U q α μ = 0 := by
  unfold packet9RouteB_ordinaryCutRemainder
  dsimp only
  have h := (finiteWindowGroupedCut q.2.1 q.2.2).coefficient_eq_zero_of_pairs_lt
    (hz.symm ▸ hr) (nativePositionShellGeometryP D g j) 0
    (fun i => selectedPlaneDirections ∘ (q.2.1 i).2) (noSource q.1)
    (fun i => U (q.2.1 i).1.val 0 (q.2.1 i).2 Fin.elim0) (fun _ => 1)
    ((q.1+1 : ℕ) : ℂ)⁻¹
  rw [h]
  unfold receiverAlt
  have hLocal (β : ReceiverLegs (finiteWindowGroupedCut q.2.1 q.2.2).degree)
      (p : Slots (finiteWindowGroupedCut q.2.1 q.2.2).degree 0 → Plane) :
      receiverLocal D (selectedPlaneDirections ∘ β) 0 p = 0 :=
    planeTrimLocal_zero (packet7C3Parameters D) (packet7C3PositionScale_pos D) _ p
  simp only [receiverLeaf_zero, hLocal, sub_zero, ite_self, mul_zero, Finset.sum_const_zero]

private abbrev DegreeCut (f : ℕ) :=
  {q : Σ r, FiniteWindowGroupedCutIndex r // (finiteWindowGroupedCut q.2.1 q.2.2).degree = f}

private abbrev PairlessDegreeCut (f : ℕ) :=
  {q : DegreeCut f // ¬ 0 < (finiteWindowGroupedCut q.val.2.1 q.val.2.2).pairs}

private noncomputable def pairlessRead (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) {f : ℕ} (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (q : PairlessDegreeCut f) : ℂ :=
  packet9RouteB_ordinaryCutRemainder D g j U q.val.val
    (cast (congrArg (fun n => Fin n → Bool × Bool) q.val.property.symm) α)
    (cast (congrArg (fun n => Slots n 0 → Plane) q.val.property.symm) μ)

private def carryWord {f : ℕ} (he : Even f) (hf : 0 < f) (β : ReceiverLegs f) :
    SelectedScalarInputWord := ⟨⟨f,he,hf⟩,β⟩

private noncomputable def incomingPairlessCut {f : ℕ} (he : Even f) (hf : 0 < f)
    (β : ReceiverLegs f) : Pairless := pairlessOfWord (carryWord he hf β)

private theorem incomingPairlessCut_word {f : ℕ} (he : Even f) (hf : 0 < f)
    (β : ReceiverLegs f) : (incomingPairlessCut he hf β).val.1 0 = carryWord he hf β := rfl

private noncomputable def pairlessInclusion {f : ℕ} (he : Even f) (hf : 0 < f)
    (β : ReceiverLegs f) : PairlessDegreeCut f := by
  let t := incomingPairlessCut he hf β
  refine ⟨⟨⟨0,t.val⟩,(pairlessDegree t).trans ?_⟩,?_⟩
  · exact congrArg (fun q : SelectedScalarInputWord => q.1.val) (incomingPairlessCut_word he hf β)
  · change ¬ 0 < (finiteWindowGroupedCut t.val.1 t.val.2).pairs
    rw [t.property]
    exact Nat.lt_irrefl 0

private theorem pairlessInclusion_injective {f : ℕ} (he : Even f) (hf : 0 < f) :
    Function.Injective (pairlessInclusion he hf) := by
  intro β γ h
  have hc := congrArg (fun q : PairlessDegreeCut f => q.val.val) h
  have hcut : (incomingPairlessCut he hf β).val = (incomingPairlessCut he hf γ).val :=
    (Sigma.mk.inj_iff.mp hc).2.eq
  have hw := congrArg (fun p : FiniteWindowGroupedCutIndex 0 => p.1 0) hcut
  rw [incomingPairlessCut_word, incomingPairlessCut_word] at hw
  exact (Sigma.mk.inj_iff.mp hw).2.eq

private theorem pairlessRead_zero_off_range
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {f : ℕ} (he : Even f) (hf : 0 < f) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (q : PairlessDegreeCut f) (hn : q ∉ range (pairlessInclusion he hf)) :
    pairlessRead D g j U α μ q = 0 := by
  obtain ⟨⟨⟨r,p⟩,hd⟩,hz⟩ := q
  have hz' : (finiteWindowGroupedCut p.1 p.2).pairs = 0 := Nat.eq_zero_of_not_pos hz
  by_cases hr : r = 0
  · subst r
    let t : Pairless := ⟨p,hz'⟩
    have hdeg : f = (p.1 0).1.val := hd.symm.trans (pairlessDegree t)
    revert hn hd
    subst f
    intro hd hz hn
    have hEq : incomingPairlessCut he hf (p.1 0).2 = t := by
      apply pairlessInput_injective
      change (incomingPairlessCut he hf (p.1 0).2).val.1 0 = p.1 0
      rw [incomingPairlessCut_word]
      exact Sigma.ext (Subtype.ext rfl) HEq.rfl
    exact (hn ⟨(p.1 0).2, by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun t : Pairless => (⟨0,t.val⟩ : Σ r, FiniteWindowGroupedCutIndex r)) hEq⟩).elim
  · exact disconnectedRemainder_zero D g j U ⟨r,p⟩ (Nat.pos_of_ne_zero hr) hz' _ _

private noncomputable def carryRemainder (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    {f : ℕ} (β : ReceiverLegs f) (p : Slots f 0 → Plane) : ℂ :=
  receiverLeaf D (U f 0 β Fin.elim0) (selectedPlaneDirections ∘ β) p -
    receiverLocal D (selectedPlaneDirections ∘ β) (U f 0 β Fin.elim0) p

private theorem pairlessRead_inclusion
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {f : ℕ} (he : Even f) (hf : 0 < f) (α : Fin f → Bool × Bool)
    (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0)
    (β : ReceiverLegs f)
    (hm : ∀ a b, Integrable (fun x => ‖x a - x b‖) (U f 0 β Fin.elim0).variation) :
    pairlessRead D g j U α μ (pairlessInclusion he hf β) =
      receiverAlt α μ (fun γ p => if γ = β then carryRemainder D U β p else 0) := by
  classical
  let t := incomingPairlessCut he hf β
  have hdeg : (finiteWindowGroupedCut t.val.1 t.val.2).degree = f :=
    (pairlessDegree t).trans (congrArg (fun q => q.1.val) (incomingPairlessCut_word he hf β))
  let α' := cast (congrArg (fun n => Fin n → Bool × Bool) hdeg.symm) α
  let μ' := cast (congrArg (fun n => Slots n 0 → Plane) hdeg.symm) μ
  have castConserved {d : ℕ} (h : d = f) :
      ∑ k, (cast (congrArg (fun n => Slots n 0 → Plane) h.symm) μ) k = 0 := by
    subst d
    exact hμ
  have hμ' := castConserved hdeg
  have hm' : ∀ a b, Integrable (fun x => ‖x a - x b‖)
      (U (t.val.1 0).1.val 0 (t.val.1 0).2 Fin.elim0).variation := by
    rw [incomingPairlessCut_word]
    exact hm
  have h := packet9RouteB_ordinaryCutRemainder_pairless D g j t.val U t.property
    (pairlessDegree t) α' μ' hμ' (complexMeasure_isFiniteMeasure_variation _) hm'
  change packet9RouteB_ordinaryCutRemainder D g j U ⟨0,t.val⟩ α' μ' = _
  rw [h]
  have recast (v : SelectedScalarInputWord) (hv : v = carryWord he hf β) {d : ℕ}
      (h₁ : d = f) (h₂ : d = v.1.val) :
      receiverAlt
        (cast (congrArg (fun n => Fin n → Bool × Bool) h₂)
          (cast (congrArg (fun n => Fin n → Bool × Bool) h₁.symm) α))
        (cast (congrArg (fun n => Slots n 0 → Plane) h₂)
          (cast (congrArg (fun n => Slots n 0 → Plane) h₁.symm) μ))
        (fun γ p => if γ = v.2 then
          receiverLeaf D (U v.1.val 0 v.2 Fin.elim0) (selectedPlaneDirections ∘ v.2) p -
          receiverLocal D (selectedPlaneDirections ∘ v.2) (U v.1.val 0 v.2 Fin.elim0) p
          else 0) =
      receiverAlt α μ (fun γ p => if γ = β then carryRemainder D U β p else 0) := by
    subst v
    subst d
    rfl
  exact recast (t.val.1 0) (incomingPairlessCut_word he hf β) hdeg (pairlessDegree t)

private theorem receiverAlt_sum_singleton {f : ℕ} (α : Fin f → Bool × Bool)
    (μ : Slots f 0 → Plane) (F : ReceiverLegs f → (Slots f 0 → Plane) → ℂ) :
    ∑ β : ReceiverLegs f, receiverAlt α μ (fun γ p => if γ = β then F β p else 0) =
      receiverAlt α μ F := by
  classical
  unfold receiverAlt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  simp only [← Finset.mul_sum]
  apply congrArg ((π.sign : ℂ) * ·)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [← Finset.mul_sum]
  simp

/-- At a fixed field degree, the pairless part of the generated series is
the finite alternating sum of the incoming word remainders. -/
theorem packet9RouteB_generatedPairlessReceiver_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {f : ℕ} (he : Even f) (hf : 0 < f) (α : Fin f → Bool × Bool)
    (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0)
    (hm : ∀ (β : ReceiverLegs f) a b, Integrable (fun x => ‖x a - x b‖)
      (U f 0 β Fin.elim0).variation) :
    let Q := Σ r, FiniteWindowGroupedCutIndex r
    let K (q : Q) := finiteWindowGroupedCut q.2.1 q.2.2
    let A := {q : Q // (K q).degree = f}
    HasSum (fun q : {q : A // ¬ 0 < (K q.val).pairs} =>
      packet9RouteB_ordinaryCutRemainder D g j U q.val.val
        (cast (congrArg (fun n => Fin n → Bool × Bool) q.val.property.symm) α)
        (cast (congrArg (fun n => Slots n 0 → Plane) q.val.property.symm) μ))
      (receiverAlt α μ (fun β p =>
        receiverLeaf D (U f 0 β Fin.elim0) (selectedPlaneDirections ∘ β) p -
        receiverLocal D (selectedPlaneDirections ∘ β) (U f 0 β Fin.elim0) p)) := by
  classical
  intro Q K A
  change HasSum (pairlessRead D g j U α μ) (receiverAlt α μ (carryRemainder D U))
  apply (Function.Injective.hasSum_iff (pairlessInclusion_injective he hf)
    (pairlessRead_zero_off_range D g j U he hf α μ)).mp
  rw [← receiverAlt_sum_singleton α μ (carryRemainder D U)]
  exact (hasSum_fintype _).congr_fun (fun β =>
    pairlessRead_inclusion D g j U he hf α μ hμ β (hm β))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
