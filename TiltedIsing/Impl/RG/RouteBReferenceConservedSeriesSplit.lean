-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedCarrySeries
public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedContractedSeries

/-! # Splitting the conserved receiver into carry and Wick contributions -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The full conserved cut sum is the incoming carry remainder plus the
sum over cuts with positive contraction count. The latter has precisely
the indexing used by the contracted native regrouping. -/
theorem packet9RouteB_conservedCutSum_split
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {f : ℕ} (he : Even f) (hf : 0 < f) (α : Fin f → Bool × Bool)
    (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0)
    (hm : ∀ (β : ReceiverLegs f) a b, Integrable (fun x => ‖x a - x b‖)
      (U f 0 β Fin.elim0).variation) :
    let Q := Σ r, FiniteWindowGroupedCutIndex r
    let K (q : Q) := finiteWindowGroupedCut q.2.1 q.2.2
    let A := {q : Q // (K q).degree = f}
    let read (q : A) := packet9RouteB_ordinaryCutRemainder D g j U q.val
      (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
      (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ)
    let carry := receiverAlt α μ (fun β p =>
      receiverLeaf D (U f 0 β Fin.elim0) (selectedPlaneDirections ∘ β) p -
        receiverLocal D (selectedPlaneDirections ∘ β) (U f 0 β Fin.elim0) p)
    let J := Σ r : ℕ, Σ p : Fin (r+1) → SelectedScalarInputWord, ContractedCut p
    let contracted (q : J) := packet9RouteB_groupedParentCutReceiver D g j α μ q.2.1 q.2.2
      (fun k => U (q.2.1 k).1.val 0 (q.2.1 k).2 Fin.elim0)
    ∀ z, HasSum read z → HasSum contracted (z - carry) := by
  intro Q K A read carry J contracted z hz
  let s : Set A := {q | 0 < (K q.val).pairs}
  have hp : HasSum (fun q : ↑(sᶜ : Set A) => read q.val) carry :=
    packet9RouteB_generatedPairlessReceiver_hasSum D g j U he hf α μ hμ hm
  have hc : HasSum contracted (∑' q : s, read q.val) :=
    packet9RouteB_groupedContractedReceiver_hasSum D g j U α μ hz.summable
  have ht := hz.summable.tsum_subtype_add_tsum_subtype_compl s
  rw [hp.tsum_eq, hz.tsum_eq] at ht
  rwa [eq_sub_of_add_eq ht] at hc

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
