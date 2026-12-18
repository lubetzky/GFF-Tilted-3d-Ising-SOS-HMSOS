-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialEmptySlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialSourceSlices

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEndpointEmpty
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialEmpty
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceProductionEnvelope

/-! # Endpoint budgets for the shell-zero scalar label arrays -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- An initial vacuum child uses either the marked endpoint difference
or the untouched endpoint of its chronological side. Every allocated
word of a given length is bounded by one complete degree and label array. -/
theorem initialChild_labelSlices_of_endpointBounds {D : KernelChart} {r m : ℕ}
    (X Y Z : Item5PrimitivePrefix D) (hX : (X.history 0).2 = 0) (hY : (Y.history 0).2 = 0)
    (hXt : SourceTranslation D.p X.initial) (hYt : SourceTranslation D.p Y.initial)
    (hZt : SourceTranslation D.p Z.initial) (changed : Bool)
    (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1))
    (F : Item5Cutoff) {κ κWide τ b ρ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hρ : 0 < ρ)
    (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide) (keep : List (Option ℕ) → Prop)
    (C : ENNReal)
    (hC : item5EndpointMass (if changed then
        item5Difference (Item5Expansion.positiveWords X.initial)
          (Item5Expansion.positiveWords Y.initial)
      else Item5Expansion.positiveWords Z.initial) κWide b (infraredScale D.shell 0) ρ ≤ C) :
    let s := infraredScale D.shell 0
    let ℓ := (item5AllocationSlots owner i).length
    let E := if changed then X.addressRemainderChange Y 0 else Z.addressRemainder 0
    let cap := if ℓ = 0 then
        if changed then
          if keep [] then wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b s else 0
        else if keep [none] then wickJoinedNormAt Z.ordinary κWide b s else 0
      else if keep [] then C / ENNReal.ofReal (ρ ^ ℓ) else 0
    ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal, (∑' n, ∑ l, A n l) ≤ cap ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)),
        let L t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
        ∃ U : L i → ENNReal,
          (∑' z, U z) ≤ (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0) ∧
          ∀ (h : ChannelIx d.family) (mark : Item5WickMark h)
            (_hE : mark.initialRequestFamily X Y i = E)
            (c : Fin (r + 1) → Item5InputComponent) (_hc : c i = .regular)
            (u : Pt) (z : ∀ t, L t) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
            let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, mark⟩, z, x⟩
            let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
            childRequestWeight S b s * childMass X Y 0 d u v F κ τ i keep ≤ U (z i) := by
  intro s ℓ E cap
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  by_cases hℓ : ℓ = 0
  · have hnil := List.length_eq_zero_iff.mp hℓ
    let A (n : ℕ) (l : Fin (n + 2) → JetLeg) :=
      ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2)) *
        Item5OrdinaryRow.slice (fun p => (E p.slot).cutoffMass F w) κ s l
    refine ⟨A, ?_, ?_⟩
    · cases changed
      · simpa only [cap, hℓ, ite_true, Bool.false_eq_true, ite_false, A, E, w,
          Item5BranchPlacementLabel.initialCovarianceEmptySlice] using
          Item5BranchPlacementLabel.initialCovarianceEmptySlice_tsum_le Z F hb keep hτ hwide
      · let k : Fin (r + 1) := i
        simpa only [cap, hℓ, ite_true, A, E, w, k, Item5BranchPlacementLabel.initialEndpointEmptySlice,
          Item5BranchPlacementLabel.initialEndpointChild] using
          Item5BranchPlacementLabel.initialEndpointEmptySlice_tsum_le X Y k i F hb keep hτ hwide
    · intro d L
      apply childMass_zero_emptySlices_of_recenter X Y hX hY owner i hnil F κ τ b hb keep E d
      intro l x t
      cases changed
      · exact Z.addressRemainder_zero_ordinary_recenter F τ keep l x t
      · exact X.addressRemainderChange_zero_ordinary_recenter Y F τ keep l x t
  · obtain ⟨o, ho⟩ := Nat.exists_eq_succ_of_ne_zero hℓ
    let C' := if keep [] then C / ENNReal.ofReal (ρ ^ (o + 1)) else 0
    have hf : Env (fun u (p : Item5RelativeSourceSlot o) =>
        p.weight κ b s s u * (E (p.atAnchor u)).cutoffMass F w) C' := by
      cases changed
      · exact Z.addressRemainder_zero_source_env_of_endpointMass hZt hκ hb hρ hτ hwide o F keep hC
      · exact X.addressRemainderChange_zero_source_env_of_endpointMass Y hXt hYt
          hκ hb hρ hτ hwide o F keep hC
    obtain ⟨A, hA, hpoint⟩ := childMass_zero_positiveSlices_of_endpointEnvelope X Y hX hY
      owner i ho F κ τ b hb keep E C' hf
    exact ⟨A, by simpa only [cap, ho, Nat.succ_ne_zero, ite_false, C'] using hA, hpoint⟩

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
