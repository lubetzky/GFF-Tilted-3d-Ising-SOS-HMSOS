-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedRequest
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthFactor

import Mathlib.Tactic

/-! # The complete signed parent factor of the weighted scalar row -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

variable {D : KernelChart}

private theorem vacuumRestored_wickFactor_eq {r m j : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1)) {u : Pt}
    (p : (Fin (vacuumPairs d + vacuumPairs d) → JetLeg × Pt) × Item5PinnedSources m u)
    (v : (Fin (vacuumPairs d + vacuumPairs d +
      firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i k => jetKernelOneStepColorRepresentative (d.color i k))) .external) →
      JetLeg × Pt) × Item5PinnedSources m u)
    (hp : (jetKernelOneStepOccurrences p.1 (fun k => (Fin.cast d.vacuum k).elim0)
      (fun k => (Fin.cast d.vacuum k).elim0), p.2) = v)
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent)
    (mark : Item5WickMark h)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g g' : JetKernelOneStepPairingData D.p)
    (e : SourceWord) (he : e = List.ofFn v.2.val) :
    let address : Item5CenteredAddress d.family e :=
        ⟨fun k => owner (Fin.cast ((congrArg List.length he).trans List.length_ofFn) k),
          h, p.1, fun k _ => c k, mark⟩
    address.wickFactor (D := D) H H' Γ Γ' d.mask g.value g'.value
      (fun k => (Fin.cast d.vacuum k).elim0) (fun k => (Fin.cast d.vacuum k).elim0) =
      (item5BranchAddressAt owner v h c mark).wickFactor (D := D) H H' Γ Γ'
        d.mask g.value g'.value (Prod.fst ∘ v.1 ∘ Fin.natAdd (vacuumPairs d + vacuumPairs d))
        (Prod.snd ∘ v.1 ∘ Fin.natAdd (vacuumPairs d + vacuumPairs d)) := by
  intro address
  subst e
  have hcenter : v.1 ∘ Fin.castAdd _ = p.1 := by
    rw [← hp]
    funext i
    simp only [Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_left]
  have hl : Prod.fst ∘ v.1 ∘ Fin.natAdd (vacuumPairs d + vacuumPairs d) =
      (fun k => (Fin.cast d.vacuum k).elim0 : _ → JetLeg) := by
    funext i
    exact (Fin.cast d.vacuum i).elim0
  have hy : Prod.snd ∘ v.1 ∘ Fin.natAdd (vacuumPairs d + vacuumPairs d) =
      (fun k => (Fin.cast d.vacuum k).elim0 : _ → Pt) := by
    funext i
    exact (Fin.cast d.vacuum i).elim0
  simp only [item5BranchAddressAt, hcenter, hl, hy, address]

/-- In the reindexed weighted scalar row, both paired tables are
evaluated on the same complete rooted placement. The modulus is taken
after the signed Wick factor, with the original allocation factorial
and the original product of parent line weights. -/
theorem item5VacuumRootedLabelEquiv_symm_norm_wickFactor_mul_weight_eq {r m j : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) (v : Item5VacuumRootedLabel d m)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g g' : JetKernelOneStepPairingData D.p) (κ s : ℝ) :
    let a := d.family
    let owner := v.1
    let h := v.2.1.1
    let c := v.2.1.2.1
    let mark := v.2.1.2.2
    let z := v.2.2.1
    let x := v.2.2.2
    let out := (item5VacuumRootedLabelEquiv d u).symm v
    let l := fun k => (Fin.cast d.vacuum k).elim0
    let f := fun k => (Fin.cast d.vacuum k).elim0
    let p₀ := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) d.vacuumPivot).symm
      (fun i => (z i).1, x)).val
    let normalizer : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let weight (p : _ → JetLeg × Pt) :=
      ∏ i, Real.exp (κ * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ p) i).1
        (wickLineSites h.2.val (Prod.snd ∘ p) i).2)
    let L i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H Γ
      ((item5AllocationSlots owner i).map (z i).2) (c i)) i p₀).1
    let channel := ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h t (item5CenteredCovariance g.value L p₀)
        (item5CenteredCovariance g'.value L p₀) mark
    ‖out.2.wickFactor (D := D) H H' Γ Γ' d.mask g.value g'.value l f‖ *
        weight (jetKernelOneStepOccurrences out.2.2.2.1 l f) =
      ‖normalizer‖ * (‖channel‖ * weight p₀) := by
  intro a owner h c mark z x out l f p₀ normalizer weight L channel
  let p := (item5PinnedBranchEquiv a d.vacuumPivot owner u).symm (z, x)
  let ctr := (d.vacuumPinnedPlacementEquiv owner u).symm (z, x)
  have hp : (jetKernelOneStepOccurrences out.2.2.2.1 l f, out.1) = p :=
    item5VacuumRootedLabelEquiv_symm_complete d u v
  have hctr : (jetKernelOneStepOccurrences ctr.1 l f, ctr.2) = p :=
    d.vacuumPinnedPlacementEquiv_symm_complete owner u z x
  have he : (item5VacuumPinnedWord ctr.2).1 :: (item5VacuumPinnedWord ctr.2).2 = List.ofFn p.2.val :=
    (item5VacuumPinnedWord_cons ctr.2).trans (congrArg (fun w => List.ofFn w.2.val) hctr)
  have hwick : out.2.wickFactor (D := D) H H' Γ Γ' d.mask g.value g'.value l f =
      (item5BranchAddressAt owner p h c mark).wickFactor (D := D)
        H H' Γ Γ' d.mask g.value g'.value
        (Prod.fst ∘ p.1 ∘ Fin.natAdd (vacuumPairs d + vacuumPairs d))
        (Prod.snd ∘ p.1 ∘ Fin.natAdd (vacuumPairs d + vacuumPairs d)) :=
    vacuumRestored_wickFactor_eq d owner ctr p hctr h c mark H H' Γ Γ' g g' _ he
  have hfields : jetKernelOneStepOccurrences out.2.2.2.1 l f = p.1 := congrArg Prod.fst hp
  rw [hwick, hfields]
  exact item5_rootedBranch_norm_wickFactor_mul_weight_eq (D := D)
    d.vacuumPivot owner u z x h c mark H H' Γ Γ' d.mask g g' κ s

end TiltedIsing.Impl.RG.Packet3
