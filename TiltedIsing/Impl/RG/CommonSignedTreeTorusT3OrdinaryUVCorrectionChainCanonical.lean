-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainNative
import Mathlib.Tactic

/-! # Realizing the chain orbit in the original canonical colour datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The original primitive and all compensating children have even degree. -/
theorem physicalT3_chainChildDegree_even {n : ℕ} {length : Fin 4 → ℕ}
    (label : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1)) (i : Fin (n+1)) :
    Even (physicalT3ChainChildDegree label i+2) := by
  cases h : label.symm i with
  | none => simpa [physicalT3ChainChildDegree, h] using (show Even (4 : ℕ) by decide)
  | some s => simp [physicalT3ChainChildDegree, h]

/-- The original canonical datum for a reference chain assignment and a
placement of its labelled child slots. -/
@[expose] noncomputable def physicalT3ChainCanonicalDatum {n : ℕ} {length : Fin 4 → ℕ}
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (orb : PhysicalT3LabelledCorrectionOrbit length n)
    (full : Fin (n+n+4) → JetLeg × Pt)
    (hB : ∀ j, j.val < n → (full j).1.1.val % 2 = 0)
    (hW : ∀ j, n ≤ j.val → j.val < n+n → (full j).1.1.val % 2 ≠ 0) :
    {d : JetKernelOneStepColorDatum (n+1) // d.pairs = n ∧ d.external = 4} :=
  physicalT3QuarticCorrectionDatum (Nat.succ_pos _) (physicalT3ChainChildDegree orb.1)
    (physicalT3_chainChildDegree_even orb.1) (physicalT3ChainChildOrder black edge orb)
    (Prod.fst ∘ full) hB hW

/-- Each labelled placement whose internal word is included in the
finite cut has a native production vertex on the original datum. Its
child coefficients satisfy the original colour masks, and its
selected pairs read back in the grouped chain labels. -/
theorem physicalT3_chainCanonicalVertex_of_internalCut {n : ℕ} {length : Fin 4 → ℕ}
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (orb : PhysicalT3LabelledCorrectionOrbit length n) (F : PhysicalT3PlaneShellCutoff)
    (full : Fin (n+n+4) → JetLeg × Pt)
    (hB : ∀ j, j.val < n → (full j).1.1.val % 2 = 0)
    (hW : ∀ j, n ≤ j.val → j.val < n+n → (full j).1.1.val % 2 ≠ 0)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :
    let D := physicalT3ChainCanonicalDatum black edge orb full hB hW
    let d := D.val
    let ext (i : Fin d.external) := full (Fin.natAdd (n+n) (Fin.cast D.property.2 i))
    ∃ (e : Fin (d.pairs+d.pairs+d.external) ≃ Fin (n+n+4))
      (σ τ : Fin d.pairs ≃ Fin n) (π : Fin d.external ≃ Fin 4),
      (∀ i j, e ((d.family.words i).get j) =
        physicalT3ChainChildOrder black edge orb ⟨i, Fin.cast (d.length i) j⟩) ∧
      ((fun j => full (e (Fin.castAdd d.external j))) ∈ F.internal d.pairs →
        ∃ v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs),
          v.2.1.trans (finCongr D.property.2) = π ∧
          v.2.2.1.val = (fun j => full (e (Fin.castAdd d.external j))) ∧
          (∀ l, (forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
            (fun e => e.1.2) v.2.2.2.1.val).dist
              (d.family.owner (Fin.natAdd (d.pairs+d.pairs) (π.symm l))) (orb.1 none) =
            length l) ∧
          List.map σ (contractionHistoryBlack v.2.2.2.2.val) =
            List.map τ (contractionHistoryWhite v.2.2.2.2.val) ∧
          (∀ i j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
            full (e ((d.family.words i).get j))) ∧
          ∀ i, d.mask i (Prod.fst ∘ physicalT3PlaneChildWord
            (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i)) := by
  intro D d ext
  let order := physicalT3ChainChildOrder black edge orb
  let degree := physicalT3ChainChildDegree orb.1
  obtain ⟨e, hword, howner, hb, hw, he⟩ := physicalT3_quarticCorrectionDatum_occurrenceEquiv
    (Nat.succ_pos _) degree (physicalT3_chainChildDegree_even orb.1) order (Prod.fst ∘ full) hB hW
  obtain ⟨σ,τ,π,hσ,hτ,hπ⟩ := quarticCorrectionLabelBlocks D.property.1 D.property.2 e hb hw he
  have hown j : d.family.owner j =
      orb.1 (physicalT3ChainSlotOwner (physicalT3ChainGroupedSlots black edge (e j))) :=
    (howner j).trans (physicalT3_chainChildOrder_owner black edge orb (e j))
  have hlen i : (d.family.words i).length = if i = orb.1 none then 4 else 2 := by
    rw [d.length]
    change physicalT3ChainChildDegree orb.1 i + 2 = _
    by_cases hi : i = orb.1 none
    · subst i
      simp [physicalT3ChainChildDegree]
    · rw [if_neg hi]
      have hne : orb.1.symm i ≠ none := fun he => hi (orb.1.symm_apply_eq.mp he)
      cases he : orb.1.symm i with
      | none => exact (hne he).elim
      | some st => simp [physicalT3ChainChildDegree, he]
  have hw' (i : Fin (n+1)) (j : Fin (d.family.words i).length) :
      e ((d.family.words i).get j) = order ⟨i, Fin.cast (d.length i) j⟩ :=
    hword i j
  refine ⟨e,σ,τ,π,hw',?_⟩
  intro hz
  have realization {q t : ℕ} (hq : q = n) (ht : t = 4)
      (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+t))
      (e : Fin (q+q+t) ≃ Fin (n+n+4))
      (σ τ : Fin q ≃ Fin n) (π : Fin t ≃ Fin 4)
      (hσ : ∀ i, e (Fin.castAdd t (Fin.castAdd q i)) = Fin.castAdd 4 (Fin.castAdd n (σ i)))
      (hτ : ∀ i, e (Fin.castAdd t (Fin.natAdd q i)) = Fin.castAdd 4 (Fin.natAdd n (τ i)))
      (hπ : ∀ i, e (Fin.natAdd (q+q) i) = Fin.natAdd (n+n) (π i))
      (hown : ∀ j, a.owner j =
        orb.1 (physicalT3ChainSlotOwner (physicalT3ChainGroupedSlots black edge (e j))))
      (hlen : ∀ i, (a.words i).length = if i = orb.1 none then 4 else 2)
      (hz : (fun j => full (e (Fin.castAdd t j))) ∈ F.internal q) :
      let ext (i : Fin t) := full (Fin.natAdd (n+n) (Fin.cast ht i))
      ∃ v : PhysicalT3ProductionVertex a [] (F.internal q),
        v.2.1.trans (finCongr ht) = π ∧
        v.2.2.1.val = (fun j => full (e (Fin.castAdd t j))) ∧
        (∀ l, (forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
          (fun e => e.1.2) v.2.2.2.1.val).dist
            (a.owner (Fin.natAdd (q+q) (π.symm l))) (orb.1 none) = length l) ∧
        List.map σ (contractionHistoryBlack v.2.2.2.2.val) =
          List.map τ (contractionHistoryWhite v.2.2.2.2.val) ∧
        ∀ i j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
          full (e ((a.words i).get j)) := by
    subst q
    subst t
    intro ext
    obtain ⟨v,hp,hz',hdepth,hpair,hword,_⟩ := physicalT3_chainVertex_of_groupedLabels length black edge
      orb.1 a hlen F full g e σ τ π hσ hτ hπ hown hz
    refine ⟨v, ?_, hz', hdepth, hpair, hword⟩
    rw [hp]
    exact Equiv.ext (fun _ => rfl)
  obtain ⟨v,hpv,hz',hdepth,hpairs,hv⟩ := realization D.property.1 D.property.2 d.family e σ τ π
    hσ hτ hπ hown hlen hz
  refine ⟨v,hpv,hz',hdepth,hpairs,hv,fun i => ?_⟩
  have hm := physicalT3_quarticCorrectionDatum_mask (Nat.succ_pos _) degree
    (physicalT3_chainChildDegree_even orb.1) order (Prod.fst ∘ full) hB hW i
  change d.mask i (fun j => (full (order ⟨i, Fin.cast (d.length i) j⟩)).1) at hm
  have heval : Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i =
      (fun j => (full (order ⟨i, Fin.cast (d.length i) j⟩)).1) := by
    funext j
    exact congrArg Prod.fst ((hv i j).trans (congrArg full (hw' i j)))
  exact (congrArg (d.mask i) heval).mpr hm

end TiltedIsing.Impl.RG.Packet3
