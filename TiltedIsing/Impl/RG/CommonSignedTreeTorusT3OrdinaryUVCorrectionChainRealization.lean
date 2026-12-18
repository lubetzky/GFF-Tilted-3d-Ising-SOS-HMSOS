-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainRealizes
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionDatumReadback
import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import Mathlib.Tactic

/-! # Realization and readback of the original canonical branch datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Transport a full word equality through its child positions. -/
private theorem childWord_eq_of_occurrences {q t r : ℕ}
    {a : GaussianOccurrenceFamily (Fin r) (q+q+t)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S) (ext : Fin t → JetLeg × Pt)
    (full : Fin (q+q+t) → JetLeg × Pt)
    (h : physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v = full)
    (i : Fin r) (j : Fin (a.words i).length) :
    physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j = full ((a.words i).get j) :=
  congrFun h ((a.words i).get j)

/-- A canonical datum on which a placement is realized is the literal
canonical datum constructed from the grouped chain coordinates. -/
theorem physicalT3_chainRealizes_eq_datum {ι : Type*} (coord : ι → JetLeg × Pt)
    {output : Fin 4 → ι} {n : ℕ} (F : PhysicalT3PlaneShellCutoff)
    (d : JetKernelOneStepColorDatum (n+1)) (ht : d.external = 4)
    (v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs)) (tag : Fin (n+1))
    (b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output n)
    (h : PhysicalT3ChainRealizes coord ht d.family (F := F) v tag b)
    (hm : ∀ i, d.mask i (Prod.fst ∘ physicalT3PlaneChildWord
      (fun j => (coord (output (Fin.cast ht j))).1)
      (fun j => (coord (output (Fin.cast ht j))).2) v i)) :
    d = (physicalT3ChainPlacementDatum coord b).val := by
  rcases h with ⟨_,e,σ,τ,degree,hB,hW,hE,_,hword,hfull⟩
  let full := coord ∘ physicalT3ChainCoordinates b
  have blocks {q t : ℕ} (e : Fin (q+q+t) ≃ Fin (n+n+4)) (σ τ : Fin q ≃ Fin n)
      (π : Fin t → Fin 4)
      (hB : ∀ i, e (Fin.castAdd t (Fin.castAdd q i)) = Fin.castAdd 4 (Fin.castAdd n (σ i)))
      (hW : ∀ i, e (Fin.castAdd t (Fin.natAdd q i)) = Fin.castAdd 4 (Fin.natAdd n (τ i)))
      (hE : ∀ i, e (Fin.natAdd (q+q) i) = Fin.natAdd (n+n) (π i))
      (j : Fin (q+q+t)) : q+q ≤ j.val ↔ n+n ≤ (e j).val := by
    refine j.addCases (fun k => ?_) (fun k => ?_)
    · refine k.addCases (fun i => ?_) (fun i => ?_)
      · rw [hB]
        simp only [Fin.val_castAdd]
        have := i.isLt
        have := (σ i).isLt
        omega
      · rw [hW]
        simp only [Fin.val_castAdd,Fin.val_natAdd]
        have := i.isLt
        have := (τ i).isLt
        omega
    · rw [hE]
      simp only [Fin.val_natAdd, Nat.le_add_right]
  have he := blocks e σ τ _ hB hW hE
  let black (l : Fin 4) := decide ((coord (output l)).1.1.val % 2 = 0)
  let edge := physicalT3ChainLinkOrder b.1
  have hdeg : d.degree = physicalT3ChainChildDegree b.2.2.1 := by
    funext i
    have hh := (d.length i).symm.trans (degree i)
    omega
  have hrebuild (f : Fin (n+1) → ℕ) (hf : d.degree = f)
      (hEven : ∀ i, Even (f i+2))
      (order : (Σ i : Fin (n+1), Fin (f i+2)) ≃ Fin (n+n+4))
      (hw : ∀ i j, e ((d.family.words i).get j) = order ⟨i,Fin.cast ((d.length i).trans
        (congrArg (fun f : Fin (n+1) → ℕ => f i+2) hf)) j⟩)
      (hcB : ∀ j, j.val < n → (full j).1.1.val % 2 = 0)
      (hcW : ∀ j, n ≤ j.val → j.val < n+n → (full j).1.1.val % 2 ≠ 0) :
      (physicalT3QuarticCorrectionDatum d.arity_pos f hEven order (Prod.fst ∘ full) hcB hcW).val = d := by
    subst f
    apply physicalT3_quarticCorrectionDatum_eq_of_slotReadback d order (Prod.fst ∘ full) hcB hcW e he hw
    intro i
    have h := hm i
    have hp : (Prod.fst ∘ physicalT3PlaneChildWord
        (fun j => (coord (output (Fin.cast ht j))).1)
        (fun j => (coord (output (Fin.cast ht j))).2) v i) =
        (fun j => (full (e ((d.family.words i).get j))).1) := by
      funext j
      exact congrArg Prod.fst (childWord_eq_of_occurrences v _ _ hfull i j)
    exact (Iff.of_eq (congrArg (d.mask i) hp)).mp h
  change d = (physicalT3ChainPlacementDatum coord b).val
  unfold physicalT3ChainPlacementDatum physicalT3ChainCanonicalDatum
  exact (hrebuild _ hdeg _ _ hword _ _).symm

/-- A realized placement has passing colour support on the actual
contracted and quadratic slots, independently of its numerical weight. -/
theorem physicalT3_chainRealizes_colorSupport {ι : Type*} (coord : ι → JetLeg × Pt)
    {output : Fin 4 → ι} {n q : ℕ}
    (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4)) (F : PhysicalT3PlaneShellCutoff)
    (v : PhysicalT3ProductionVertex a [] (F.internal q)) (tag : Fin (n+1))
    (b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output n)
    (h : PhysicalT3ChainRealizes coord rfl a (F := F) v tag b) :
    physicalT3QuarticCorrectionColorSupport v tag (Prod.fst ∘ coord ∘ output)
      (Prod.snd ∘ coord ∘ output) := by
  rcases h with ⟨hp,e,σ,τ,hd,hB,hW,hE,hpair,hword,hfull⟩
  constructor
  · intro ij _
    have hblack := congrFun hfull (Fin.castAdd 4 (Fin.castAdd q ij.1))
    have hwhite := congrFun hfull (Fin.castAdd 4 (Fin.natAdd q ij.2))
    rw [physicalT3PlaneOccurrences, jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply, Function.comp_apply, hB] at hblack
    rw [physicalT3PlaneOccurrences, jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply, Function.comp_apply, hW] at hwhite
    rw [hblack,hwhite]
    have hb := physicalT3_chainCoordinates_contracted b (σ ij.1) true
    have hw := physicalT3_chainCoordinates_contracted b (τ ij.2) false
    refine ⟨decide_eq_true_eq.mp hb,?_⟩
    have hn : (coord (physicalT3ChainCoordinates b (Fin.castAdd 4 (Fin.natAdd n (τ ij.2))))).1.1.val % 2 ≠ 0 :=
      of_decide_eq_false hw
    omega
  · intro i hi j k hjk
    have hj := childWord_eq_of_occurrences v (coord ∘ output) _ hfull i j
    have hk := childWord_eq_of_occurrences v (coord ∘ output) _ hfull i k
    rw [hj,hk,Function.comp_apply,Function.comp_apply,Function.comp_apply,Function.comp_apply,hword,hword]
    intro he
    exact physicalT3_chainCoordinates_quad b i (fun h => hi (h.trans hp))
      (Fin.cast (hd i) j) (Fin.cast (hd i) k) ((Fin.cast_injective _).ne hjk)
      (congrArg (fun s : ℕ => decide (s = 0)) he)

/-- The canonical branch of a placement occurs on the native carrier
whenever the finite cut contains every internal word from the section. -/
theorem physicalT3_chainPlacement_realizes_of_internalCut {ι : Type*} (coord : ι → JetLeg × Pt)
    {output : Fin 4 → ι} {n : ℕ} (F : PhysicalT3PlaneShellCutoff)
    (b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output n)
    (hS : ∀ q (z : Fin (q+q) → ι), (coord ∘ z) ∈ F.internal q) :
    let D := physicalT3ChainPlacementDatum coord b
    let d := D.val
    let ext (i : Fin d.external) := coord (output (Fin.cast D.property.2 i))
    ∃ v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs),
      PhysicalT3ChainRealizes coord D.property.2 d.family (F := F) v (b.2.2.1 none) b ∧
      ∀ i, d.mask i (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i) := by
  intro D d ext
  let black (l : Fin 4) := decide ((coord (output l)).1.1.val % 2 = 0)
  let edge := physicalT3ChainLinkOrder b.1
  let orb := b.2.2
  let order := physicalT3ChainChildOrder black edge orb
  let full := coord ∘ physicalT3ChainCoordinates b
  obtain ⟨L,R⟩ : (∀ j, j.val < n → (full j).1.1.val % 2 = 0) ∧
      (∀ j, n ≤ j.val → j.val < n+n → (full j).1.1.val % 2 ≠ 0) := by
    constructor
    · intro j hj
      let i : Fin n := ⟨j.val,hj⟩
      have h := physicalT3_chainCoordinates_contracted b i true
      rw [if_pos rfl, show Fin.castAdd 4 (Fin.castAdd n i) = j from Fin.ext rfl] at h
      exact decide_eq_true_eq.mp h
    · intro j h₁ h₂
      let i : Fin n := ⟨j.val-n,by omega⟩
      have hj : Fin.castAdd 4 (Fin.natAdd n i) = j := by
        apply Fin.ext
        simp only [Fin.val_castAdd,Fin.val_natAdd,i]
        omega
      have h := physicalT3_chainCoordinates_contracted b i false
      rw [if_neg Bool.false_ne_true,hj] at h
      exact of_decide_eq_false h
  obtain ⟨e,hword,_,hb,hw,he⟩ := physicalT3_quarticCorrectionDatum_occurrenceEquiv
    (Nat.succ_pos _) (physicalT3ChainChildDegree orb.1) (physicalT3_chainChildDegree_even orb.1)
    order (Prod.fst ∘ full) L R
  obtain ⟨σ,τ,π,hB,hW,hE⟩ := quarticCorrectionLabelBlocks D.property.1 D.property.2 e hb hw he
  have produce {q t : ℕ} (hq : q = n) (ht : t = 4)
      (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+t))
      (e : Fin (q+q+t) ≃ Fin (n+n+4)) (σ τ : Fin q ≃ Fin n) (π : Fin t ≃ Fin 4)
      (hd : ∀ i, (a.words i).length = physicalT3ChainChildDegree orb.1 i+2)
      (hword : ∀ i j, e ((a.words i).get j) = order ⟨i,Fin.cast (hd i) j⟩)
      (hB : ∀ i, e (Fin.castAdd t (Fin.castAdd q i)) = Fin.castAdd 4 (Fin.castAdd n (σ i)))
      (hW : ∀ i, e (Fin.castAdd t (Fin.natAdd q i)) = Fin.castAdd 4 (Fin.natAdd n (τ i)))
      (hE : ∀ i, e (Fin.natAdd (q+q) i) = Fin.natAdd (n+n) (π i)) :
      ∃ w : PhysicalT3ProductionVertex a [] (F.internal q),
        PhysicalT3ChainRealizes coord ht a (F := F) w (orb.1 none) b := by
    subst q
    subst t
    have hlen (i : Fin (n+1)) := (hd i).trans (physicalT3_chainChildDegree_add_two orb.1 i)
    have hown := physicalT3_chainGrouping_owner_of_word black edge orb a hd e hword
    obtain ⟨w,hπ,_,_,hmatch,hchild,_⟩ := physicalT3_chainVertex_of_groupedLabels b.1.val black edge
      orb.1 a hlen F full (fun _ _ => 0) e σ τ π hB hW hE hown
      (hS n (fun j => physicalT3ChainCoordinates b (e (Fin.castAdd 4 j))))
    refine ⟨w,rfl,e,σ,τ,hd,hB,hW,fun i => ?_,hmatch,hword,?_⟩
    · rw [hπ]
      exact hE i
    · funext j
      obtain ⟨⟨i,k⟩,rfl⟩ := (firstTreeOccurrenceSlot_bijective a).2 j
      have heq : (fun i : Fin 4 => full (Fin.natAdd (n+n) i)) = coord ∘ output :=
        funext fun i => congrArg coord (physicalT3_chainCoordinates_receiving b i)
      rw [heq] at hchild
      exact hchild i k
  obtain ⟨w,hw⟩ := produce D.property.1 D.property.2 d.family e σ τ π
    (fun i => d.length i) hword hB hW hE
  refine ⟨w,hw,fun i => ?_⟩
  rcases hw with ⟨_,e',_,_,hd',_,_,_,_,hword',hfull'⟩
  have hm := physicalT3_quarticCorrectionDatum_mask (Nat.succ_pos _)
    (physicalT3ChainChildDegree orb.1) (physicalT3_chainChildDegree_even orb.1)
    order (Prod.fst ∘ full) L R i
  change d.mask i (fun j => (full (order ⟨i,Fin.cast (d.length i) j⟩)).1) at hm
  have hEq : (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) w i) =
      (fun j => (full (order ⟨i,Fin.cast (d.length i) j⟩)).1) := by
    funext j
    exact congrArg Prod.fst ((childWord_eq_of_occurrences w ext _ hfull' i j).trans
      (congrArg full (hword' i j)))
  exact (Iff.of_eq (congrArg (d.mask i) hEq)).mpr hm

end TiltedIsing.Impl.RG.Packet3
