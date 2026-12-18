-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionOrbit
import Mathlib.Tactic

/-! # The labels of a binary correction address before site evaluation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

/-- The original six labels in the order of the two child words.
Labels zero and one are the contracted black and white slots.
The remaining labels are in receiving order. -/
@[expose] def binaryCorrectionLabels {q n : ℕ}
    (hq : q = 1) (hn : n = 4) (π : Equiv.Perm (Fin n)) :
    Fin (q + q + n) → Fin 6 :=
  Fin.append (fun j => ⟨j.val, by have := j.isLt; omega⟩)
    (fun j => ⟨2 + (π j).val, by have := (π j).isLt; omega⟩)

/-- Read the ordered labels from the two child words of an address. -/
@[expose] noncomputable def binaryBranchLabels (F : PhysicalT3PlaneShellCutoff)
    (a : BinaryBranchAddress F) : List (Fin 6) :=
  if hq : a.1.val.pairs = 1 then
    let labels := binaryCorrectionLabels hq a.1.property.2 a.2.2.1
    List.ofFn (labels ∘ (a.1.val.family.words 0).get) ++
      List.ofFn (labels ∘ (a.1.val.family.words 1).get)
  else []

/-- Read the labels of a binary branch with precisely one contracted pair. -/
theorem binaryBranchLabels_mk (F : PhysicalT3PlaneShellCutoff) (d : JetKernelOneStepColorDatum 2)
    (hb : (⟨0,d⟩ : Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ F.branch)
    (hq : d.pairs = 1) (hn : d.external = 4)
    (v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs)) :
    let labels := binaryCorrectionLabels hq hn v.2.1
    binaryBranchLabels F ⟨⟨d,hb,hn⟩,v⟩ =
      List.ofFn (labels ∘ (d.family.words 0).get) ++
        List.ofFn (labels ∘ (d.family.words 1).get) := by
  unfold binaryBranchLabels
  exact dite_eq_left hq

/-- Evaluation of the labels gives the actual occurrence word, for any
site assignment. Repeated sites therefore leave the label order intact. -/
theorem physicalT3_binaryCorrectionOccurrences_eq_labels {q n : ℕ}
    (hq : q = 1) (hn : n = 4) {a : GaussianOccurrenceFamily (Fin 2) (q + q + n)}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (full : Fin 6 → JetLeg × Pt) (v : PhysicalT3ProductionVertex a [] S)
    (hv : v.2.2.1.val = correctionOrbitInternal full hq) :
    let ext := correctionOrbitExternal full hn
    physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v =
      full ∘ binaryCorrectionLabels hq hn v.2.1 := by
  intro ext
  funext j
  change Fin.append v.2.2.1.val (ext ∘ v.2.1) j = _
  rw [hv]
  refine Fin.addCases (m := q + q) (n := n) ?_ ?_ j
  · intro k
    simp only [binaryCorrectionLabels, Function.comp_apply, Fin.append_left]
    rfl
  · intro k
    simp only [binaryCorrectionLabels, Function.comp_apply, Fin.append_right]
    rfl

private theorem binaryCorrectionChildWord_eq_of_labels {q n : ℕ}
    (hq : q = 1) (hn : n = 4) {a : GaussianOccurrenceFamily (Fin 2) (q+q+n)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)} (full : Fin 6 → JetLeg × Pt)
    (v : PhysicalT3ProductionVertex a [] S) (hz : v.2.2.1.val = correctionOrbitInternal full hq)
    (i : Fin 2) (word : Fin (a.words i).length → Fin 6)
    (hw : ∀ j, binaryCorrectionLabels hq hn v.2.1 ((a.words i).get j) = word j) :
    let ext := correctionOrbitExternal full hn
    ∀ j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
      full (word j) := by
  intro ext j
  have he := physicalT3_binaryCorrectionOccurrences_eq_labels hq hn full v hz
  change physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v ((a.words i).get j) = _
  rw [he, Function.comp_apply, hw]

private theorem list_ofFn_eq_of_cast_apply {m n : ℕ} (hlen : m = n)
    (a : Fin m → Fin 6) (b : Fin n → Fin 6)
    (h : ∀ j, a j = b (Fin.cast hlen j)) :
    List.ofFn a = List.ofFn b := by
  subst n
  exact congrArg List.ofFn (funext h)

/-- The sign and the original ordered labels of a physical binary address.
The canonical datum and receiving permutation are chosen on labels, and
the physical internal tuple is inserted through the prescribed cut. -/
theorem physicalT3_binaryCorrectionAddress_labels_of_order
    (degree : Fin 2 → ℕ) (even : ∀ i, Even (degree i + 2))
    (order : (Σ i : Fin 2, Fin (degree i + 2)) ≃ Fin 6)
    (full : Fin 6 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (hjoin : (order.symm 0).1 ≠ (order.symm 1).1)
    (r : Equiv.Perm (Fin 6))
    (hr : List.ofFn r = (List.ofFn (fun j : Fin (degree 0 + 2) => order ⟨0,j⟩)) ++
      List.ofFn (fun j : Fin (degree 1 + 2) => order ⟨1,j⟩)) :
    let D := physicalT3BinaryQuarticCorrectionDatum degree even order (Prod.fst ∘ full) hB hW
    let d := D.val
    let z := correctionOrbitInternal full D.property.1
    ∀ (F : PhysicalT3PlaneShellCutoff), z ∈ F.internal d.pairs →
      ∃ v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs),
        v.2.2.1.val = z ∧
        (∀ i (j : Fin (d.family.words i).length),
          let ext := correctionOrbitExternal full D.property.2
          physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
            full (order ⟨i, Fin.cast (d.length i) j⟩)) ∧
        (let labels := binaryCorrectionLabels D.property.1 D.property.2 v.2.1
         List.ofFn (labels ∘ (d.family.words 0).get) ++
           List.ofFn (labels ∘ (d.family.words 1).get) = List.ofFn r) ∧
        (v.2.1.sign : ℂ) * d.family.wickSign = (r.sign : ℂ) := by
  intro D d z F hz
  let labelled (k : Fin 6) : JetLeg × Pt := ((full k).1, (k.val, 0))
  have hlabelled : Function.Injective labelled := by
    intro j k h
    exact Fin.ext (Int.ofNat_inj.mp (congrArg (fun x : JetLeg × Pt => x.2.1) h))
  let F₀ : PhysicalT3PlaneShellCutoff :=
    { F with internal := fun q => if h : q = 1 then {correctionOrbitInternal labelled h} else ∅ }
  have hcut : correctionOrbitInternal labelled D.property.1 ∈ F₀.internal d.pairs := by
    have hq : d.pairs = 1 := D.property.1
    simp only [F₀, dite_eq_left hq, Finset.mem_singleton]
  obtain ⟨a, ha, hwords, hsign⟩ :=
    physicalT3_binaryQuarticCorrectionAddress_sign_of_order degree even order labelled hlabelled
      hB hW hjoin r hr F₀ hcut
  let v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs) :=
    (a.1, a.2.1, ⟨z,hz⟩, a.2.2.2)
  let labels := binaryCorrectionLabels D.property.1 D.property.2 v.2.1
  have hlabel (i : Fin 2) (j : Fin (d.family.words i).length) :
      labels ((d.family.words i).get j) = order ⟨i, Fin.cast (d.length i) j⟩ := by
    apply hlabelled
    have he := physicalT3_binaryCorrectionOccurrences_eq_labels D.property.1 D.property.2 labelled a ha
    change labelled (binaryCorrectionLabels D.property.1 D.property.2 a.2.1 ((d.family.words i).get j)) = _
    exact (congrFun he ((d.family.words i).get j)).symm.trans (hwords i j)
  refine ⟨v, rfl, ?_, ?_, hsign⟩
  · intro i
    exact binaryCorrectionChildWord_eq_of_labels D.property.1 D.property.2 full v
      (show v.2.2.1.val = z from rfl) i _ (hlabel i)
  · have hf (i : Fin 2) :
        List.ofFn (labels ∘ (d.family.words i).get) =
          List.ofFn (fun j : Fin (degree i + 2) => order ⟨i,j⟩) :=
      list_ofFn_eq_of_cast_apply
        (show (d.family.words i).length = degree i + 2 from d.length i)
        (labels ∘ (d.family.words i).get) (fun j => order ⟨i,j⟩) (hlabel i)
    exact (congrArg₂ List.append (hf 0) (hf 1)).trans hr.symm

end TiltedIsing.Impl.RG.Packet3
