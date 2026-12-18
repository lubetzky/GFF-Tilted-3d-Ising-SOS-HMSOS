-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFullAddress
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalSelf

/-! # The native unary self index for a labelled sextic correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The permutation of the six labels in the original unary child order. -/
@[expose] def unarySexticOrder (order : (Σ _ : Fin 1, Fin 6) ≃ Fin 6) : Equiv.Perm (Fin 6) :=
  (show Fin 6 ≃ (Σ _ : Fin 1, Fin 6) from
    { toFun := fun j => ⟨0, j⟩
      invFun := fun j => j.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i, j⟩
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl }).trans order

private theorem unarySexticAddress_sign {q n : ℕ} (hq : q = 1) (hn : n = 4)
    (a : GaussianOccurrenceFamily (Fin 1) (q+q+n)) (ha : (a.words 0).length = 6)
    (order : (Σ _ : Fin 1, Fin 6) ≃ Fin 6)
    (e : Fin (q+q+n) ≃ Fin 6) (π : Fin n ≃ Fin 4)
    (hZ : ∀ i : Fin (q+q), e (Fin.castAdd n i) =
      Fin.castAdd 4 (Fin.cast (congrArg₂ (· + ·) hq hq) i))
    (hπ : ∀ i, e (Fin.natAdd (q+q) i) = Fin.natAdd 2 (π i))
    (hword : ∀ j, e ((a.words 0).get j) = order ⟨0, Fin.cast ha j⟩) :
    (Equiv.Perm.sign (π.trans (finCongr hn.symm)) : ℂ) * a.wickSign =
      ((unarySexticOrder order).sign : ℂ) := by
  subst q n
  let out : Equiv.Perm (Fin 6) :=
    finSumFinEquiv.permCongr ((1 : Equiv.Perm (Fin 2)).sumCongr π)
  have hOut : e = out := by
    apply Equiv.ext
    refine Fin.addCases (m := 2) (n := 4) ?_ ?_
    · intro i
      rw [hZ]
      simp only [out, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.Perm.one_apply, finSumFinEquiv_apply_left]
      rfl
    · intro i
      rw [hπ]
      simp only [out, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  let W := gaussianOccurrencePermutation _ a.partition
  have hW : (fun j : Fin 6 => (a.words 0).get (Fin.cast ha.symm j)) = W := by
    apply List.ofFn_injective
    rw [gaussianOccurrencePermutation_ofFn,
      show (Finset.univ : Finset (Fin 1)).sort (· ≤ ·) = [0] by rw [Fin.sort_univ]; rfl]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (List.ofFn_congr ha ((a.words 0).get)).symm.trans (List.ofFn_get _)
  have hperm : out * W = unarySexticOrder order := by
    apply Equiv.ext
    intro i
    change out (W i) = order ⟨0, i⟩
    rw [← hW, ← hOut]
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using hword (Fin.cast ha.symm i)
  rw [← hperm, GaussianOccurrenceFamily.wickSign]
  simp [out, W, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, pairNormalization,
    Units.val_mul, Int.cast_mul]

/-- A unary one-pair quartic-output datum belongs to the independent
canonical self carrier. The reconstruction keeps the actual retained
occurrences and their colour mask. -/
theorem physicalT3_canonicalSelfIndex_of_onePairQuartic
    (d : JetKernelOneStepColorDatum 1) (hq : d.pairs = 1) (hn : d.external = 4) :
    ∃ c : JetKernelOneStepCanonicalSelfIndex, c.1 = 4 ∧ c.2.1.val = 0 ∧ c.datum = d := by
  have hdegree : d.degree = fun _ => 4 := by
    have h := d.total_degree
    simp only [Fin.sum_univ_one, hq, hn] at h
    funext i
    rw [Subsingleton.elim i 0]
    omega
  have hretained : d.retained = fun _ => 4 := by
    have h := d.external_eq
    simp only [Fin.sum_univ_one, hn] at h
    funext i
    rw [Subsingleton.elim i 0]
    exact h.symm
  cases d with
  | mk arity_pos degree retained selection color balanced nonconstant even =>
    change degree = (fun _ => 4) at hdegree
    change retained = (fun _ => 4) at hretained
    subst degree
    subst retained
    let fiber : JetKernelOneStepColorFiber (fun _ : Fin 1 => 4) (fun _ => 4) selection :=
      ⟨color, balanced, nonconstant, even⟩
    let c : JetKernelOneStepCanonicalSelfIndex := ⟨4, ⟨0, by decide⟩, selection, fiber⟩
    exact ⟨c, rfl, rfl, rfl⟩

private theorem unarySexticAddress_of_slotEquiv (d : JetKernelOneStepColorDatum 1)
    (hq : d.pairs = 1) (hn : d.external = 4) (h₆ : (d.family.words 0).length = 6)
    (order : (Σ _ : Fin 1, Fin 6) ≃ Fin 6) (full : Fin 6 → JetLeg × Pt)
    (F : PhysicalT3PlaneShellCutoff)
    (e : Fin (d.pairs+d.pairs+d.external) ≃ Fin 6)
    (hword : ∀ j, e ((d.family.words 0).get j) = order ⟨0, Fin.cast h₆ j⟩)
    (hblack : ∀ i : Fin d.pairs,
      quarticCorrectionBlockRole 1 (e (Fin.castAdd d.external (Fin.castAdd d.pairs i))) = .fastBlack)
    (hwhite : ∀ i : Fin d.pairs,
      quarticCorrectionBlockRole 1 (e (Fin.castAdd d.external (Fin.natAdd d.pairs i))) = .fastWhite)
    (hrecv : ∀ i : Fin d.external,
      quarticCorrectionBlockRole 1 (e (Fin.natAdd (d.pairs+d.pairs) i)) = .external)
    (hm : d.mask 0 (fun j => (full (order ⟨0, Fin.cast h₆ j⟩)).1)) :
    let z (i : Fin (d.pairs+d.pairs)) :=
      full (Fin.castAdd 4 (Fin.cast (congrArg₂ (· + ·) hq hq) i))
    let ext (i : Fin d.external) := full (Fin.natAdd 2 (Fin.cast hn i))
    ∀ (_ : z ∈ F.internal d.pairs)
      (hist : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex),
    ∃ v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs),
      v.2.2.1.val = z ∧ v.2.2.2 = hist ∧
      d.mask 0 (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 0) ∧
      (v.2.1.sign : ℂ) * d.family.wickSign = ((unarySexticOrder order).sign : ℂ) ∧
      ∀ j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 0 j =
        full (order ⟨0, Fin.cast h₆ j⟩) := by
  obtain ⟨σ, τ, π, hσ, hτ, hπ⟩ := quarticCorrectionLabelBlocks hq hn e hblack hwhite hrecv
  have hz_eq (i : Fin (d.pairs+d.pairs)) :
      e (Fin.castAdd d.external i) = Fin.castAdd 4 (Fin.cast (congrArg₂ (· + ·) hq hq) i) := by
    refine Fin.addCases (m := d.pairs) (n := d.pairs) ?_ ?_ i
    · intro j
      rw [hσ]
      apply Fin.ext
      have hj : j.val = 0 := by have := j.isLt; omega
      simp [hj]
    · intro j
      rw [hτ]
      apply Fin.ext
      have hj : j.val = 0 := by have := j.isLt; omega
      simp [hj, hq]
  intro z ext hz hist
  have hZ (i : Fin (d.pairs+d.pairs)) : full (e (Fin.castAdd d.external i)) = z i :=
    congrArg full (hz_eq i)
  have hz' : (fun i => full (e (Fin.castAdd d.external i))) ∈ F.internal d.pairs :=
    (funext hZ).symm ▸ hz
  have hadd := physicalT3_quarticCorrectionAddress_of_labels (r := 0) (q := 1)
    d e π hπ hn full F hist
  dsimp only at hadd
  obtain ⟨v, hv, hh, hread, hperm⟩ := hadd hz'
  have hchild (j : Fin (d.family.words 0).length) :
      physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 0 j =
        full (order ⟨0, Fin.cast h₆ j⟩) :=
    (congrFun hread ((d.family.words 0).get j)).trans (congrArg full (hword j))
  have hpv : v.2.1 = π.trans (finCongr hn.symm) :=
    Equiv.ext fun i => Fin.ext (congrArg (fun j : Fin 4 => j.val) (hperm i))
  refine ⟨v, hv.trans (funext hZ), hh, ?_, ?_, hchild⟩
  · have hy : Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 0 =
        fun j => (full (order ⟨0, Fin.cast h₆ j⟩)).1 :=
      funext fun j => congrArg Prod.fst (hchild j)
    exact (congrArg (d.mask 0) hy).mpr hm
  · rw [hpv]
    exact unarySexticAddress_sign hq hn d.family h₆ order e π hz_eq hπ hword

/-- Realize any labelled sextic query on the native unary self carrier
with the original order of its input slots. The first two labels are
the fixed black and white pairing and the remaining four labels give
the ordered output query. The internal window and the native history
are those of the physical correction. -/
theorem physicalT3_planeSexticSelf_address_of_labels
    (order : (Σ _ : Fin 1, Fin 6) ≃ Fin 6) (full : Fin 6 → JetLeg × Pt)
    (hB : ∀ j, j.val < 1 → (full j).1.1.val % 2 = 0)
    (hW : ∀ j, 1 ≤ j.val → j.val < 2 → (full j).1.1.val % 2 ≠ 0)
    (F : PhysicalT3PlaneShellCutoff) :
    let D := physicalT3QuarticCorrectionDatum (r := 1) (q := 1) (by decide)
      (fun _ => 4) (fun _ => by decide) order (Prod.fst ∘ full) hB hW
    let d := D.val
    let z (i : Fin (d.pairs+d.pairs)) :=
      full (Fin.castAdd 4 (Fin.cast (congrArg₂ (· + ·) D.property.1 D.property.1) i))
    let ext (i : Fin d.external) := full (Fin.natAdd 2 (Fin.cast D.property.2 i))
    (∃ c : JetKernelOneStepCanonicalSelfIndex, c.1 = 4 ∧ c.2.1.val = 0 ∧ c.datum = d) ∧
      ∀ (_ : z ∈ F.internal d.pairs)
        (hist : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex),
      ∃ v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs),
        v.2.2.1.val = z ∧ v.2.2.2 = hist ∧
        d.mask 0 (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 0) ∧
        (v.2.1.sign : ℂ) * d.family.wickSign = ((unarySexticOrder order).sign : ℂ) ∧
        ∀ j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 0 j =
          full (order ⟨0, Fin.cast (d.length 0) j⟩) := by
  intro D d z ext
  have hq : d.pairs = 1 := D.property.1
  have hn : d.external = 4 := D.property.2
  refine ⟨physicalT3_canonicalSelfIndex_of_onePairQuartic d hq hn, ?_⟩
  have hlabels := physicalT3_quarticCorrectionDatum_occurrenceEquiv (r := 1) (q := 1)
    (by decide) (fun _ => 4) (fun _ => by decide) order (Prod.fst ∘ full) hB hW
  change ∃ e : Fin (d.pairs+d.pairs+d.external) ≃ Fin 6,
    (∀ i j, e ((d.family.words i).get j) = order ⟨i, Fin.cast (d.length i) j⟩) ∧
    _ at hlabels
  obtain ⟨e, hword, _, hblack, hwhite, hrecv⟩ := hlabels
  have hm := physicalT3_quarticCorrectionDatum_mask (r := 1) (q := 1)
    (by decide) (fun _ => 4) (fun _ => by decide) order (Prod.fst ∘ full) hB hW 0
  exact unarySexticAddress_of_slotEquiv d hq hn (d.length 0) order full F e
    (hword 0) hblack hwhite hrecv hm

end TiltedIsing.Impl.RG.Packet3
