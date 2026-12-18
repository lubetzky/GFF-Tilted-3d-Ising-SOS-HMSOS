-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderThirdRecords

/-! # Pointwise finite-volume agreement of the decoded interface `I` (third stage)

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]) and Lemma 6.15 [`lem:physical-reconstruction`].  For a pair `(M, X)` of a physical tiling and a complete history over
its reference whose plane matching has orientation `2` over the origin (the event `A_3(o)`), the
decoder `interfaceDecode` applied to the encoded configuration reproduces the interface field of the
face-rooted history `interfacePalmHistory (M, X)` at every cube `c` such that the encoded surface
datum is not exceptional at the diagonal site of `c` and at the anchor site of the column of `c`
(`interfaceDecode_interface_agree`).

* a vertical defect of `X` covering the column is an atom's defect (`interfaceHistory_defect_to_atom`),
  so the group of that atom lists the column in its record at the anchor site
  (`interfaceDecThirdEntry_of_covered`), and the transition data recover the column
  (`interfaceColumnTransitionDataOf_value`, finitely many transitions by the fibre ends of `X`);
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical

noncomputable section

section Defects

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)

/-- The interface over a column in the support lift of a vertical defect is that defect's
configuration. -/
theorem interface_eq_defect_of_support
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 X.lower.finalSurface) (hd : d ∈ X.verticalDefects) (c : Cube)
    (hc : (c.1, c.2.1) ∈ axisSupportLift 2 d.support) :
    X.interface c = d.configuration c := by
  rw [X.interfaceIsPatch]
  exact combineAxisDefectFamily_eq_configuration_of_support _ X.verticalSeparated d hd c hc

/-- The interface over a column in the support lift of no vertical defect is the sorting field. -/
theorem interface_eq_final_of_no_support (c : Cube)
    (hq : ∀ d ∈ X.verticalDefects, (c.1, c.2.1) ∉ axisSupportLift 2 d.support) :
    X.interface c = X.lower.finalSurface c := by
  rw [X.interfaceIsPatch]
  exact combineAxisDefectFamily_eq_reference_of_no_support _ X.verticalSeparated c
    (fun d hd => hq d hd)

/-- **Atom to history**: a vertical defect of an atom is the support-preserving rebase of a vertical
defect of the history. -/
theorem interfaceAtom_defect_to_source
    {a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ} (ha : a ∈ interfaceHistoryAtoms X)
    (e : AxisTorusDefect n Θ₁ Θ₂ 2 a.history.lower.finalSurface)
    (he : e ∈ a.history.verticalDefects) :
    ∃ d ∈ X.verticalDefects, e.support = d.support ∧
      ∀ c : Cube, (c.1, c.2.1) ∈ axisSupportLift 2 d.support →
        e.configuration c = d.configuration c := by
  rw [interfaceHistoryAtoms_eq_image] at ha
  obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨d, -, hs, hc⟩ := interfaceBudgetIsolatedHistory_verticalDefect_to_source X C ⟨e, he⟩
  exact ⟨d.1, d.2, hs, fun c hc' => hc c hc'⟩

/-- **History to atom**: every vertical defect of the history is, with its support and its values
on the support, a vertical defect of an atom. -/
theorem interfaceHistory_defect_to_atom
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 X.lower.finalSurface) (hd : d ∈ X.verticalDefects) :
    ∃ a ∈ interfaceHistoryAtoms X,
      ∃ e : AxisTorusDefect n Θ₁ Θ₂ 2 a.history.lower.finalSurface,
        e ∈ a.history.verticalDefects ∧ e.support = d.support ∧
        ∀ c : Cube, (c.1, c.2.1) ∈ axisSupportLift 2 d.support →
          e.configuration c = d.configuration c := by
  let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
    (Sum.inr ⟨d, hd⟩)
  obtain ⟨e, he1, he2⟩ := interfaceBudgetIsolatedHistory_verticalDefect_of_source X ⟨d, hd⟩
  refine ⟨interfaceBudgetIsolatedGroup X C, ?_, e.1, e.2, he1, fun c hc => he2 c hc⟩
  rw [interfaceHistoryAtoms_eq_image]
  refine Finset.mem_image.mpr ⟨C, ?_, rfl⟩
  unfold interfaceBudgetBaseComponents
  simp

/-- The columns of the interface have finitely many transitions (fibre ends of an admissible
interface). -/
theorem interface_column_finite_transitions (w : ℤ × ℤ) :
    {k : ℤ | X.interface (w.1, w.2, k + 1) ≠ X.interface (w.1, w.2, k)}.Finite := by
  obtain ⟨K, hK, -⟩ := X.interfaceAdmissible
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K X.interface hK 2 (w.1, w.2, 0)
  have hfib : fiber 2 X.interface (w.1, w.2, 0) = fun z => X.interface (w.1, w.2, z) := by
    funext z
    simp [fiber, setCubeCoord]
  rw [hfib] at hends
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hends
  refine (Set.finite_Icc (L - 1) R).subset ?_
  intro k hk
  change X.interface (w.1, w.2, k + 1) ≠ X.interface (w.1, w.2, k) at hk
  simp only [Set.mem_Icc]
  by_contra hcon
  rw [not_and_or, not_le, not_le] at hcon
  rcases hcon with h | h
  · have h1 : X.interface (w.1, w.2, k) = true := hL k (by omega)
    have h2 : X.interface (w.1, w.2, k + 1) = true := hL (k + 1) (by omega)
    exact hk (h2.trans h1.symm)
  · have h1 : X.interface (w.1, w.2, k) = false := hR k (by omega)
    have h2 : X.interface (w.1, w.2, k + 1) = false := hR (k + 1) (by omega)
    exact hk (h2.trans h1.symm)

end Defects

section Records

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)

/-- The canonical third-stage entry of the column `w` in the record at the site `s`: the offset of
`w` from the column of the reference cube over `s`, and the transition data of the interface column
over `w` relative to the height of that reference cube. -/
def interfaceThirdPair (s w : ℤ × ℤ) : (ℤ × ℤ) × InterfaceColumnTransitionData :=
  (w - ((referenceCube (interfaceReferenceSurface M).1 s).1,
        (referenceCube (interfaceReferenceSurface M).1 s).2.1),
   interfaceColumnTransitionDataOf (fun k => X.interface (w.1, w.2, k))
     (referenceCube (interfaceReferenceSurface M).1 s).2.2)

/-- On the support lift of a vertical defect of an atom, the configuration of the defect is the
interface of the history. -/
theorem interfaceAtom_column_eq {a : InterfaceAtomOf M} (ha : a ∈ interfaceHistoryAtoms X)
    {e : AxisTorusDefect n Θ₁ Θ₂ 2 a.history.lower.finalSurface}
    (he : e ∈ a.history.verticalDefects) {w : ℤ × ℤ} (hw : w ∈ axisSupportLift 2 e.support)
    (k : ℤ) : e.configuration (w.1, w.2, k) = X.interface (w.1, w.2, k) := by
  obtain ⟨d, hd, hsupp, hconf⟩ := interfaceAtom_defect_to_source X ha e he
  have hw' : (((w.1, w.2, k) : Cube).1, ((w.1, w.2, k) : Cube).2.1) ∈
      axisSupportLift 2 d.support := by
    rw [← hsupp]
    exact hw
  rw [hconf _ hw', interface_eq_defect_of_support X d hd _ hw']

/-- **Every third-stage entry of a record is the canonical pair of a covered column.** -/
theorem interfaceGroupThirdStageSet_subset
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    {g : InterfaceGroupOf M} (hg : g ∈ interfaceHistoryGroups enl X) (s : ℤ × ℤ)
    {p : (ℤ × ℤ) × InterfaceColumnTransitionData} (hp : p ∈ interfaceGroupThirdStageSet enl g s) :
    ∃ w : ℤ × ℤ, (∃ d ∈ X.verticalDefects, w ∈ axisSupportLift 2 d.support) ∧
      blackVertex (interfaceColumnAnchorSite
          (TiltedIsing.columnHeight (interfaceReferenceSurface M).1) w) ∈
        planarComponent (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl g) (blackVertex s) ∧
      p = interfaceThirdPair M X s w := by
  obtain ⟨a, ha, e, he, w, hw, hcomp, rfl⟩ := hp
  have haX : a ∈ interfaceHistoryAtoms X := interfaceHistoryGroups_atoms_subset enl X g hg ha
  obtain ⟨d, hd, hsupp, -⟩ := interfaceAtom_defect_to_source X haX e he
  refine ⟨w, ⟨d, hd, by rw [← hsupp]; exact hw⟩, hcomp, ?_⟩
  have hf : (fun k => e.configuration (w.1, w.2, k)) = fun k => X.interface (w.1, w.2, k) :=
    funext fun k => interfaceAtom_column_eq M X haX he hw k
  simp only [interfaceThirdPair, hf]

/-- Conversely, the canonical pair of a column of a vertical defect of an atom of the group, whose
anchor triangle lies in the planar component, is an entry of the set. -/
theorem interfaceThirdPair_mem_set
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    {g : InterfaceGroupOf M} (hg : g ∈ interfaceHistoryGroups enl X) {G : InterfaceAtomOf M}
    (hG : G ∈ g.biUnion id)
    {e : AxisTorusDefect n Θ₁ Θ₂ 2 G.history.lower.finalSurface}
    (he : e ∈ G.history.verticalDefects) {w : ℤ × ℤ} (hw : w ∈ axisSupportLift 2 e.support)
    (s : ℤ × ℤ)
    (hcomp : blackVertex (interfaceColumnAnchorSite
          (TiltedIsing.columnHeight (interfaceReferenceSurface M).1) w) ∈
        planarComponent (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl g)
          (blackVertex s)) :
    interfaceThirdPair M X s w ∈ interfaceGroupThirdStageSet enl g s := by
  have haX : G ∈ interfaceHistoryAtoms X := interfaceHistoryGroups_atoms_subset enl X g hg hG
  refine ⟨G, hG, e, he, w, hw, hcomp, ?_⟩
  have hf : (fun k => e.configuration (w.1, w.2, k)) = fun k => X.interface (w.1, w.2, k) :=
    funext fun k => interfaceAtom_column_eq M X haX he hw k
  simp only [interfaceThirdPair, hf]

/-- **At a site where a group is planar its set of third-stage columns is finite.** -/
theorem interfaceGroupThirdStageSet_finite
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    {g : InterfaceGroupOf M} (hg : g ∈ interfaceHistoryGroups enl X) (s : ℤ × ℤ)
    (hplan : PlanarAt (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl g) s) :
    (interfaceGroupThirdStageSet enl g s).Finite := by
  have hfin : ((fun w : ℤ × ℤ => blackVertex (interfaceColumnAnchorSite
      (TiltedIsing.columnHeight (interfaceReferenceSurface M).1) w)) ⁻¹'
      (planarComponent (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl g)
        (blackVertex s))).Finite := by
    refine Set.Finite.preimage ?_ hplan
    intro a _ b _ hab
    apply interfaceColumnAnchorSite_ref_injective M
    simpa [blackVertex] using hab
  refine (hfin.image (interfaceThirdPair M X s)).subset ?_
  intro p hp
  obtain ⟨w, -, hcomp, rfl⟩ := interfaceGroupThirdStageSet_subset M X enl hg s hp
  exact ⟨w, hcomp, rfl⟩

end Records

section Entry

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)

/-- The offset of a column in the canonical pair determines the column. -/
theorem interfaceThirdPair_fst_injective (s : ℤ × ℤ) :
    Function.Injective (fun w : ℤ × ℤ => (interfaceThirdPair M X s w).1) := by
  intro w w' h
  simpa [interfaceThirdPair] using h

/-- The offset from the reference cube over `s` in the decoder frame is the offset in the torus frame
of the shifted column. -/
theorem interfaceDec_offset_pair (v s : ℤ × ℤ) :
    v - ((interfaceDecRefCube (interfaceJointBaseField M) s).1,
        (interfaceDecRefCube (interfaceJointBaseField M) s).2.1) =
      (interfaceThirdPair M X s
        (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M)).1 := by
  unfold interfaceThirdPair
  rw [referenceCube_interfaceReferenceSurface M s]
  unfold interfaceAnchorShift
  ext <;> simp <;> ring

/-- **Every entry listed in a record at the anchor site is the canonical entry of the column**, and
the column is covered by a vertical defect. -/
theorem interfaceDecThirdListed (v : ℤ × ℤ)
    (ha : InterfaceDatumPlanar U β M X (interfaceDecAnchorSite (interfaceJointBaseField M) v))
    {g' : InterfaceJointLimitGroup}
    (hg' : g' ∈ interfaceDecGroups (interfaceJointEncode U β M X).1
      (interfaceDecAnchorSite (interfaceJointBaseField M) v))
    {D : InterfaceColumnTransitionData}
    (hD : (v - ((interfaceDecRefCube (interfaceJointBaseField M)
          (interfaceDecAnchorSite (interfaceJointBaseField M) v)).1,
        (interfaceDecRefCube (interfaceJointBaseField M)
          (interfaceDecAnchorSite (interfaceJointBaseField M) v)).2.1), D) ∈ g'.thirdStageColumns) :
    (∃ d ∈ X.verticalDefects,
        (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M) ∈ axisSupportLift 2 d.support) ∧
      D = (interfaceThirdPair M X (interfaceDecAnchorSite (interfaceJointBaseField M) v)
        (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M)).2 := by
  set s := interfaceDecAnchorSite (interfaceJointBaseField M) v with hs
  unfold interfaceDecGroups at hg'
  rw [interfaceDatum_eq_some U β M X s ha] at hg'
  simp only [Option.getD_some, Finset.mem_image, Finset.mem_filter] at hg'
  obtain ⟨G, ⟨hG, hmeet⟩, rfl⟩ := hg'
  unfold interfaceGroupDatum at hD
  simp only at hD
  split_ifs at hD with hfin
  · have hp := hfin.mem_toFinset.mp hD
    obtain ⟨w', hcov, -, hpw⟩ := interfaceGroupThirdStageSet_subset M X _ hG s hp
    have h1 := congrArg Prod.fst hpw
    rw [interfaceDec_offset_pair M X v s] at h1
    have hww := interfaceThirdPair_fst_injective M X s h1.symm
    subst hww
    exact ⟨hcov, congrArg Prod.snd hpw⟩
  · simp at hD

/-- **A column covered by a vertical defect is listed at its anchor site**: the decoded third-stage
entry is the canonical one. -/
theorem interfaceDecThirdEntry_of_covered (v : ℤ × ℤ)
    (ha : InterfaceDatumPlanar U β M X (interfaceDecAnchorSite (interfaceJointBaseField M) v))
    (hd : ∃ d ∈ X.verticalDefects,
      (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M) ∈ axisSupportLift 2 d.support) :
    interfaceDecThirdEntry (interfaceJointEncode U β M X) v =
      some (interfaceThirdPair M X (interfaceDecAnchorSite (interfaceJointBaseField M) v)
        (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M)).2 := by
  set s := interfaceDecAnchorSite (interfaceJointBaseField M) v with hs
  obtain ⟨d, hdX, hwd⟩ := hd
  obtain ⟨G, hG, e, he, hsupp, -⟩ := interfaceHistory_defect_to_atom X d hdX
  obtain ⟨g, hg, hGg⟩ := interfaceHistoryAtoms_mem_group (interfaceWitnessEnlargement U β M) X G hG
  have hwe : (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M) ∈
      axisSupportLift 2 e.support := by
    rw [hsupp]
    exact hwd
  have hfoot := interfaceGroup_anchor_footprint (interfaceWitnessEnlargement_cover' U β M) hGg
    (interfaceReferenceSurface_isGraph M) e he _ hwe
  rw [interfaceColumnAnchorSite_ref M v] at hfoot
  have hmeet : InterfaceGroupMeets (interfaceWitnessEnlargement U β M) g s :=
    Finset.mem_coe.mpr hfoot
  have hplan := ha g (Finset.mem_filter.mpr ⟨hg, hmeet⟩)
  have hfin := interfaceGroupThirdStageSet_finite M X _ hg s hplan
  have hcomp : blackVertex s ∈ planarComponent (diagonalLattice n Θ₁ Θ₂)
      (interfaceGroupTriangles (interfaceWitnessEnlargement U β M) g) (blackVertex s) :=
    ⟨hmeet, Relation.ReflTransGen.refl⟩
  have hmem := interfaceThirdPair_mem_set M X _ hg hGg he hwe s
    (by rw [interfaceColumnAnchorSite_ref M v]; exact hcomp)
  have hg0 : interfaceGroupDatum (interfaceWitnessEnlargement U β M) g s ∈
      interfaceDecGroups (interfaceJointEncode U β M X).1 s := by
    unfold interfaceDecGroups
    rw [interfaceDatum_eq_some U β M X s ha]
    simp only [Option.getD_some, Finset.mem_image, Finset.mem_filter]
    exact ⟨g, ⟨hg, hmeet⟩, rfl⟩
  have hlisting : (v - ((interfaceDecRefCube (interfaceJointBaseField M) s).1,
        (interfaceDecRefCube (interfaceJointBaseField M) s).2.1),
      (interfaceThirdPair M X s
        (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M)).2) ∈
      (interfaceGroupDatum (interfaceWitnessEnlargement U β M) g s).thirdStageColumns := by
    unfold interfaceGroupDatum
    simp only
    rw [dif_pos hfin, Set.Finite.mem_toFinset]
    have : (v - ((interfaceDecRefCube (interfaceJointBaseField M) s).1,
        (interfaceDecRefCube (interfaceJointBaseField M) s).2.1),
      (interfaceThirdPair M X s
        (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M)).2) =
        interfaceThirdPair M X s (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M) :=
      Prod.ext (interfaceDec_offset_pair M X v s) rfl
    rw [this]
    exact hmem
  have hlist : ∃ g' ∈ interfaceDecGroups (interfaceJointEncode U β M X).1
      (interfaceDecAnchorSite (interfaceJointEncode U β M X).2 v),
      ∃ D : InterfaceColumnTransitionData,
        (v - ((interfaceDecRefCube (interfaceJointEncode U β M X).2
          (interfaceDecAnchorSite (interfaceJointEncode U β M X).2 v)).1,
          (interfaceDecRefCube (interfaceJointEncode U β M X).2
            (interfaceDecAnchorSite (interfaceJointEncode U β M X).2 v)).2.1), D) ∈
          g'.thirdStageColumns :=
    ⟨_, hg0, _, hlisting⟩
  unfold interfaceDecThirdEntry
  rw [dif_pos hlist]
  congr 1
  have h1 := Classical.choose_spec hlist
  have h2 := Classical.choose_spec h1.2
  exact (interfaceDecThirdListed U β M X v ha h1.1 h2).2

/-- **A column covered by no vertical defect is listed in no record at its anchor site.** -/
theorem interfaceDecThirdEntry_of_uncovered (v : ℤ × ℤ)
    (ha : InterfaceDatumPlanar U β M X (interfaceDecAnchorSite (interfaceJointBaseField M) v))
    (hd : ∀ d ∈ X.verticalDefects,
      (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M) ∉ axisSupportLift 2 d.support) :
    interfaceDecThirdEntry (interfaceJointEncode U β M X) v = none := by
  unfold interfaceDecThirdEntry
  rw [dif_neg]
  rintro ⟨g', hg', D, hD⟩
  obtain ⟨⟨d, hdX, hw⟩, -⟩ := interfaceDecThirdListed U β M X v ha hg' hD
  exact hd d hdX hw

/-- The interface of the face-rooted history is the interface of the pair translated by the anchor. -/
theorem interfacePalmHistory_interface_eq
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex 0) = 2) (c : Cube) :
    (interfacePalmHistory ⟨M, X⟩).interface c =
      X.interface (c + (interfaceAnchorShift M, interfaceAnchorShift M, interfaceAnchorShift M)) := by
  rw [interfacePalmHistory_eq_of_root ⟨M, X⟩ hroot]
  have e : ∀ a : ℤ, c - (-a, -a, -a) = c + (a, a, a) := by
    intro a; ext <;> simp [Prod.sub_def, Prod.add_def]
  change X.interface (c - (-(diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1),
    -(diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1),
    -(diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1))) = _
  rw [e]
  rfl

/-- **The decoded interface `I` agrees with the face-rooted history of the pair** at every cube whose
diagonal site and whose column anchor site carry a non-exceptional datum (third-stage agreement,
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; Lemma 6.15 [`lem:physical-reconstruction`]). -/
theorem interfaceDecode_interface_agree
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex 0) = 2) (c : Cube)
    (hs : InterfaceDatumPlanar U β M X (diagProj c))
    (ha : InterfaceDatumPlanar U β M X
      (interfaceDecAnchorSite (interfaceJointBaseField M) (c.1, c.2.1))) :
    (interfaceDecode (interfaceJointEncode U β M X)).interface c =
      (interfacePalmHistory ⟨M, X⟩).interface c := by
  rw [interfacePalmHistory_interface_eq M X hroot c]
  set a := interfaceAnchorShift M with hadef
  have hct : c + (a, a, a) = (c.1 + a, c.2.1 + a, c.2.2 + a) := by
    ext <;> simp
  by_cases hcov : ∃ d ∈ X.verticalDefects,
      ((c.1, c.2.1).1 + a, (c.1, c.2.1).2 + a) ∈ axisSupportLift 2 d.support
  · have hentry := interfaceDecThirdEntry_of_covered U β M X (c.1, c.2.1) ha hcov
    show interfaceDecInterface (interfaceJointEncode U β M X) c = _
    unfold interfaceDecInterface
    rw [hentry]
    simp only
    set s := interfaceDecAnchorSite (interfaceJointBaseField M) (c.1, c.2.1) with hsdef
    unfold interfaceThirdPair
    have hfin := interface_column_finite_transitions X (c.1 + a, c.2.1 + a)
    have hz : c.2.2 + a - (referenceCube (interfaceReferenceSurface M).1 s).2.2 =
        c.2.2 - (interfaceDecRefCube (interfaceJointBaseField M) s).2.2 := by
      rw [referenceCube_interfaceReferenceSurface M s]
      simp only [Prod.snd_add, hadef, interfaceAnchorShift]
      ring
    have hv := interfaceColumnTransitionDataOf_value
      (fun k => X.interface ((c.1 + a, c.2.1 + a).1, (c.1 + a, c.2.1 + a).2, k))
      (referenceCube (interfaceReferenceSurface M).1 s).2.2 hfin (c.2.2 + a)
    rw [hz] at hv
    rw [hct]
    exact hv
  · push Not at hcov
    have hentry := interfaceDecThirdEntry_of_uncovered U β M X (c.1, c.2.1) ha hcov
    show interfaceDecInterface (interfaceJointEncode U β M X) c = _
    unfold interfaceDecInterface
    rw [hentry]
    simp only
    have h1 := interfaceDecode_sorting_agree U β M X hroot c hs
    have h2 := (interfacePalmHistory_field_eq ⟨M, X⟩ hroot c).2
    have h3 := interface_eq_final_of_no_support X (c + (a, a, a))
      (fun d hd => by simpa using hcov d hd)
    change interfaceDecSorting (interfaceJointEncode U β M X) c = _ at h1
    rw [h1, h2, h3]
    rfl

end Entry

/-! ## Statement

Source: the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; Lemma 6.15 [`lem:physical-reconstruction`].  Lean:
`interfaceDecode_interface_agree`.  Quantifiers: all of `U`, `beta`, `n Theta_1 Theta_2`, the physical
tiling `M`, the complete history `X` over its reference, the cube `c`.  Premises: orientation `2` of the
plane matching of `M` over the origin (the horizontal-face event `A_3(o)`); the encoded surface datum is
not the exceptional value at the diagonal site of `c` and at the decoder anchor site of the column of `c`
(`InterfaceDatumPlanar`, which holds outside the box event `InterfaceDecBad`).  Conclusion: the
decoded interface at `c` is the interface of the face-rooted history `interfacePalmHistory (M, X)` at `c`.
Constants: none; no `beta` threshold beyond the one making `interfaceJointEncode` meaningful (none: the
statement is deterministic). -/

end

end TiltedIsing.Impl.Transfer

end
