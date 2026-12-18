-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedFiberSwitching
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedFiberLaw

/-! # Copy-tagged components of marked periodic defects

Vertices retain both the sample label and the complete marked defect.  In particular, one mark
appearing in both independent samples gives two vertices.  Edges are determined only by support
incompatibility, independently of the sample labels (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A sample occurrence of a complete marked defect. -/
abbrev HmsosMarkedCopyVertex {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :=
  Fin 2 × HmsosPeriodicMarkedDefect φ

/-- Two distinct copy-tagged vertices are adjacent exactly when their marked supports are
incompatible.  The copy coordinates do not occur in the edge condition. -/
def hmsosMarkedCopyOverlapGraph {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    SimpleGraph (HmsosMarkedCopyVertex φ) where
  Adj v w := v ≠ w ∧
    ¬ hmsosPeriodicMarkedDefectsCompatible (φ := φ) v.2 w.2
  symm := ⟨by
    intro v w h
    refine ⟨h.1.symm, ?_⟩
    intro hcompat
    exact h.2 ((hmsosPeriodicMarkedDefectCarrier φ).compatible_symm hcompat)⟩
  loopless := ⟨by intro v h; exact h.1 rfl⟩

/-- A marked defect is incompatible with itself because its support is nonempty and every
support site is adjacent to itself in the overlap relation. -/
theorem hmsosPeriodicMarkedDefect_not_compatible_self {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (d : HmsosPeriodicMarkedDefect φ) :
    ¬ hmsosPeriodicMarkedDefectsCompatible d d := by
  intro hcompatible
  obtain ⟨v, hv⟩ := d.supportConnected.1
  exact hcompatible v hv v hv (Or.inl rfl)

/-- The two occurrences of one mark in the two independent samples are distinct adjacent
vertices of the tagged overlap graph. -/
theorem hmsosMarkedCopy_sameMark_adjacent {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (d : HmsosPeriodicMarkedDefect φ) :
    (hmsosMarkedCopyOverlapGraph φ).Adj (0, d) (1, d) := by
  refine ⟨?_, hmsosPeriodicMarkedDefect_not_compatible_self φ d⟩
  intro h
  have htag := congrArg Prod.fst h
  norm_num at htag

/-- The graph on the present marked copy occurrences. -/
def hmsosMarkedCopyPresentGraph {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (present : Finset (HmsosMarkedCopyVertex φ)) :
    SimpleGraph (HmsosMarkedCopyVertex φ) where
  Adj v w := v ≠ w ∧ v ∈ present ∧ w ∈ present ∧
    ¬ hmsosPeriodicMarkedDefectsCompatible (φ := φ) v.2 w.2
  symm := ⟨by
    intro v w h
    refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_⟩
    intro hcompat
    exact h.2.2.2 ((hmsosPeriodicMarkedDefectCarrier φ).compatible_symm hcompat)⟩
  loopless := ⟨by
    intro v h
    exact h.1 rfl⟩

/-- The union component of the occupied marked overlap graph containing `root`. -/
noncomputable def hmsosMarkedCopyComponent {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (present : Finset (HmsosMarkedCopyVertex φ))
    (root : {v : HmsosMarkedCopyVertex φ // v ∈ present}) :
    Finset (HmsosMarkedCopyVertex φ) := by
  classical
  exact (present.attach.filter fun v =>
    (hmsosMarkedCopyPresentGraph φ present).Reachable root.1 v.1).image Subtype.val

/-- The root occurrence belongs to its marked union component. -/
theorem hmsosMarkedCopyComponent_root_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (present : Finset (HmsosMarkedCopyVertex φ))
    (root : {v : HmsosMarkedCopyVertex φ // v ∈ present}) :
    root.1 ∈ hmsosMarkedCopyComponent φ present root := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨root, Finset.mem_filter.mpr ⟨Finset.mem_attach present root, ?_⟩, rfl⟩
  exact SimpleGraph.Reachable.refl _

/-- Every occurrence in a marked union component is reachable from its root in the present
copy-tagged overlap graph. -/
theorem hmsosMarkedCopyComponent_reachable {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (present : Finset (HmsosMarkedCopyVertex φ))
    (root : {v : HmsosMarkedCopyVertex φ // v ∈ present})
    {v : HmsosMarkedCopyVertex φ}
    (hv : v ∈ hmsosMarkedCopyComponent φ present root) :
    (hmsosMarkedCopyPresentGraph φ present).Reachable root.1 v := by
  classical
  obtain ⟨w, hw, hval⟩ := Finset.mem_image.mp hv
  have hpath := (Finset.mem_filter.mp hw).2
  simpa [hval] using hpath

/-- Every vertex in a selected component is one of the present occurrences. -/
theorem hmsosMarkedCopyComponent_subset {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (present : Finset (HmsosMarkedCopyVertex φ))
    (root : {v : HmsosMarkedCopyVertex φ // v ∈ present}) :
    hmsosMarkedCopyComponent φ present root ⊆ present := by
  classical
  intro v hv
  obtain ⟨w, hw, hval⟩ := Finset.mem_image.mp hv
  have : w.1 = v := hval
  subst v
  exact w.2

/-- Copy-tag the two finite marked families without identifying a defect that occurs in both
samples. -/
noncomputable def hmsosMarkedCopyPresent {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ)) :
    Finset (HmsosMarkedCopyVertex φ) := by
  classical
  exact (F.image fun d => ((0 : Fin 2), d)) ∪
    (G.image fun d => ((1 : Fin 2), d))

/-- The copy-tagged carrier retains one vertex for each occurrence in the first and second
families, even when their marks are equal. -/
theorem hmsosMarkedCopyPresent_sameMark_bothCopies {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    {F G : Finset (HmsosPeriodicMarkedDefect φ)}
    {d : HmsosPeriodicMarkedDefect φ} (hF : d ∈ F) (hG : d ∈ G) :
    (0, d) ∈ hmsosMarkedCopyPresent F G ∧
      (1, d) ∈ hmsosMarkedCopyPresent F G ∧ (0, d) ≠ (1, d) := by
  constructor
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨d, hF, rfl⟩))
  constructor
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨d, hG, rfl⟩))
  · intro h
    have htag := congrArg Prod.fst h
    norm_num at htag

/-- The selected vertices are exactly the union components of the present graph that meet a
prescribed set of marked defect types. -/
def hmsosMarkedCopySelectedByTypes {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : Set (HmsosPeriodicMarkedDefect φ))
    (present : Finset (HmsosMarkedCopyVertex φ)) :
    Finset (HmsosMarkedCopyVertex φ) := by
  classical
  exact present.filter fun v =>
    ∃ u, u ∈ present ∧
      u.2 ∈ A ∧
      (hmsosMarkedCopyPresentGraph φ present).Reachable u v

/-- The source window's selected marked components. -/
def hmsosMarkedCopySelected {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (present : Finset (HmsosMarkedCopyVertex φ)) :
    Finset (HmsosMarkedCopyVertex φ) :=
  hmsosMarkedCopySelectedByTypes φ (hmsosPeriodicMarkedDefectWindowTypes φ A) present

/-- Membership in the selected set means that the vertex lies in a union component meeting the
window-observable marked types. -/
theorem hmsosMarkedCopySelected_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (present : Finset (HmsosMarkedCopyVertex φ))
    (v : HmsosMarkedCopyVertex φ) :
    v ∈ hmsosMarkedCopySelected φ A present ↔
      v ∈ present ∧ ∃ u,
        u ∈ present ∧
        hmsosPeriodicMarkedDefectTouchesWindow φ A u.2 ∧
        (hmsosMarkedCopyPresentGraph φ present).Reachable u v := by
  classical
  simp [hmsosMarkedCopySelected, hmsosMarkedCopySelectedByTypes,
    hmsosPeriodicMarkedDefectWindowTypes, hmsosPeriodicMarkedDefectTouchesWindow]

/-- A component in the marked copy-tagged graph projects to a component in the ordinary marked
polymer union graph. Adjacent copies of the same mark project to equality; all other edges project
to an incompatibility edge. -/
private theorem hmsosMarkedCopyReachable_to_gas {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    {u v : HmsosMarkedCopyVertex φ}
    (hu : u ∈ hmsosMarkedCopyPresent F G)
    (hv : v ∈ hmsosMarkedCopyPresent F G)
    (hpath : (hmsosMarkedCopyPresentGraph φ (hmsosMarkedCopyPresent F G)).Reachable u v) :
    (gasUnionGraph (G := hmsosPeriodicMarkedDefectCarrier φ) (F ∪ G)).Reachable
      u.2 v.2 := by
  classical
  let H := hmsosMarkedCopyPresentGraph φ (hmsosMarkedCopyPresent F G)
  let J := gasUnionGraph (G := hmsosPeriodicMarkedDefectCarrier φ) (F ∪ G)
  have htype (w : HmsosMarkedCopyVertex φ)
      (hw : w ∈ hmsosMarkedCopyPresent F G) : w.2 ∈ F ∪ G := by
    unfold hmsosMarkedCopyPresent at hw
    simp only [Finset.mem_union, Finset.mem_image] at hw
    rcases hw with ⟨d, hd, heq⟩ | ⟨d, hd, heq⟩
    · have : w.1 = 0 := (congrArg Prod.fst heq).symm
      have : w.2 = d := (congrArg Prod.snd heq).symm
      subst d
      exact Finset.mem_union_left _ hd
    · have : w.1 = 1 := (congrArg Prod.fst heq).symm
      have : w.2 = d := (congrArg Prod.snd heq).symm
      subst d
      exact Finset.mem_union_right _ hd
  have hrel : Relation.ReflTransGen
      (fun a b : HmsosPeriodicMarkedDefect φ => a = b ∨ J.Adj a b) u.2 v.2 := by
    rw [H.reachable_iff_reflTransGen] at hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hprev hstep ih =>
      have hstep' : a.2 = b.2 ∨ J.Adj a.2 b.2 := by
        change a ≠ b ∧ a ∈ hmsosMarkedCopyPresent F G ∧
          b ∈ hmsosMarkedCopyPresent F G ∧
          ¬ hmsosPeriodicMarkedDefectsCompatible (φ := φ) a.2 b.2 at hstep
        by_cases heq : a.2 = b.2
        · exact Or.inl heq
        · right
          refine ⟨heq, htype a hstep.2.1, htype b hstep.2.2.1, hstep.2.2.2⟩
      exact Relation.ReflTransGen.tail (ih hstep.2.1) hstep'
  have convert {a b : HmsosPeriodicMarkedDefect φ}
      (hab : Relation.ReflTransGen
        (fun x y : HmsosPeriodicMarkedDefect φ => x = y ∨ J.Adj x y) a b) :
      J.Reachable a b := by
    induction hab with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail a b hprev hstep ih =>
      rcases hstep with heq | hadj
      · subst b
        exact ih
      · exact ih.trans hadj.reachable
  exact convert hrel

/-- Conversely, every ordinary marked-polymer component in the union of the two samples lifts
to the copy-tagged overlap graph. The copy tag is selected from an occurrence of each present
mark, and the support incompatibility edges are unchanged. -/
private theorem hmsosMarkedCopyTag_mem {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    (x : HmsosPeriodicMarkedDefect φ) (hx : x ∈ F ∪ G) :
    ((if x ∈ F then (0 : Fin 2) else 1), x) ∈ hmsosMarkedCopyPresent F G := by
  classical
  by_cases hF : x ∈ F
  · simp [hF, hmsosMarkedCopyPresent]
  · have hG : x ∈ G := by
      rcases Finset.mem_union.mp hx with h | h
      · exact False.elim (hF h)
      · exact h
    simp [hF, hG, hmsosMarkedCopyPresent]

private theorem hmsosMarkedCopyGasReachable_to_tagged {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    {d e : HmsosPeriodicMarkedDefect φ}
    (hpath : (gasUnionGraph (G := hmsosPeriodicMarkedDefectCarrier φ) (F ∪ G)).Reachable d e) :
    (hmsosMarkedCopyPresentGraph φ (hmsosMarkedCopyPresent F G)).Reachable
      ((if d ∈ F then (0 : Fin 2) else 1), d)
      ((if e ∈ F then (0 : Fin 2) else 1), e) := by
  classical
  let tag : HmsosPeriodicMarkedDefect φ → Fin 2 := fun x => if x ∈ F then 0 else 1
  have tag_mem (x : HmsosPeriodicMarkedDefect φ) (hx : x ∈ F ∪ G) :
      (tag x, x) ∈ hmsosMarkedCopyPresent F G := by
    simpa [tag] using hmsosMarkedCopyTag_mem F G x hx
  let J := gasUnionGraph (G := hmsosPeriodicMarkedDefectCarrier φ) (F ∪ G)
  let H := hmsosMarkedCopyPresentGraph φ (hmsosMarkedCopyPresent F G)
  let f : HmsosPeriodicMarkedDefect φ → HmsosMarkedCopyVertex φ := fun x => (tag x, x)
  let fHom : J →g H := {
    toFun := f
    map_rel' := by
      intro x y hxy
      change x ≠ y ∧ x ∈ F ∪ G ∧ y ∈ F ∪ G ∧
        ¬ hmsosPeriodicMarkedDefectsCompatible (φ := φ) x y at hxy
      change f x ≠ f y ∧ f x ∈ hmsosMarkedCopyPresent F G ∧
        f y ∈ hmsosMarkedCopyPresent F G ∧
        ¬ hmsosPeriodicMarkedDefectsCompatible (φ := φ) (f x).2 (f y).2
      refine ⟨?_, tag_mem x hxy.2.1, tag_mem y hxy.2.2.1, hxy.2.2.2⟩
      intro h
      exact hxy.1 (congrArg Prod.snd h)
  }
  have hmapped : H.Reachable (f d) (f e) := hpath.map fHom
  simpa [f, tag] using hmapped

/-- Either endpoint of an ordinary union-graph component belongs to the present union whenever
the other endpoint does. -/
private theorem hmsosMarkedGasReachable_endpoint_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    {d e : HmsosPeriodicMarkedDefect φ}
    (hd : d ∈ F ∪ G)
    (hpath : (gasUnionGraph (G := hmsosPeriodicMarkedDefectCarrier φ) (F ∪ G)).Reachable d e) :
    e ∈ F ∪ G := by
  rcases hpath with ⟨w⟩
  induction w with
  | nil => exact hd
  | cons hadj _ ih => exact ih hadj.2.2.1

/-- The marked copy component selection agrees exactly with the carrier-independent switching
selection. Consequently the generic switch exchanges the two sample labels on whole components
meeting the window types. -/
theorem hmsosMarkedCopySelected_iff_gasSwitchSelection
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    (A : Set (HmsosPeriodicMarkedDefect φ))
    {v : HmsosMarkedCopyVertex φ}
    (hv : v ∈ hmsosMarkedCopyPresent F G) :
    v ∈ hmsosMarkedCopySelectedByTypes φ A (hmsosMarkedCopyPresent F G) ↔
      v.2 ∈ gasSwitchSelection
        (G := hmsosPeriodicMarkedDefectCarrier φ) (F ∪ G) A := by
  classical
  let P := hmsosMarkedCopyPresent F G
  let H := hmsosMarkedCopyPresentGraph φ P
  let J := gasUnionGraph (G := hmsosPeriodicMarkedDefectCarrier φ) (F ∪ G)
  constructor
  · intro hsel
    rcases (Finset.mem_filter.mp hsel).2 with ⟨u, hu, huA, huv⟩
    have huType : u.2 ∈ F ∪ G := by
      rcases u with ⟨i, d⟩
      fin_cases i
      · have hd : d ∈ F := by simpa [P, hmsosMarkedCopyPresent] using hu
        exact Finset.mem_union_left _ hd
      · have hd : d ∈ G := by simpa [P, hmsosMarkedCopyPresent] using hu
        exact Finset.mem_union_right _ hd
    have hvType : v.2 ∈ F ∪ G := by
      rcases v with ⟨i, d⟩
      fin_cases i
      · have hd : d ∈ F := by simpa [P, hmsosMarkedCopyPresent] using hv
        exact Finset.mem_union_left _ hd
      · have hd : d ∈ G := by simpa [P, hmsosMarkedCopyPresent] using hv
        exact Finset.mem_union_right _ hd
    have hreach := hmsosMarkedCopyReachable_to_gas φ F G hu hv huv
    exact Finset.mem_filter.mpr ⟨hvType, u.2, huA, hreach⟩
  · intro hvsel
    have hdU : v.2 ∈ F ∪ G := (Finset.mem_filter.mp hvsel).1
    rcases (Finset.mem_filter.mp hvsel).2 with ⟨e, heA, hreach⟩
    have heU := hmsosMarkedGasReachable_endpoint_mem φ F G hdU hreach.symm
    let root : HmsosMarkedCopyVertex φ :=
      ((if e ∈ F then (0 : Fin 2) else 1), e)
    let target : HmsosMarkedCopyVertex φ :=
      ((if v.2 ∈ F then (0 : Fin 2) else 1), v.2)
    have hrootP : root ∈ P := by
      simpa [root, P] using hmsosMarkedCopyTag_mem F G e heU
    have htargetP : target ∈ P := by
      simpa [target, P] using hmsosMarkedCopyTag_mem F G v.2 hdU
    have hrootReach : H.Reachable root target := by
      simpa [root, target] using hmsosMarkedCopyGasReachable_to_tagged φ F G hreach
    have hcopyReach : H.Reachable target v := by
      by_cases htag : target.1 = v.1
      · have htargetEq : target = v := by
          apply Prod.ext
          · exact htag
          · rfl
        rw [htargetEq]
      · have hnot : ¬ hmsosPeriodicMarkedDefectsCompatible v.2 v.2 :=
          hmsosPeriodicMarkedDefect_not_compatible_self φ v.2
        have hadj : H.Adj target v := by
          refine ⟨?_, htargetP, hv, hnot⟩
          intro heq
          exact htag (congrArg Prod.fst heq)
        exact hadj.reachable
    have hreachFinal : H.Reachable root v := by
      exact hrootReach.trans hcopyReach
    exact Finset.mem_filter.mpr ⟨hv, root, hrootP, heA, hreachFinal⟩

/-- The explicit copy-tagged union-component event is exactly the exceptional join event used by
the carrier-independent switching estimate. -/
theorem hmsosMarkedCopyExceptional_iff_gasSwitchExceptional
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M)
    (A : Set (HmsosPeriodicMarkedDefect φ)) :
    (∃ v ∈ hmsosMarkedCopyPresent p.1.val.val p.2.val.val,
      v ∈ hmsosMarkedCopySelectedByTypes φ A
        (hmsosMarkedCopyPresent p.1.val.val p.2.val.val) ∧ v.2 ∉ L ∩ M) ↔
      gasSwitchExceptional (G := hmsosPeriodicMarkedDefectCarrier φ) A p := by
  classical
  let F := p.1.val.val
  let G := p.2.val.val
  let U := F ∪ G
  let P := hmsosMarkedCopyPresent F G
  let H := hmsosMarkedCopyPresentGraph φ P
  let J := gasUnionGraph (G := hmsosPeriodicMarkedDefectCarrier φ) U
  constructor
  · rintro ⟨v, hv, hsel, hforbid⟩
    have hvU : v.2 ∈ U := by
      rcases v with ⟨i, d⟩
      fin_cases i
      · have hd : d ∈ F := by
          simpa [P, hmsosMarkedCopyPresent] using hv
        exact Finset.mem_union_left _ hd
      · have hd : d ∈ G := by
          simpa [P, hmsosMarkedCopyPresent] using hv
        exact Finset.mem_union_right _ hd
    rcases (Finset.mem_filter.mp hsel).2 with ⟨u, hu, huA, huv⟩
    have hreach := hmsosMarkedCopyReachable_to_gas φ F G hu hv huv
    have hvsel : v.2 ∈ gasSwitchSelection
        (G := hmsosPeriodicMarkedDefectCarrier φ) U A := by
      exact Finset.mem_filter.mpr ⟨hvU, u.2, huA, hreach⟩
    change ¬ (gasSwitchSelection
      (G := hmsosPeriodicMarkedDefectCarrier φ) U A : Set _) ⊆ L ∩ M
    intro hsub
    exact hforbid (hsub hvsel)
  · intro hbad
    change ¬ (gasSwitchSelection
      (G := hmsosPeriodicMarkedDefectCarrier φ) U A : Set _) ⊆ L ∩ M at hbad
    have hexists : ∃ d, d ∈ gasSwitchSelection
        (G := hmsosPeriodicMarkedDefectCarrier φ) U A ∧ d ∉ L ∩ M := by
      by_contra hn
      apply hbad
      intro d hd
      by_contra hnot
      exact hn ⟨d, hd, hnot⟩
    rcases hexists with ⟨d, hdsel, hforbid⟩
    have hdU : d ∈ U := (Finset.mem_filter.mp hdsel).1
    rcases (Finset.mem_filter.mp hdsel).2 with ⟨e, heA, hreach⟩
    have heU : e ∈ U := by
      rcases hreach with ⟨w⟩
      induction w with
      | nil => simpa using hdU
      | cons hadj _ => exact hadj.2.1
    have htagReach := hmsosMarkedCopyGasReachable_to_tagged φ F G hreach
    let v : HmsosMarkedCopyVertex φ :=
      ((if d ∈ F then (0 : Fin 2) else 1), d)
    let u : HmsosMarkedCopyVertex φ :=
      ((if e ∈ F then (0 : Fin 2) else 1), e)
    have hvP : v ∈ P := by
      simpa [v, P] using hmsosMarkedCopyTag_mem F G d hdU
    have huP : u ∈ P := by
      simpa [u, P] using hmsosMarkedCopyTag_mem F G e heU
    have huA : u.2 ∈ A := heA
    have htagReach' : H.Reachable u v := by
      simpa [u, v, hmsosMarkedCopyGasReachable_to_tagged] using htagReach
    have hvSel : v ∈ hmsosMarkedCopySelectedByTypes φ A P := by
      exact Finset.mem_filter.mpr ⟨hvP, u, huP, huA, htagReach'⟩
    exact ⟨v, hvP, hvSel, hforbid⟩

/-- Probability of an exceptional union component in the explicit copy-tagged graph.  The
tagged formulation keeps both occurrences when one full marked defect is present in each
sample (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
def hmsosMarkedCopyExceptionalMass {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (z : HmsosPeriodicMarkedDefect φ → NNReal)
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ) z L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ) z M)
    (A : Set (HmsosPeriodicMarkedDefect φ)) : ℝ :=
  ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
    if ∃ v ∈ hmsosMarkedCopyPresent p.1.val.val p.2.val.val,
      v ∈ hmsosMarkedCopySelectedByTypes φ A
        (hmsosMarkedCopyPresent p.1.val.val p.2.val.val) ∧ v.2 ∉ L ∩ M
    then pairProbability π ρ p else 0

/-- The probability of the explicit copy-tagged component event is exactly the join mass in the
carrier-independent `prop:pi_decay` switching theorem. -/
theorem hmsosMarkedCopyExceptionalMass_eq_joinMass {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    {z : HmsosPeriodicMarkedDefect φ → NNReal}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ) z L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ) z M)
    (A : Set (HmsosPeriodicMarkedDefect φ)) :
    hmsosMarkedCopyExceptionalMass φ z π ρ A =
      hmsosAllowedFamilyJoinMass π ρ A := by
  classical
  unfold hmsosMarkedCopyExceptionalMass hmsosAllowedFamilyJoinMass
  apply tsum_congr
  intro p
  by_cases h : gasSwitchExceptional (G := hmsosPeriodicMarkedDefectCarrier φ) A p
  · have he := (hmsosMarkedCopyExceptional_iff_gasSwitchExceptional φ p A).mpr h
    rw [if_pos he, if_pos h]
  · have he : ¬ ∃ v ∈ hmsosMarkedCopyPresent p.1.val.val p.2.val.val,
        v ∈ hmsosMarkedCopySelectedByTypes φ A
          (hmsosMarkedCopyPresent p.1.val.val p.2.val.val) ∧ v.2 ∉ L ∩ M := by
      intro he
      exact h ((hmsosMarkedCopyExceptional_iff_gasSwitchExceptional φ p A).mp he)
    rw [if_neg he, if_neg h]

/-- After exact complete/truncated polymer factorization, the local kernel-law total variation
is bounded by the probability of an exceptional component of the copy-tagged marked overlap
graph. -/
theorem hmsosPeriodicMarkedFiberTV_le_markedCopyExceptionalMass_of_summable
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    hmsosAllowedFamilyTV
      (hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ)
      (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r ⟨β, le_rfl, hβ⟩)
      (hmsosPeriodicMarkedDefectView φ A) ≤
    hmsosMarkedCopyExceptionalMass φ
      (hmsosPeriodicMarkedDefectActivityNNReal φ β)
      (π := hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ)
      (ρ := hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r ⟨β, le_rfl, hβ⟩)
      (hmsosPeriodicMarkedDefectWindowTypes φ A) := by
  have htv := hmsosPeriodicMarkedFiberTV_le_joinMass_of_summable β φ o r hβ A
  have hmass := hmsosMarkedCopyExceptionalMass_eq_joinMass φ
    (hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ)
    (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r ⟨β, le_rfl, hβ⟩)
    (hmsosPeriodicMarkedDefectWindowTypes φ A)
  exact htv.trans_eq hmass.symm

end
end TiltedIsing.Impl.Hmsos

end
