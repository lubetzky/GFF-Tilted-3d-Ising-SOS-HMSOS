-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryFootprints

/-! # Exhaustive finite propagation for planar states

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A finite transverse support and a retained
transverse order give a common physical window for all candidate states.
The window is chosen before the candidate, without an energy cutoff.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- A retained coordinate order compares any two positions on that line. -/
theorem planarHistory_antitone_line (σ : Cube → Bool) (j : Fin 3)
    (hσ : AntitoneIn j σ) (c : Cube) :
    Antitone (fun z => σ (setCubeCoord c j z)) := by
  apply antitone_int_of_succ_le
  intro z
  have hh := hσ (setCubeCoord c j z)
  fin_cases j <;> simpa [stepCube, setCubeCoord, cubeCoord] using hh

/-- Uniform finite propagation from a finite transverse cylinder. The
reference and cylinder determine the window, before all ordered states.
This is the finite-window form of the two sandwich arguments in the proof of Lemma 4.13 [`lem:sos-small-locality`]. -/
theorem planarHistory_cylinder_confinement (φ : Cube → Bool) (i j : Fin 3)
    (hij : i ≠ j) (hφ : HasFiberEnds i φ) (U : Set Square) (hU : U.Finite) :
    ∃ W : Finset Cube, ∀ σ : Cube → Bool, AntitoneIn j σ →
      (∀ c, axisPlanePoint i c ∉ U → σ c = φ c) →
      ∀ c, σ c ≠ φ c → c ∈ W := by
  let coord (v : Square) := cubeCoord (axisSortingFiberBase i v) j
  obtain ⟨a, ha⟩ := (hU.image coord).bddBelow
  obtain ⟨b, hb⟩ := (hU.image coord).bddAbove
  let boundary (z : ℤ) (v : Square) :=
    axisPlanePoint i (setCubeCoord (axisSortingFiberBase i v) j z)
  let V := U ∪ boundary (a - 1) '' U ∪ boundary (b + 1) '' U
  have hV : V.Finite := (hU.union (hU.image _)).union (hU.image _)
  obtain ⟨L, R, hends⟩ := sosSmallLocality_finiteWindow_ends i φ hφ V hV
  let W := (fun p : Square × ℤ => axisUnrotateCube i (p.1.1, p.1.2, p.2)) ''
    (U ×ˢ Set.Icc L R)
  have hW : W.Finite := (hU.prod (Set.finite_Icc _ _)).image _
  refine ⟨hW.toFinset, ?_⟩
  intro σ hσ heq c hc
  have hcU : axisPlanePoint i c ∈ U := by
    by_contra hn
    exact hc (heq c hn)
  have hcV : axisPlanePoint i c ∈ V := Or.inl (Or.inl hcU)
  have hcoord : coord (axisPlanePoint i c) = cubeCoord c j := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl
  have hac : a ≤ cubeCoord c j := by rw [← hcoord]; exact ha ⟨_, hcU, rfl⟩
  have hcb : cubeCoord c j ≤ b := by rw [← hcoord]; exact hb ⟨_, hcU, rfl⟩
  have hproj (z : ℤ) : axisPlanePoint i (setCubeCoord c j z) =
      boundary z (axisPlanePoint i c) := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl
  have hci (z : ℤ) : cubeCoord (setCubeCoord c j z) i = cubeCoord c i := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl
  have houtside (z : ℤ) (hz : z < a ∨ b < z) :
      axisPlanePoint i (setCubeCoord c j z) ∉ U := by
    intro hin
    have hlo := ha (Set.mem_image_of_mem coord hin)
    have hhi := hb (Set.mem_image_of_mem coord hin)
    have he : coord (axisPlanePoint i (setCubeCoord c j z)) = z := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl
    rw [he] at hlo hhi
    rcases hz with hz | hz <;> omega
  have hboundary (z : ℤ) (hz : z = a - 1 ∨ z = b + 1) :
      axisPlanePoint i (setCubeCoord c j z) ∈ V := by
    rw [hproj]
    rcases hz with rfl | rfl
    · exact Or.inl (Or.inr ⟨_, hcU, rfl⟩)
    · exact Or.inr ⟨_, hcU, rfl⟩
  have hself : setCubeCoord c j (cubeCoord c j) = c := by
    fin_cases j <;> rfl
  have hlo : L ≤ cubeCoord c i := by
    by_contra hn
    have hp := (hends c hcV).1 (by omega)
    have hq := (hends (setCubeCoord c j (b + 1))
      (hboundary _ (Or.inr rfl))).1 (by rw [hci]; omega)
    have hs := planarHistory_antitone_line σ j hσ c (show cubeCoord c j ≤ b + 1 by omega)
    dsimp only at hs
    rw [hself, heq _ (houtside _ (Or.inr (by omega))), hq] at hs
    have hv : σ c = true := Bool.le_iff_imp.mp hs rfl
    exact hc (hv.trans hp.symm)
  have hhi : cubeCoord c i ≤ R := by
    by_contra hn
    have hp := (hends c hcV).2 (by omega)
    have hq := (hends (setCubeCoord c j (a - 1))
      (hboundary _ (Or.inl rfl))).2 (by rw [hci]; omega)
    have hs := planarHistory_antitone_line σ j hσ c (show a - 1 ≤ cubeCoord c j by omega)
    dsimp only at hs
    rw [hself, heq _ (houtside _ (Or.inl (by omega))), hq] at hs
    have hv : σ c = false := Bool.eq_false_iff.mpr (fun ht => by
      rw [ht] at hs
      have hh : false = true := Bool.le_iff_imp.mp hs rfl
      cases hh)
    exact hc (hv.trans hp.symm)
  apply hW.mem_toFinset.mpr
  refine ⟨(axisPlanePoint i c, cubeCoord c i), ⟨hcU, hlo, hhi⟩, ?_⟩
  exact axisUnrotateCube_axisRotateCube i c

/-- Every support square has a normal dot in the full physical footprint.
Thus containment of footprints really constrains the whole support. -/
theorem planarHistory_support_subset_projection (i : Fin 3) (τ : Cube → Bool)
    (hends : HasFiberEnds i τ) (hmono : AntitoneIn i τ)
    (D : Set Square) (P : Set OrientedReferenceFace)
    (hP : axisReferenceFootprint i τ (nbhd2 D) ⊆ P) :
    D ⊆ (fun q : OrientedReferenceFace => axisPlanePoint i q.1.1) '' P := by
  intro v hv
  let base := axisSortingFiberBase i v
  let ω := fiber i τ base
  have hω : ω = sorted ω := sorted_unique ω (hends base) ω (hends base)
    (planarHistory_antitone_line τ i hmono base) rfl
  let c := setCubeCoord base i (charge ω - 1)
  have hc : τ c = true := by
    have he := congrFun hω (charge ω - 1)
    simpa [ω, fiber, c, sorted] using he
  have hc' : τ (c + TiltedIsing.unitVec i) = false := by
    have he := congrFun hω (charge ω)
    have hec : c + TiltedIsing.unitVec i = setCubeCoord base i (charge ω) := by
      fin_cases i <;> simp [c, setCubeCoord, TiltedIsing.unitVec] <;> ring
    rw [hec]
    simpa [ω, fiber, sorted] using he
  have hvn : v ∈ nbhd2 D := by
    change sInf ((fun y => (sqStarDist v y : WithTop ℕ)) '' D) ≤ 2
    exact (sInf_le (Set.mem_image_of_mem _ hv)).trans (by simp [sqStarDist_eq_supDist])
  have hp : axisPlanePoint i c = v := by
    fin_cases i <;> rfl
  have hp' : axisPlanePoint i (c + TiltedIsing.unitVec i) = v := by
    fin_cases i <;> simp [axisPlanePoint, TiltedIsing.unitVec, c, base,
      axisSortingFiberBase, setCubeCoord]
  refine ⟨((c, i), true), hP ?_, hp⟩
  exact ⟨⟨by change τ c ≠ τ (c + TiltedIsing.unitVec i); rw [hc, hc']; decide, hc⟩,
    hp ▸ hvn, hp' ▸ hvn⟩

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- The patch equation identifies every isolated outer change with a
change of the intermediate, on its actual sorting fiber. -/
theorem outer_change_intermediate (h : SosFinitePlanarHistory φ)
    (d : ↥h.outerDefects) (c : Cube) (hc : d.1.1.1 c ≠ φ.spin c) :
    h.intermediate.1 c ≠ φ.spin c := by
  have hs : axisPlanePoint 0 c ∈ axisDefectSupport 0 d.1.1.1 φ.spin := by
    rw [axisDefectSupport_eq_changedCube_image]
    exact ⟨c, hc, rfl⟩
  rwa [h.outerPatch.1 d.1 d.2 c hs]

/-- A changed intermediate fiber comes from an actual outer defect. -/
theorem intermediate_support_subset (h : SosFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace) (hP : ∀ a, h.outerFootprint a ⊆ P) :
    axisDefectSupport 0 h.intermediate.1 φ.spin ⊆
      (fun q : OrientedReferenceFace => axisPlanePoint 0 q.1.1) '' P := by
  have hm : AntitoneIn 0 φ.spin := by
    intro c
    apply planarHistory_antitone φ.spin φ.monotone
    simp [stepCube, setCubeCoord, cubeCoord, Prod.le_def]
  rw [axisDefectSupport_eq_changedCube_image]
  rintro v ⟨c, hc, rfl⟩
  have he : ∃ d ∈ h.outerDefects,
      axisPlanePoint 0 c ∈ axisDefectSupport 0 d.1.1 φ.spin := by
    by_contra hn
    push_neg at hn
    exact hc (h.outerPatch.2 c hn)
  obtain ⟨d, hd, hcd⟩ := he
  exact planarHistory_support_subset_projection 0 φ.spin (φ.ends 0) hm _ P
    (hP ⟨d, hd⟩) hcd

/-- Exhaustive outer confinement: a single pattern-dependent window works
for all intermediate states and all isolated outer states. No bound on
their individual changes or energies is assumed. -/
theorem outer_confinement (φ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace) (hP : P.Finite) :
    ∃ W : Finset Cube, ∀ h : SosFinitePlanarHistory φ,
      (∀ a, h.outerFootprint a ⊆ P) → ∀ c,
      (h.intermediate.1 c ≠ φ.spin c ∨
        ∃ d : ↥h.outerDefects, d.1.1.1 c ≠ φ.spin c) → c ∈ W := by
  let U := (fun q : OrientedReferenceFace => axisPlanePoint 0 q.1.1) '' P
  obtain ⟨W, hW⟩ := planarHistory_cylinder_confinement φ.spin 0 1 (by decide)
    (φ.ends 0) U (hP.image _)
  refine ⟨W, ?_⟩
  intro h hfoot c hc
  apply hW h.intermediate.1 h.spinConstraints.2.2.1
  · intro x hx
    by_contra hn
    apply hx
    exact h.intermediate_support_subset P hfoot
      (by rw [axisDefectSupport_eq_changedCube_image]; exact ⟨x, hn, rfl⟩)
  · rcases hc with hc | ⟨d, hc⟩
    · exact hc
    · exact h.outer_change_intermediate d c hc

/-- Exhaustive two-stage confinement from the actual carried-footprint
restriction. The window precedes *every* history, and includes isolated
states as well as both patched states (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
theorem confinement (φ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace) (hP : P.Finite) :
    ∃ W : Finset Cube, ∀ h : SosFinitePlanarHistory φ,
      (∀ d, h.assignedFootprint d ⊆ P) → h.modificationWindow ⊆ W := by
  obtain ⟨W₀, hW₀⟩ := outer_confinement φ P hP
  let T : Finset Cube := W₀ ∪ W₀.biUnion
    (fun c => Finset.univ.image (fun j : Fin 3 => c - TiltedIsing.unitVec j))
  let Q : Set OrientedReferenceFace := P ∪
    (((T : Set Cube) ×ˢ (Set.univ : Set (Fin 3))) ×ˢ (Set.univ : Set Bool))
  have hQ : Q.Finite := hP.union
    ((T.finite_toSet.prod (Set.finite_univ)).prod Set.finite_univ)
  let U : Set Square := (fun q : OrientedReferenceFace => axisPlanePoint 1 q.1.1) '' Q ∪
    axisPlanePoint 1 '' (W₀ : Set Cube)
  have hU : U.Finite := (hQ.image _).union (W₀.finite_toSet.image _)
  obtain ⟨W₁, hW₁⟩ := planarHistory_cylinder_confinement φ.spin 1 2 (by decide)
    (φ.ends 1) U hU
  refine ⟨W₀ ∪ W₁, ?_⟩
  intro h hfoot
  have houter : ∀ a, h.outerFootprint a ⊆ P := fun a => hfoot (.inl a)
  have hH : ∀ c, c ∉ W₀ → h.intermediate.1 c = φ.spin c := by
    intro c hc
    by_contra hn
    exact hc (hW₀ h houter c (Or.inl hn))
  have hinnerFaces : ∀ g, h.innerFootprint g ⊆ Q := by
    intro g q hq
    rcases sosSmallLocality_innerFace_common_or_new h.outerDefects φ.spin h.intermediate.1
      (fun d => d.1.1) (fun d => axisDefectSupport 0 d.1.1 φ.spin)
      (h.innerFootprint g) P (fun _ hq => hq.1) (hfoot (.inr g)) q hq with hp | hn
    · exact Or.inl hp
    · refine Or.inr ⟨⟨?_, Set.mem_univ _⟩, Set.mem_univ _⟩
      rcases sosSmallLocality_newFace_incident_change φ.spin h.intermediate.1
        (W₀ : Set Cube) hH q hn with hc | hc
      · exact Finset.mem_union_left _ hc
      · apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        refine ⟨q.1.1 + TiltedIsing.unitVec q.1.2, hc, ?_⟩
        apply Finset.mem_image.mpr
        exact ⟨q.1.2, Finset.mem_univ _, add_sub_cancel_right _ _⟩
  have hinnerSupport : ∀ g : ↥h.innerDefects,
      axisDefectSupport 1 g.1.1.1 h.intermediate.1 ⊆
        (fun q : OrientedReferenceFace => axisPlanePoint 1 q.1.1) '' Q := by
    intro g
    exact planarHistory_support_subset_projection 1 h.intermediate.1
      (planarHistory_state_ends h.intermediate 1 (φ.ends 1))
      h.spinConstraints.2.2.1 _ Q (hinnerFaces g)
  have hFoff : ∀ c, axisPlanePoint 1 c ∉ U → h.finalState.1 c = φ.spin c := by
    intro c hc
    have hcW : c ∉ W₀ := fun hm => hc (Or.inr ⟨c, hm, rfl⟩)
    refine (h.innerPatch.2 c ?_).trans (hH c hcW)
    intro d hd hcd
    exact hc (Or.inl (hinnerSupport ⟨d, hd⟩ hcd))
  have hF : ∀ c, h.finalState.1 c ≠ φ.spin c → c ∈ W₁ :=
    hW₁ h.finalState.1 h.spinConstraints.2.2.2.2 hFoff
  intro c hc
  simp only [modificationWindow, Finset.mem_union, Finset.mem_biUnion] at hc
  rcases hc with ((hc | hc) | ⟨d, hd, hc⟩) | ⟨d, hd, hc⟩
  · apply Finset.mem_union_left
    apply hW₀ h houter c
    exact Or.inl (by simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hc)
  · apply Finset.mem_union_right
    apply hF c
    simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hc
  · apply Finset.mem_union_left
    apply hW₀ h houter c
    exact Or.inr ⟨⟨d, hd⟩,
      by simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hc⟩
  · have hdc : d.1.1 c ≠ h.intermediate.1 c := by
      simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hc
    have hs : axisPlanePoint 1 c ∈ axisDefectSupport 1 d.1.1 h.intermediate.1 := by
      rw [axisDefectSupport_eq_changedCube_image]
      exact ⟨c, hdc, rfl⟩
    by_cases hcW : c ∈ W₀
    · exact Finset.mem_union_left _ hcW
    · apply Finset.mem_union_right
      apply hF c
      rwa [h.innerPatch.1 d hd c hs, ← hH c hcW]

end SosFinitePlanarHistory

end
end TiltedIsing.Impl.Sos
end

/-!
## Exhaustive confinement helpers

```lean
theorem planarHistory_cylinder_confinement (φ : Cube → Bool) (i j: Fin 3)
 (hij: i ≠ j) (hφ : HasFiberEnds i φ) (U: Set Square) (hU: U.Finite):
 ∃ W: Finset Cube, ∀ σ : Cube → Bool, AntitoneIn j σ →
 (∀ c, axisPlanePoint i c ∉ U → σ c = φ c) →
 ∀ c, σ c ≠ φ c → c ∈ W
```

```lean
theorem planarHistory_support_subset_projection (i: Fin 3) (τ : Cube → Bool)
 (hends: HasFiberEnds i τ) (hmono: AntitoneIn i τ)
 (D: Set Square) (P: Set OrientedReferenceFace)
 (hP: axisReferenceFootprint i τ (nbhd2 D) ⊆ P):
 D ⊆ (fun q: OrientedReferenceFace => axisPlanePoint i q.1.1) '' P
```

```lean
theorem outer_confinement (φ : PlanarFootprintReference)
 (P: Set OrientedReferenceFace) (hP: P.Finite):
 ∃ W: Finset Cube, ∀ h: SosFinitePlanarHistory φ,
 (∀ a, h.outerFootprint a ⊆ P) → ∀ c,
 (h.intermediate.1 c ≠ φ.spin c ∨
 ∃ d: ↥h.outerDefects, d.1.1.1 c ≠ φ.spin c) → c ∈ W
```

```lean
theorem confinement (φ : PlanarFootprintReference)
 (P: Set OrientedReferenceFace) (hP: P.Finite):
 ∃ W: Finset Cube, ∀ h: SosFinitePlanarHistory φ,
 (∀ d, h.assignedFootprint d ⊆ P) → h.modificationWindow ⊆ W
```

* Source outer restriction (Lemma 4.13 [`lem:sos-small-locality`]): `outerFootprint a ⊆ P` in
 `outer_confinement`; `intermediate_support_subset` derives the corresponding
 transverse cylinder from the full physical footprint, using its normal dots.
* Actual two-stage restriction (the proof of Lemma 4.13 [`lem:sos-small-locality`]): `assignedFootprint d ⊆ P`
 in `confinement` includes every carried inner footprint, with all owners.
* Finiteness: `P.Finite`; no bound on candidate energy, displacement or
 number of defects is assumed.
* Quantifier order: `∃ W, ∀ h`; the window precedes *all* histories with
 the prescribed footprint restriction, for both stages simultaneously.
* Conclusion: `modificationWindow ⊆ W` includes intermediate and final
 changes relative to the original reference, all isolated outer changes,
 and all isolated inner changes relative to the actual intermediate.
* The generic cylinder lemma uses reference fiber ends and a retained
 transverse order, then bounds all candidates by unchanged boundary fibers.
* These are construction helpers. They do not assert the coordinate-box
 diameter estimate, the uniform compact-slope threshold, or periodic
 coefficient agreement. The reference-dependent finite window here
 must not be substituted for those stronger geometric assertions.
-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `planarHistory_antitone_line`

```lean
theorem planarHistory_antitone_line (σ : Cube → Bool) (j : Fin 3)
    (hσ : AntitoneIn j σ) (c : Cube) :
    Antitone (fun z => σ (setCubeCoord c j z))
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `outer_change_intermediate`

```lean
theorem outer_change_intermediate (h : SosFinitePlanarHistory φ)
    (d : ↥h.outerDefects) (c : Cube) (hc : d.1.1.1 c ≠ φ.spin c) :
    h.intermediate.1 c ≠ φ.spin c
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `intermediate_support_subset`

```lean
theorem intermediate_support_subset (h : SosFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace) (hP : ∀ a, h.outerFootprint a ⊆ P) :
    axisDefectSupport 0 h.intermediate.1 φ.spin ⊆
      (fun q : OrientedReferenceFace => axisPlanePoint 0 q.1.1) '' P
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
