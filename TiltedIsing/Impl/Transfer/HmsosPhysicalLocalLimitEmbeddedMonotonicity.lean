-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitFiniteVolumeSpin
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointStatement
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPatchAnchoring

/-! # Retained monotonicity of complete embedded marks

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Injectivity of the canonical quotient on the
support's two-neighbourhood prevents a boundary edge from meeting a
second lift of the same quotient component. Thus deleting all other
components preserves the two physical monotonicities.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section
noncomputable local instance embeddedSitesDecidableEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _

/-- The complete planar sorting lift of a periodic reference. -/
def hmsosPeriodicPlanarReference {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) : PlanarFootprintReference where
  spin := ψ.sortSpin
  monotone := ψ.sortSpin_monotone
  ends := by
    intro i c
    fin_cases i
    · exact ψ.ends 1 (footprintSortCube c)
    · exact ψ.ends 2 (footprintSortCube c)
    · exact ψ.ends 0 (footprintSortCube c)

private theorem component_mem (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q))
    (a : (QuotientSupportGraphOn Q U).ConnectedComponent) (x : TransverseQuotientSites Q) :
    x ∈ quotientSupportComponentFinset Q U a ↔
      ∃ hx : x ∈ U, (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hx⟩ = a := by
  simp [quotientSupportComponentFinset]

/-- A neighbouring supported quotient site belongs to the same actual
connected component. This includes loops and short-period quotients. -/
theorem hmsosQuotientComponent_neighbor_mem (Q : FiniteTransverseQuotient)
    (U D : Finset (TransverseQuotientSites Q))
    (hD : D ∈ quotientSupportComponentFamily Q U)
    (x y : TransverseQuotientSites Q) (hx : x ∈ D) (hy : y ∈ U)
    (hxy : quotientSqStarAdj Q x y) : y ∈ D := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hD
  obtain ⟨hxU, hxa⟩ := (component_mem Q U a x).mp hx
  apply (component_mem Q U a y).mpr
  refine ⟨hy, ?_⟩
  by_cases he : x = y
  · subst y
    exact hxa
  · have hcomp := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (QuotientSupportGraphOn Q U).Adj ⟨x, hxU⟩ ⟨y, hy⟩ from ⟨he, hxy⟩)
    exact hcomp.symm.trans hxa

private theorem near_mem_nbhd2 (E : Finset Square) (x y : Square)
    (hx : x ∈ E) (hxy : x = y ∨ SqStarAdj x y) : y ∈ nbhd2 (E : Set Square) := by
  have hle : sqStarDistToSet y (E : Set Square) ≤ (sqStarDist y x : WithTop ℕ) :=
    sInf_le ⟨x, hx, rfl⟩
  have hd : sqStarDist y x ≤ 2 := by
    rcases hxy with rfl | hxy
    · simp [sqStarDist_eq_supDist]
    · rw [sqStarDist_eq_supDist]
      have hrev := sqStarGraph.adj_symm hxy
      exact le_trans hrev.2.le (by norm_num)
  exact hle.trans (show (sqStarDist y x : WithTop ℕ) ≤ (2 : WithTop ℕ) from
    WithTop.coe_le_coe.mpr hd)

/-- A boundary neighbour outside an embedded lift cannot represent its
quotient component. This is the precise injectivity use in the proof. -/
theorem hmsosEmbeddedSupport_boundary_not_mem {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (E : Finset Square)
    (hinj : Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) (nbhd2 (E : Set Square)))
    (hcover : E.image (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) = D)
    (x y : Square) (hx : x ∈ E) (hy : y ∉ E) (hxy : x = y ∨ SqStarAdj x y) :
    (QuotientAddGroup.mk y : TransverseTorus n Θ₁ Θ₂) ∉ D := by
  intro hD
  rw [← hcover] at hD
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hD
  have hzy : z = y := hinj (near_mem_nbhd2 E z z hz (Or.inl rfl))
    (near_mem_nbhd2 E x y hx hxy) he
  exact hy (hzy ▸ hz)

/-- The spin encoded by a complete sheet mark is exactly the original
fiber on its selected lift and the reference everywhere else. -/
theorem hmsosEmbeddedPeriodicMark_spin {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square) (c : Cube) :
    hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ)
      (hmsosEmbeddedPeriodicMark ψ σ D S) c =
      if squareOfCube c ∈ S ∧
        (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D
      then σ.val c else ψ.sortSpin c := by
  simp only [hmsosPlanarMarkedSpin, hmsosPeriodicPlanarReference,
    ← ψ.quotientHeight_spin,
    hmsosEmbeddedPeriodicMark, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
    hmsosIsolatedSpinChange, Finset.mem_coe]
  by_cases hS : squareOfCube c ∈ S <;>
    by_cases hD : (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D <;>
    cases hs : σ.val c <;> cases hr : sosSpin ψ.quotientHeight.val c <;> simp_all

/-- Every actual isolated embedded mark retains physical monotonicity.
The source fibre already supplies `hmono`; no planar-admissibility
hypothesis is imposed on the sheet pullback. -/
theorem hmsosEmbeddedPeriodicMark_localMonotonicity {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight σ))
    (S : Finset Square)
    (hinj : Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
      (nbhd2 ((S.filter fun x => QuotientAddGroup.mk x ∈ D) : Set Square)))
    (hcover : (S.filter fun x => QuotientAddGroup.mk x ∈ D).image
      (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) = D) :
    HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ)
      (hmsosEmbeddedPeriodicMark ψ σ D S)) := by
  let E := S.filter fun x => QuotientAddGroup.mk x ∈ D
  have hspin (c : Cube) : hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ)
      (hmsosEmbeddedPeriodicMark ψ σ D S) c =
      if squareOfCube c ∈ E then σ.val c else ψ.sortSpin c := by
    simpa only [E, Finset.mem_filter] using hmsosEmbeddedPeriodicMark_spin ψ σ D S c
  have href (j : Fin 3) : AntitoneIn j ψ.sortSpin := by
    intro c
    have h := ψ.sortSpin_monotone (stepCube c j) j
    have he : stepCube c j - TiltedIsing.unitVec j = c := by
      fin_cases j <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.sub_def]
    rw [he] at h
    exact fun hc => h hc
  have hboundary (x y : Square) (hx : x ∈ E) (hy : y ∉ E)
      (hxy : x = y ∨ SqStarAdj x y) (c : Cube) (hc : squareOfCube c = y) :
      σ.val c = ψ.sortSpin c := by
    have hnot := hmsosEmbeddedSupport_boundary_not_mem D E hinj hcover x y hx hy hxy
    have hyU : (QuotientAddGroup.mk y : TransverseTorus n Θ₁ Θ₂) ∉
        quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight σ := by
      intro hyU
      have hxD : (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ D :=
        (Finset.mem_filter.mp hx).2
      exact hnot (hmsosQuotientComponent_neighbor_mem (periodicFootprintQuotient n Θ₁ Θ₂)
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight σ)
        D hD _ _ hxD hyU
        (hxy.elim (fun h => Or.inl (congrArg QuotientAddGroup.mk h))
          (fun h => Or.inr ⟨x, y, rfl, rfl, h⟩)))
    have hrefc := eq_sosSpin_of_not_mem_diffSupport (σ := σ.val)
      (h := ψ.quotientHeight.val) (c := c) (by
        intro hdiff
        have hlift := (congrArg (fun T : Set Square => squareOfCube c ∈ T)
          (quotientFiberDefectSupport_lift (periodicFootprintQuotient n Θ₁ Θ₂)
            ψ.quotientHeight σ)).mp hdiff
        change (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈
          quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
            ψ.quotientHeight σ at hlift
        rw [hc] at hlift
        exact hyU hlift)
    exact hrefc.trans (congrFun ψ.quotientHeight_spin c)
  have hanti (j : Fin 3) (hj : AntitoneIn j σ.val) :
      AntitoneIn j (hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ)
        (hmsosEmbeddedPeriodicMark ψ σ D S)) := by
    intro c
    let d := stepCube c j
    have hxy : squareOfCube c = squareOfCube d ∨ SqStarAdj (squareOfCube c) (squareOfCube d) := by
      fin_cases j <;> simp [d, stepCube, setCubeCoord, cubeCoord, squareOfCube, SqStarAdj, Prod.ext_iff]
    rw [hspin, hspin]
    by_cases hc : squareOfCube c ∈ E <;> by_cases hd : squareOfCube d ∈ E
    · simpa only [show squareOfCube (stepCube c j) ∈ E from hd, hc, ↓reduceIte] using hj c
    · have hdref := hboundary _ _ hc hd hxy d rfl
      simp only [hc, show squareOfCube (stepCube c j) ∉ E from hd, ↓reduceIte]
      rw [← hdref]
      exact hj c
    · have hcref := hboundary _ _ hd hc
        (hxy.elim (fun h => Or.inl h.symm) (fun h => Or.inr (sqStarGraph.adj_symm h))) c rfl
      simpa only [show squareOfCube (stepCube c j) ∈ E from hd, hc, hcref, ↓reduceIte] using hj c
    · simpa only [show squareOfCube (stepCube c j) ∉ E from hd, hc, ↓reduceIte] using href j c
  exact ⟨hanti 0 hmono.1, hanti 1 hmono.2⟩

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These declarations are geometric or law-transport construction helpers
for the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. They do not
register `#apply-reconstruction`, the physical-local-limit parent, or
the physical-GFF transfer parent.

* Reference, matching and family parameters range over their whole
  displayed carriers. The families retain full finite supports and
  changed-cube sets, including every sorting height.
* Every displayed finite window, coordinate, integer shift and period is
  universally quantified in the order printed in its header. A fixed
  patch embedding threshold is chosen after that patch and before all
  sufficiently large periods. This is not a uniform defect-size cutoff.
* `hshift` and `ht` express actual common-lift or tiling identities.
  Their use on canonical realizations is discharged by the proved
  rigidity and raw-matching identities. They are helper comparison
  conditions, not new premises of a source parent theorem.
* `hmono` is the actual fiber's retained physical monotonicity;
  `hsheet` is the exact faithful observation-sheet predicate.
  `hinj`, `hcover`, `href`, `hq`, `hdots`, and `hcolumns`, when present,
  are the explicitly displayed geometric or finite certificate
  conditions. The stronger embedded-window theorem discharges query
  sheet membership from canonical quotient injectivity.
* `hvalid` and `hmarg`, when present, are the support conclusion of the
  exact joint statement and the proved reference-marginal equality. No
  auxiliary stationary physical coupling is assumed.
* `hw` is precisely the actual admissible winding regime. Its positive
  first limiting slope gives divergence of the first winding; the
  second winding is unrestricted in the fixed-window injection bound.
* Each final proposition below is the exact proved conclusion: whole
  law equality, simultaneous family/observation transport, clopen cover,
  actual embedded list/spin/height agreement, or eventual canonical
  quotient injectivity, as indicated by its docstring.

### `hmsosQuotientComponent_neighbor_mem`

```lean
theorem hmsosQuotientComponent_neighbor_mem (Q : FiniteTransverseQuotient)
    (U D : Finset (TransverseQuotientSites Q))
    (hD : D ∈ quotientSupportComponentFamily Q U)
    (x y : TransverseQuotientSites Q) (hx : x ∈ D) (hy : y ∈ U)
    (hxy : quotientSqStarAdj Q x y) : y ∈ D
```

### `hmsosEmbeddedSupport_boundary_not_mem`

```lean
theorem hmsosEmbeddedSupport_boundary_not_mem {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (E : Finset Square)
    (hinj : Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) (nbhd2 (E : Set Square)))
    (hcover : E.image (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) = D)
    (x y : Square) (hx : x ∈ E) (hy : y ∉ E) (hxy : x = y ∨ SqStarAdj x y) :
    (QuotientAddGroup.mk y : TransverseTorus n Θ₁ Θ₂) ∉ D
```

### `hmsosEmbeddedPeriodicMark_spin`

```lean
theorem hmsosEmbeddedPeriodicMark_spin {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square) (c : Cube) :
    hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ)
      (hmsosEmbeddedPeriodicMark ψ σ D S) c =
      if squareOfCube c ∈ S ∧
        (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D
      then σ.val c else ψ.sortSpin c
```

### `hmsosEmbeddedPeriodicMark_localMonotonicity`

```lean
theorem hmsosEmbeddedPeriodicMark_localMonotonicity {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight σ))
    (S : Finset Square)
    (hinj : Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
      (nbhd2 ((S.filter fun x => QuotientAddGroup.mk x ∈ D) : Set Square)))
    (hcover : (S.filter fun x => QuotientAddGroup.mk x ∈ D).image
      (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) = D) :
    HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ)
      (hmsosEmbeddedPeriodicMark ψ σ D S))
```
-/
