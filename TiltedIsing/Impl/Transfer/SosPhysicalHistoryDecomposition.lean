-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalHistoryAtoms
import TiltedIsing.Impl.Sos.ActualLayerQuotientInverse
import TiltedIsing.Impl.Sos.SmallLocalityFibers
import TiltedIsing.Impl.Interface.IsolatedPatchPeriodic

/-! # Decomposing the physical SOS sorting stages

Definition 3.13 [`def:two-step-history`]. An isolated sorting defect takes the
actual stage spins on one connected quotient support and the preceding
reference elsewhere. Neither stage is restricted to a finite cutoff.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open SimpleGraph
open scoped Classical
noncomputable section

private theorem axis_support_iff {i : Fin 3} {σ τ : Cube → Bool} (x : Square) :
    x ∈ axisDefectSupport i σ τ ↔ ∃ c, axisPlanePoint i c = x ∧ σ c ≠ τ c := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    refine ⟨setCubeCoord (axisDefectSupport.axisFiberBase i x) i k, ?_, hk⟩
    fin_cases i <;> rfl
  · rintro ⟨c,rfl,hc⟩
    exact axisDefectSupport_of_spin_ne i σ τ c hc

/-- A complete periodic sorting stage has an unordered separated family of
actual quotient defects. The common slab in the proof is chosen from the
two configurations and has no effect on the resulting defect carrier. -/
theorem sosPeriodicStage_exists_defectFamily
    {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) {τ σ : Cube → Bool}
    (hτ : ∃ M, τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hσ : ∃ M, σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hvertτ : AntitoneIn 2 τ) (hvertσ : AntitoneIn 2 σ)
    (hfix : tetris i τ = τ) (hsort : tetris i σ = τ) :
    ∃ F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ),
      ∃ hF : AxisDefectFamilySeparated F,
        (∀ d ∈ F, d.support.Nonempty) ∧
        σ = combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF := by
  obtain ⟨a, ha⟩ := hτ
  obtain ⟨b, hb⟩ := hσ
  let K := max a b
  have ht := interfaceTiltedConfigs_mono (le_max_left a b) ha
  have hs := interfaceTiltedConfigs_mono (le_max_right a b) hb
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let π : Square → TransverseQuotientSites Q := QuotientAddGroup.mk
  let U : Set (TransverseQuotientSites Q) := π '' axisDefectSupport i σ τ
  let G := (quotientSupportGraph Q).induce U
  let D (C : G.ConnectedComponent) : Set (TransverseQuotientSites Q) :=
    Subtype.val '' C.supp
  have memD (C : G.ConnectedComponent) (x : TransverseQuotientSites Q) :
      x ∈ D C ↔ ∃ hx : x ∈ U, G.connectedComponentMk ⟨x,hx⟩ = C := by
    simp only [D, Set.mem_image, ConnectedComponent.mem_supp_iff]
    constructor
    · rintro ⟨⟨v,hv⟩,hc,rfl⟩
      exact ⟨hv,hc⟩
    · rintro ⟨hx,hc⟩
      exact ⟨⟨x,hx⟩,hc,rfl⟩
  have neighbor (C : G.ConnectedComponent) {x y : TransverseQuotientSites Q}
      (hx : x ∈ D C) (hy : y ∈ U) (hxy : quotientSqStarAdj Q x y) : y ∈ D C := by
    obtain ⟨hxU,hC⟩ := (memD C x).mp hx
    refine (memD C y).mpr ⟨hy,?_⟩
    by_cases he : x = y
    · subst y
      exact hC
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj
        (show G.Adj ⟨x,hxU⟩ ⟨y,hy⟩ from ⟨he,hxy⟩)).symm.trans hC
  have liftU (x : Square) : π x ∈ U ↔ x ∈ axisDefectSupport i σ τ := by
    refine ⟨?_, fun hx => ⟨x,hx,rfl⟩⟩
    rintro ⟨y,hy,hxy⟩
    obtain ⟨c,hc,hd⟩ := (axis_support_iff y).mp hy
    have he : (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ i) =
        QuotientAddGroup.mk x := hxy
    obtain ⟨v,hv⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    have hp : axisPlanePoint i (c - physicalPeriods n Θ₁ Θ₂ v) = x := by
      change axisProjection i (c - physicalPeriods n Θ₁ Θ₂ v) = x
      rw [map_sub]
      change axisPlanePoint i c - axisPeriodMap n Θ₁ Θ₂ i v = x
      rw [hc,hv,sub_sub_cancel]
    have hτp := tiltedConfigs_periodic_physicalPeriod ht v (c - physicalPeriods n Θ₁ Θ₂ v)
    have hσp := tiltedConfigs_periodic_physicalPeriod hs v (c - physicalPeriods n Θ₁ Θ₂ v)
    rw [sub_add_cancel] at hτp hσp
    exact (axis_support_iff x).mpr ⟨_,hp,by rwa [← hτp, ← hσp]⟩
  let cut (C : G.ConnectedComponent) (c : Cube) :=
    if π (axisPlanePoint i c) ∈ D C then σ c else τ c
  have period (C : G.ConnectedComponent) (v : Square) (c : Cube) :
      cut C (c + physicalPeriods n Θ₁ Θ₂ v) = cut C c := by
    have he : π (axisPlanePoint i (c + physicalPeriods n Θ₁ Θ₂ v)) ∈ D C ↔
        π (axisPlanePoint i c) ∈ D C :=
      axisSupportLift_add_physicalPeriod i (D C) c v
    simp only [cut, he, tiltedConfigs_periodic_physicalPeriod hs v c,
      tiltedConfigs_periodic_physicalPeriod ht v c]
  have periodic (C : G.ConnectedComponent) : cut C ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x,y,z⟩
      constructor
      · simpa [physicalPeriods, sub_eq_add_neg, Prod.mk_add_mk] using period C (1,0) (x,y,z)
      · simpa [physicalPeriods, sub_eq_add_neg, Prod.mk_add_mk] using period C (0,1) (x,y,z)
    · intro c hc
      simp [cut, hs.2.1 c hc, ht.2.1 c hc]
    · intro c hc
      simp [cut, hs.2.2 c hc, ht.2.2 c hc]
  have adj (c : Cube) :
      quotientSqStarAdj Q (π (axisPlanePoint i c)) (π (axisPlanePoint i (stepCube c 2))) := by
    fin_cases i
    · rcases c with ⟨x,y,z⟩
      apply Or.inr
      refine ⟨(y,z), (y,z+1), rfl,rfl,?_⟩
      simp [SqStarAdj]
    · apply Or.inr
      refine ⟨(c.1,c.2.2), (c.1,c.2.2+1), rfl,rfl,?_⟩
      simp [SqStarAdj]
    · exact Or.inl rfl
  have symmetric {x y} (hxy : quotientSqStarAdj Q x y) : quotientSqStarAdj Q y x := by
    rcases hxy with he | ⟨x',y',hx,hy,h⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨y',x',hy,hx,sqStarGraph.adj_symm h⟩
  have vertical (C : G.ConnectedComponent) : AntitoneIn 2 (cut C) := by
    intro c
    have outside (u v : Cube) (hu : π (axisPlanePoint i u) ∈ D C)
        (hv : π (axisPlanePoint i v) ∉ D C)
        (huv : quotientSqStarAdj Q (π (axisPlanePoint i u)) (π (axisPlanePoint i v))) :
        σ v = τ v := by
      by_contra hn
      exact hv (neighbor C hu ⟨_,axisDefectSupport_of_spin_ne i σ τ v hn,rfl⟩ huv)
    change cut C (stepCube c 2) ≤ cut C c
    unfold cut
    split_ifs with htop hbottom hbottom
    · exact hvertσ c
    · rw [← outside _ _ htop hbottom (symmetric (adj c))]
      exact hvertσ c
    · rw [← outside _ _ hbottom htop (adj c)]
      exact hvertσ c
    · exact hvertτ c
  have hsortC (C : G.ConnectedComponent) : tetris i (cut C) = τ := by
    funext c
    have hf : fiber i (cut C) c =
        if π (axisPlanePoint i c) ∈ D C then fiber i σ c else fiber i τ c := by
      funext k
      simp only [fiber, cut, axisPlanePoint_setCubeCoord]
      split_ifs <;> rfl
    change sorted (fiber i (cut C) c) _ = _
    rw [hf]
    split_ifs
    · exact congrFun hsort c
    · exact congrFun hfix c
  have hsupport (C : G.ConnectedComponent) :
      axisDefectSupport i (cut C) τ = axisSupportLift i (D C) := by
    ext x
    change x ∈ axisDefectSupport i (cut C) τ ↔ π x ∈ D C
    rw [axis_support_iff]
    constructor
    · rintro ⟨c,rfl,hc⟩
      by_contra hn
      exact hc (ite_eq_right hn)
    · intro hx
      have hxU := (memD C x).mp hx |>.choose
      obtain ⟨c,hc,hd⟩ := (axis_support_iff x).mp ((liftU x).mp hxU)
      exact ⟨c,hc,by simpa [cut,hc,hx] using hd⟩
  have nonemptyD (C : G.ConnectedComponent) : (D C).Nonempty := by
    obtain ⟨x,hx⟩ := C.exists_rep
    exact ⟨x.1, (memD C x.1).mpr ⟨x.2,hx⟩⟩
  have connectedD (C : G.ConnectedComponent) : AxisQuotientSqStarConnected i (D C) := by
    intro x y hx hy
    obtain ⟨hxU,hxC⟩ := (memD C x).mp hx
    obtain ⟨hyU,hyC⟩ := (memD C y).mp hy
    let v : C := ⟨⟨x,hxU⟩,(C.mem_supp_iff _).mpr hxC⟩
    let w : C := ⟨⟨y,hyU⟩,(C.mem_supp_iff _).mpr hyC⟩
    have hw := (C.toSimpleGraph.reachable_iff_reflTransGen v w).mp
      (C.connected_toSimpleGraph.preconnected v w)
    refine hw.lift (fun t : C => t.1.1) ?_
    intro a b hab
    have hrel : quotientSqStarAdj Q a.1.1 b.1.1 := hab.2
    have hne : a.1.1 ≠ b.1.1 := hab.1
    exact ⟨⟨a.1,a.2,rfl⟩,⟨b.1,b.2,rfl⟩,hrel.resolve_left hne⟩
  let d (C : G.ConnectedComponent) : AxisTorusDefect n Θ₁ Θ₂ i τ :=
    ⟨cut C, D C, ⟨K,periodic C,axisAntitoneIn2_isBubbleFree _ _ _ _ _ (vertical C)⟩,
      hsortC C, hsupport C, connectedD C⟩
  let : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  let : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk
    (fun C => C.exists_rep)
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ) :=
    (Set.toFinite (Set.univ : Set G.ConnectedComponent)).toFinset.image d
  have hF : AxisDefectFamilySeparated F := by
    intro a ha b hb hne x hx y hy hxy
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp hb
    have hyC := neighbor C hx ((memD J y).mp hy).choose hxy
    obtain ⟨hyU,hC⟩ := (memD C y).mp hyC
    obtain ⟨_,hJ⟩ := (memD J y).mp hy
    exact hne (congrArg d (hC.symm.trans hJ))
  refine ⟨F,hF,?_,?_⟩
  · intro a ha
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp ha
    exact nonemptyD C
  · funext c
    by_cases hx : π (axisPlanePoint i c) ∈ U
    · let C := G.connectedComponentMk ⟨π (axisPlanePoint i c),hx⟩
      have hd : d C ∈ F := Finset.mem_image.mpr ⟨C,by simp,rfl⟩
      have hc : π (axisPlanePoint i c) ∈ D C := (memD C _).mpr ⟨hx,rfl⟩
      rw [combineAxisDefectFamily_eq_on_support F hF (d C) hd c hc]
      exact (ite_eq_left hc).symm
    · have hsame : σ c = τ c := by
        by_contra hne
        exact hx ⟨_,axisDefectSupport_of_spin_ne i σ τ c hne,rfl⟩
      rw [hsame]
      symm
      apply combineAxisDefectFamily_eq_off_support
      intro a ha hc
      obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp ha
      exact hx ((memD C _).mp hc).choose

end
end TiltedIsing.Impl.Transfer
end
