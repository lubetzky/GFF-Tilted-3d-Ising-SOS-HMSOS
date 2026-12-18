-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerOrbitMasks
public import TiltedIsing.Impl.Lozenge.TorusStabilizer
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Physical face orbits in an anchored lift-first window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Tetris

/-- Two oriented faces represent the same orbit exactly when a period translates one to the other. -/
theorem liftFirst_cylOrientedFace_eq_iff_exists_shift {L : Type} [AddCommGroup L]
    (G : L →+ Cube) (f g : OrientedReferenceFace) :
    cylOrientedFace G f = cylOrientedFace G g ↔
      ∃ p : L, orientedFaceShift (G p) g = f := by
  constructor
  · intro h
    have hq := congrArg (fun q : CylOrientedFace G => q.1.1) h
    obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hq
    have hi := congrArg (fun q : CylOrientedFace G => q.1.2) h
    have ho := congrArg (fun q : CylOrientedFace G => q.2) h
    refine ⟨p, Prod.ext (Prod.ext ?_ hi.symm) ho.symm⟩
    change g.1.1 + G p = f.1.1
    change G p = f.1.1 - g.1.1 at hp
    rw [hp]
    abel
  · rintro ⟨p, rfl⟩
    have hq : (QuotientAddGroup.mk (g.1.1 + G p) : Cube ⧸ G.range) =
        QuotientAddGroup.mk g.1.1 := by
      exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨p, by abel⟩
    exact Prod.ext (Prod.ext hq rfl) rfl

/-- Physical face equality in the two cylinders agrees on a common lifted
window, including for non-reference faces with the same diagonal projection.
A period identifying two such faces belongs to the pattern stabilizer. -/
theorem liftFirst_anchoredFaceOrbit_eq_iff {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (M N : PeriodicHoneycombMatching L)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N)
    (t : Cube) (f g : OrientedReferenceFace)
    (hf : ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root)
    (hg : ∀ v ∈ projectedPlaquetteTriangles g.1, v ∈ P.liftComponent root) :
    cylOrientedFace (matchingPeriodHom M) f = cylOrientedFace (matchingPeriodHom M) g ↔
      cylOrientedFace (matchingPeriodHom N) (orientedFaceShift t f) =
        cylOrientedFace (matchingPeriodHom N) (orientedFaceShift t g) := by
  have stab (K : PeriodicHoneycombMatching L) (p : L)
      (hp : orientedFaceShift (matchingPeriodHom K p) g = f) :
      p ∈ P.componentStabilizer root := by
    let v := (plaquetteEdge g.1.1 g.1.2).1
    have hv : v ∈ projectedPlaquetteTriangles g.1 := by
      exact (mem_projectedPlaquetteTriangles_iff _ _).mpr (Or.inl rfl)
    have hv' : translateHex p.val v ∈ projectedPlaquetteTriangles f.1 := by
      rw [← hp]
      change translateHex p.val v ∈ projectedPlaquetteTriangles
        (interfaceTranslateBond (matchingPeriodHom K p) g.1)
      exact (mem_projectedPlaquetteTriangles_translate _ _ _).mpr
        ⟨v, hv, by
          change translateHex p.val v = translateHex (diagonalProjection (matchingPeriodHom K p)) v
          rw [matchingPeriodHom_projection]⟩
    exact mem_componentStabilizer_of_meet P root p.property (hg v hv) (hf _ hv')
  have commute (u : Cube) :
      orientedFaceShift u (orientedFaceShift t g) = orientedFaceShift t f ↔
        orientedFaceShift u g = f := by
    have hc : orientedFaceShift u (orientedFaceShift t g) =
        orientedFaceShift t (orientedFaceShift u g) := by
      have h : g.1.1 + t + u = g.1.1 + u + t := by abel
      exact Prod.ext (Prod.ext h rfl) rfl
    rw [hc]
    exact (orientedFaceShift t).injective.eq_iff
  rw [liftFirst_cylOrientedFace_eq_iff_exists_shift, liftFirst_cylOrientedFace_eq_iff_exists_shift]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, (commute _).mpr ?_⟩
    rw [← periodMapStabilizer P hP M N hM hN root ⟨p, stab M p hp⟩]
    exact hp
  · rintro ⟨p, hp⟩
    have he := (commute _).mp hp
    refine ⟨p, ?_⟩
    rw [periodMapStabilizer P hP M N hM hN root ⟨p, stab N p he⟩]
    exact he

/-- An overlap of physical face orbits between two copied masks can be read
on their common lift. The statement concerns physical orbits, so coincidences
in diagonal projection alone do not create overlaps. -/
theorem liftFirst_rootedFaceCopy_inter_nonempty_iff {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (M N : PeriodicHoneycombMatching L)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (t : Cube)
    {V₁ V₂ : Set (CylOrientedFace (matchingPeriodHom M))}
    {V₁' V₂' : Set (CylOrientedFace (matchingPeriodHom N))}
    (h₁ : AuxiliaryLiftFirstRootedFaceCopy (matchingPeriodHom M) (matchingPeriodHom N)
      (P.liftComponent root) t V₁ V₁')
    (h₂ : AuxiliaryLiftFirstRootedFaceCopy (matchingPeriodHom M) (matchingPeriodHom N)
      (P.liftComponent root) t V₂ V₂') :
    (V₁ ∩ V₂).Nonempty ↔ (V₁' ∩ V₂').Nonempty := by
  obtain ⟨F₁, hf₁, rfl, rfl⟩ := h₁
  obtain ⟨F₂, hf₂, rfl, rfl⟩ := h₂
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, g, hg, he⟩
    have he' := (liftFirst_anchoredFaceOrbit_eq_iff P hP root M N hM hN t g f
      (hf₂ g hg) (hf₁ f hf)).mp he
    exact ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, _, ⟨g, hg, rfl⟩, he'⟩
  · rintro ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, _, ⟨g, hg, rfl⟩, he⟩
    have he' := (liftFirst_anchoredFaceOrbit_eq_iff P hP root M N hM hN t g f
      (hf₂ g hg) (hf₁ f hf)).mpr he
    exact ⟨_, ⟨f, hf, rfl⟩, g, hg, he'⟩

end TiltedIsing.Impl.RG
