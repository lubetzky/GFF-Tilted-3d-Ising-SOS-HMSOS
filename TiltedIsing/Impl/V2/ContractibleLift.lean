-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
public import TiltedIsing.Impl.RG.TorusFirstStepPatternSystole
import TiltedIsing.Impl.RG.CanonicalLiftGeometry
import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure

/-! # Uniqueness of contractible pattern lifts -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- Planar lifts of a contractible torus pattern differ by a period translation
(§1 [`sec:intro`]). -/
theorem rgPlanarTranslationRelated_of_contractible {T : RGTorusShape} {P : RGTorusPattern T}
    (hP : ¬ rgTorusPatternNoncontractible P) {Q Q' : RGPlanarPattern}
    (hQ : torusFirstStepPlanarPatternProjection T Q = some P)
    (hQ' : torusFirstStepPlanarPatternProjection T Q' = some P) :
    rgPlanarTranslationRelated Q Q' := by
  classical
  let L := rgPeriodLattice T.basis
  let π := quotientHex L
  let S := {v : HexVertex | π v ∈ rgTorusPatternSupport P}
  have hperiod {t : HexCoord} (ht : t ∈ L) (v : HexVertex) :
      π (translateHex t v) = π v := quotientHex_translate_period ht v
  have himage (R : RGPlanarPattern) (hR : torusFirstStepPlanarPatternProjection T R = some P) :
      (rgPlanarPatternEdges R).image (rgPlanarEdgeOrbit T) = P.1 := by
    obtain ⟨hi, h⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T R P).mp hR
    exact (torusFirstStep_projectPlanarPattern_edges T R hi).symm.trans (congrArg Subtype.val h)
  have hedge (R : RGPlanarPattern) (hR : torusFirstStepPlanarPatternProjection T R = some P)
      (e : HexVertex × HexVertex) :
      rgPlanarEdgeOrbit T e ∈ P.1 ↔
        ∃ f ∈ R.1.1, rgPlanarEdgeOrbit T f = rgPlanarEdgeOrbit T e := by
    rw [← himage R hR, Finset.mem_image]
    simp only [rgPlanarPatternEdges, Set.Finite.mem_toFinset]
  have hsupp (R : RGPlanarPattern) (hR : torusFirstStepPlanarPatternProjection T R = some P) :
      rgPlanarPatternSupport R.1 ⊆ S := by
    rintro v ⟨e, he, hv⟩
    have h : rgPlanarEdgeOrbit T e ∈ P.1 := (hedge R hR e).mpr ⟨e, he, rfl⟩
    change π v ∈ rgTorusEdgeFamilySupport P.1
    refine Finset.mem_biUnion.mpr ⟨_, h, ?_⟩
    rw [torusFirstTrees_projectedEdge_support T e (R.1.2.1 e he)]
    rcases hv with rfl | rfl <;> simp [π, L]
  have hblack (R : RGPlanarPattern) (e : HexVertex × HexVertex) (he : e ∈ R.1.1) :
      (rgPlanarEdgeOrbit T e).1.val = π e.1 := by
    simp [rgPlanarEdgeOrbit, R.blackFirst e he, π, L]
  obtain ⟨e, he⟩ := Q.nonempty
  obtain ⟨e', he', horbit⟩ := (hedge Q' hQ' e).mp ((hedge Q hQ e).mpr ⟨e, he, rfl⟩)
  have hroot : π e'.1 = π e.1 := by
    rw [← hblack Q' e' he', ← hblack Q e he, horbit]
  let d := e'.1.1 - e.1.1
  have hd : d ∈ L := ((quotientHex_eq_iff L _ _).mp hroot).1
  have halign : translateHex d e.1 = e'.1 := by
    apply Prod.ext
    · change e.1.1 + (e'.1.1 - e.1.1) = e'.1.1
      abel
    · exact ((quotientHex_eq_iff L _ _).mp hroot).2.symm
  let lift (R : RGPlanarPattern) (hR : torusFirstStepPlanarPatternProjection T R = some P)
      (t : HexCoord) (ht : t ∈ L) : honeycomb.induce (rgPlanarPatternSupport R.1) →g
        honeycomb.induce S :=
    { toFun := fun x => ⟨translateHex t x.val, by
        change π (translateHex t x.val) ∈ rgTorusPatternSupport P
        rw [hperiod ht]
        exact hsupp R hR x.property⟩
      map_rel' := fun h => honeycomb_translate_adj t h }
  let a := lift Q hQ d hd
  let b := lift Q' hQ' 0 (L.zero_mem)
  have hcommon : a ⟨e.1, ⟨e, he, Or.inl rfl⟩⟩ = b ⟨e'.1, ⟨e', he', Or.inl rfl⟩⟩ := by
    apply Subtype.ext
    simpa [a, b, lift, translateHex] using halign
  have hmatch {f f' : HexVertex × HexVertex} (hf : f ∈ Q.1.1) (hf' : f' ∈ Q'.1.1)
      (horb : rgPlanarEdgeOrbit T f = rgPlanarEdgeOrbit T f') :
      rgTranslatePlanarEdge d f = f' := by
    let x : rgPlanarPatternSupport Q.1 := ⟨f.1, ⟨f, hf, Or.inl rfl⟩⟩
    let y : rgPlanarPatternSupport Q'.1 := ⟨f'.1, ⟨f', hf', Or.inl rfl⟩⟩
    have hx := (Q.2.2.2.preconnected x ⟨e.1, ⟨e, he, Or.inl rfl⟩⟩).map a
    have hy := (Q'.2.2.2.preconnected ⟨e'.1, ⟨e', he', Or.inl rfl⟩⟩ y).map b
    rw [hcommon] at hx
    have hp : π (a x).val = π (b y).val := by
      change π (translateHex d f.1) = π (translateHex 0 f'.1)
      rw [hperiod hd, hperiod L.zero_mem,
        ← hblack Q f hf, ← hblack Q' f' hf', horb]
    have hxy : a x = b y := by
      by_contra hne
      exact hP ⟨a x, b y, hne, hp, hx.trans hy⟩
    have hfirst : translateHex d f.1 = f'.1 := by
      simpa [a, b, lift, x, y, translateHex] using congrArg Subtype.val hxy
    have hdir : edgeOrientation f.1 f.2 = edgeOrientation f'.1 f'.2 := congrArg Prod.snd horb
    refine Prod.ext hfirst ?_
    change translateHex d f.2 = f'.2
    rw [← lozengeNeighbor_edgeOrientation (Q.1.2.1 f hf), ← lozengeNeighbor_translateHex,
      hfirst, hdir, lozengeNeighbor_edgeOrientation (Q'.1.2.1 f' hf')]
  refine ⟨d, ?_⟩
  ext f'
  constructor
  · intro hf'
    obtain ⟨f, hf, horb⟩ :=
      (hedge Q hQ f').mp ((hedge Q' hQ' f').mpr ⟨f', hf', rfl⟩)
    exact ⟨f, hf, hmatch hf hf' horb⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨g, hg, horb⟩ :=
      (hedge Q' hQ' f).mp ((hedge Q hQ f).mpr ⟨f, hf, rfl⟩)
    exact hmatch hf hg horb.symm ▸ hg

end TiltedIsing.Impl.RG
