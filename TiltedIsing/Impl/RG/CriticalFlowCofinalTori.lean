-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementCarriers
import TiltedIsing.Impl.Sector.FreeCentralSectorWindingParity
import Mathlib.Tactic

/-! # Quotient geometry for general canonical limits -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge

/-- The constant orientation with zero displacement pairs the two colours
at each coordinate class, including on short quotients with parallel edges. -/
theorem rgTorusPerfectEdgeMatching_nonempty (T : RGTorusShape) :
    Nonempty (RGTorusPerfectEdgeMatching T) := by
  classical
  let Γ := rgPeriodLattice T.basis
  let edge (v : RGTorusBlackVertex T) : RGTorusEdgeOrbit T := (v, 2)
  let M := Finset.univ.image edge
  have hwhite (v : RGTorusBlackVertex T) :
      rgTorusEdgeWhiteEndpoint (edge v) = (v.val.1, false) := by
    have hoff : honeycombOffset 2 = 0 := by rfl
    simp [rgTorusEdgeWhiteEndpoint, edge, quotientNeighbor, v.property, hoff]
  refine ⟨⟨M, ?_, ?_⟩⟩
  · intro e he f hf hne
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hf
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' : x.1 = v.val.1 := by
      rw [rgTorusEdgeOrbitSupport, hwhite] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact congrArg Prod.fst h
      · have hh : x = (v.val.1, false) := Finset.mem_singleton.mp h
        rw [hh]
    have hy' : x.1 = w.val.1 := by
      rw [rgTorusEdgeOrbitSupport, hwhite] at hy
      rcases Finset.mem_insert.mp hy with h | h
      · exact congrArg Prod.fst h
      · have hh : x = (w.val.1, false) := Finset.mem_singleton.mp h
        rw [hh]
    apply hne
    congr 1
    exact Subtype.ext (Prod.ext (hx'.symm.trans hy') (v.property.trans w.property.symm))
  · rintro ⟨q, b⟩
    let v : RGTorusBlackVertex T := ⟨((q, true) : QuotientHexVertex Γ), rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨edge v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [rgTorusEdgeOrbitSupport, hwhite]
    cases b <;> simp [edge, v]

/-- From any cofinal sequence of member tori, discard small sizes so every
remaining quotient distinguishes all three orientations. The size threshold
depends only on the common shape bound. -/
theorem coefficientRgCofinalTori_with_injectiveNeighbors
    {F : RGAdmissible (ℝ × ℝ)} {H : ℝ}
    (hshape : ∀ T ∈ F.tori, rgTorusShapeNorm T ≤ H)
    (hcofinal : ∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ F.tori) ∧
      Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) :
    ∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ F.tori) ∧
      Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop ∧
      ∀ k v, Function.Injective (quotientNeighbor (rgPeriodLattice (T k).basis) v) := by
  obtain ⟨U, hU, hscale⟩ := hcofinal
  obtain ⟨N, hinj⟩ := freeSectorQuotientNeighbor_injective_of_shape H
  have hlarge (k : ℕ+) : ∃ T ∈ F.tori, max N k.val ≤ (T.scale : ℕ) := by
    obtain ⟨j, hj⟩ := (hscale.eventually_ge_atTop (max N k.val)).exists
    exact ⟨U j, hU j, hj⟩
  choose T hT hN using hlarge
  refine ⟨T, hT, ?_, fun k => hinj (T k) ((le_max_left ..).trans (hN k)) (hshape _ (hT k))⟩
  exact tendsto_atTop_mono (fun k => (le_max_right ..).trans (hN k))
    tendsto_PNat_val_atTop_atTop

end TiltedIsing.Impl.RG
