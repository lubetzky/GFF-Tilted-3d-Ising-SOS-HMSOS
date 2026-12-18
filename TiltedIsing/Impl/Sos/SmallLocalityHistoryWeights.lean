-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityHistoryEquiv
public import TiltedIsing.Impl.Sos.SmallLocalityHistoryEnergy

/-! # Both stage energies and the actual history series

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The complete history equivalence preserves the physical
bond energies in each stage separately, hence the actual Boltzmann series.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The first physical excess of a finite planar history, relative to its
original reference, with all direction-labelled bonds counted. -/
def SosLocalPlanarHistory.outerExcess {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}
    (h : SosLocalPlanarHistory φ S) : ℤ :=
  ∑' b : Bond, sosLocalityBondWeight h.intermediate.1 φ.1 b

/-- The second physical excess, relative to the actual planar intermediate. -/
def SosLocalPlanarHistory.innerExcess {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}
    (h : SosLocalPlanarHistory φ S) : ℤ :=
  ∑' b : Bond, sosLocalityBondWeight h.finalState.1 h.intermediate.1 b

/-- The total source excess of the two-step finite planar history. -/
def SosLocalPlanarHistory.excess {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}
    (h : SosLocalPlanarHistory φ S) : ℝ := (h.outerExcess : ℝ) + h.innerExcess

section Geometry
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castAdd 1) ⁻¹' V j)
    (hstar : ∀ j : Fin 2, ∀ x ∈ axisPlanePoint (j.castAdd 1) '' S,
      ∀ y, SqStarAdj x y → y ∈ V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castAdd 1)) (V j))

/-- Both source stage excesses are preserved separately. The periodic side
uses the frozen `isingEnergy`, rather than a new definition of energy. -/
theorem sosSmallLocality_historyEquiv_stageEnergy (h : SosLocalPlanarHistory φ S) :
    let k := (sosSmallLocality_historyEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h).1
    h.outerExcess = (TiltedIsing.isingEnergy n k.intermediate : ℤ) -
        TiltedIsing.isingEnergy n φ.1 ∧
      h.innerExcess = (TiltedIsing.isingEnergy n k.finalSurface : ℤ) -
        TiltedIsing.isingEnergy n k.intermediate := by
  let e := sosSmallLocality_historyEquiv φ hφ S T hS hST hT hnb V hSV hstar hV
  have hleft := e.symm_apply_apply h
  rw [sosSmallLocality_historyEquiv_symm φ hφ S T hS hST hT hnb V hSV hstar hV] at hleft
  have hH : (sosSmallLocality_historyLiftStates (e h)).1.1 = h.intermediate.1 :=
    congrArg (fun k : SosLocalPlanarHistory φ S => k.intermediate.1) hleft
  have hF : (sosSmallLocality_historyLiftStates (e h)).2.1 = h.finalState.1 :=
    congrArg (fun k : SosLocalPlanarHistory φ S => k.finalState.1) hleft
  have he := sosSmallLocality_historyLiftStates_stageEnergy S T hST hT hnb (e h)
  rw [hH, hF] at he
  exact he

/-- Total actual excess is preserved by the explicit history equivalence. -/
theorem sosSmallLocality_historyEquiv_excess (h : SosLocalPlanarHistory φ S) :
    h.excess =
      (sosSmallLocality_historyEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h).1.excess := by
  obtain ⟨h₁, h₂⟩ := sosSmallLocality_historyEquiv_stageEnergy φ hφ S T hS hST hT hnb V hSV hstar hV h
  unfold SosLocalPlanarHistory.excess twoStepHistory.excess
  rw [h₁, h₂]
  push_cast
  rfl

include hS hST hT hnb hSV hstar hV in
/-- Reindex the actual nonnegative history series along the complete
family-level equivalence, with no summability assumption or cutoff loss. -/
theorem sosSmallLocality_historyWeightSum (β : ℝ) :
    (∑' h : SosLocalPlanarHistory φ S, ENNReal.ofReal (Real.exp (-β * h.excess))) =
      ∑' h : SosEmbeddedHistory φ hφ S, ENNReal.ofReal (Real.exp (-β * h.1.excess)) := by
  let e := sosSmallLocality_historyEquiv φ hφ S T hS hST hT hnb V hSV hstar hV
  calc
    _ = ∑' h : SosLocalPlanarHistory φ S,
        ENNReal.ofReal (Real.exp (-β * (e h).1.excess)) := by
      apply tsum_congr
      intro h
      rw [sosSmallLocality_historyEquiv_excess φ hφ S T hS hST hT hnb V hSV hstar hV h]
    _ = _ := e.tsum_eq (fun h : SosEmbeddedHistory φ hφ S =>
      ENNReal.ofReal (Real.exp (-β * h.1.excess)))

end Geometry

end
end TiltedIsing.Impl.Sos
end
