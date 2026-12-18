-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarHistoryReanchor
public import TiltedIsing.Impl.Interface.InterfacePlanarBallReferenceReanchor

/-! # Contact weights in shifted planar coordinates

The perturbation action on labels reindexes the whole contact sum when
the reference and three-stage history are translated together
(Definition 3.27 [`def:interface-perturbation`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

private def planarContactShiftEquiv {C₀ : ℕ} (U : InterfacePerturbation C₀) (d : Cube) :
    U.family.Label none ≃ U.family.Label none where
  toFun := U.translation.shiftLabel none d
  invFun := U.translation.shiftLabel none (-d)
  left_inv x := by rw [← U.translation.shiftLabel_add, neg_add_cancel,
    U.translation.shiftLabel_zero]
  right_inv x := by rw [← U.translation.shiftLabel_add, add_neg_cancel,
    U.translation.shiftLabel_zero]

private theorem planarContactIndicator_shift {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (v : Cube) (σ : Cube → Bool) (x : U.family.Label none) :
    contactSetIndicator U.family none (planarContactShiftEquiv U (-v) x)
      (interfacePerturbedPlanarContactFaces U.family (sosLocalitySpinShift v σ)) =
    contactSetIndicator U.family none x (interfacePerturbedPlanarContactFaces U.family σ) := by
  let f := interfacePlaquetteTranslate U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv none (-v)
  have hm (p : U.family.Plaquette none) :
      f p ∈ interfacePerturbedPlanarContactFaces U.family (sosLocalitySpinShift v σ) ↔
        p ∈ interfacePerturbedPlanarContactFaces U.family σ := by
    let b := U.family.planarPlaquetteEquiv p
    have hbase : b.1 + -v + v = b.1 := by abel
    have htop : b.1 + -v + TiltedIsing.unitVec b.2 + v =
        b.1 + TiltedIsing.unitVec b.2 := by abel
    change f p ∈ interfacePerturbedPlanarContactFaces U.family (sosLocalitySpinShift v σ) ↔ _
    simp only [interfacePerturbedPlanarContactFaces, Set.mem_ofPred_eq, f,
      interfacePlaquetteTranslate, Equiv.apply_symm_apply, sosLocalitySpinShift]
    change (σ (b.1 + -v + v) ≠ σ (b.1 + -v + TiltedIsing.unitVec b.2 + v)) ↔
      σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)
    rw [hbase, htop]
  unfold contactSetIndicator
  congr 1
  apply propext
  constructor
  · rintro ⟨p, hp, hcarrier⟩
    obtain ⟨q, hq, rfl⟩ := (U.translation.carrier_shift none (-v) x p).mp hcarrier
    exact ⟨q, (hm q).mp hp, hq⟩
  · rintro ⟨q, hq, hcarrier⟩
    exact ⟨f q, (hm q).mpr hq,
      (U.translation.carrier_shift none (-v) x _).mpr ⟨q, hcarrier, rfl⟩⟩

/-- The full planar history weight is preserved under a common translation
when the label restriction is transported by the perturbation's label action. -/
theorem interfacePerturbedPlanarHistoryWeight_shift_of_retained
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ) (v : Cube)
    (keep keep' : U.family.Label none → Prop)
    (hkeep : ∀ x, keep' (U.translation.shiftLabel none (-v) x) ↔ keep x) :
    interfacePerturbedPlanarHistoryWeight U β keep' (H.shift v) =
      interfacePerturbedPlanarHistoryWeight U β keep H := by
  unfold interfacePerturbedPlanarHistoryWeight
  rw [H.shift_excess v]
  suffices he :
      restrictedPlaneContactDifferenceEnergy U.family β keep'
        (interfacePerturbedPlanarContactFaces U.family (sosLocalitySpinShift v H.interface.1))
        (interfacePerturbedPlanarContactFaces U.family (sosLocalitySpinShift v φ.spin)) =
      restrictedPlaneContactDifferenceEnergy U.family β keep
        (interfacePerturbedPlanarContactFaces U.family H.interface.1)
        (interfacePerturbedPlanarContactFaces U.family φ.spin) by
    rw [show (H.shift v).interface.1 = sosLocalitySpinShift v H.interface.1 from rfl]
    exact congrArg (fun E => ENNReal.ofReal (Real.exp (-β * (H.excess : ℝ) + E))) he
  unfold restrictedPlaneContactDifferenceEnergy
  rw [← (planarContactShiftEquiv U (-v)).tsum_eq]
  apply tsum_congr
  intro x
  unfold restrictedPlaneContactDifferenceTerm
  have hk : keep' (planarContactShiftEquiv U (-v) x) = keep x := propext (hkeep x)
  rw [hk, planarContactIndicator_shift, planarContactIndicator_shift]
  have hactivity : contactActivity U.family β none (planarContactShiftEquiv U (-v) x) =
      contactActivity U.family β none x := by
    change contactActivity U.family β none (U.translation.shiftLabel none (-v) x) = _
    unfold contactActivity
    rw [U.translation.coefficient_shift, U.translation.mass_shift]
  rw [hactivity]

end
end TiltedIsing.Impl.Interface
