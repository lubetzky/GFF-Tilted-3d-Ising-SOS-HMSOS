-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePalmActionMeasure
import Mathlib.Tactic

/-! # Ergodicity of the actual interface Palm section

The joint diagonal mixing used in §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] implies
ergodicity. Its restriction to the physical section inherits
ergodicity by the anchor orbit identity of the proof of Lemma 6.15 [`lem:physical-reconstruction`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter Topology MeasureTheory TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal

/-- A set invariant under the first diagonal generator is trivial under
a stationary mixing joint law. -/
theorem interfaceJointShift_ergodic_of_mixing
    (Q : ProbabilityMeasure InterfaceJointLimitConfiguration) (hQ : InterfaceJointStationaryMixing Q)
    (E : Set InterfaceJointLimitConfiguration) (hE : MeasurableSet E)
    (hi : (interfaceJointLimitShift (1, 0) ⁻¹' E) =ᵐ[(Q : Measure _)] E) :
    (Q : Measure _) E = 0 ∨ (Q : Measure _) Eᶜ = 0 := by
  have hpow (n : ℕ) : ∀ᵐ x ∂(Q : Measure _),
      interfaceJointLimitShift ((n : ℤ), 0) x ∈ E ↔ x ∈ E := by
    induction n with
    | zero =>
      refine Filter.Eventually.of_forall fun x => ?_
      change interfaceJointLimitShift 0 x ∈ E ↔ x ∈ E
      simp [interfaceJointLimitShift]
    | succ n ih =>
      have hstep := (hQ.1 (1, 0)).quasiMeasurePreserving.ae ih
      filter_upwards [hstep, hi] with x hx h1
      have he' : interfaceJointLimitShift (((n + 1 : ℕ) : ℤ), 0) x =
          interfaceJointLimitShift ((n : ℤ), 0) (interfaceJointLimitShift (1, 0) x) := by
        have hcoord : (((n + 1 : ℕ) : ℤ), (0 : ℤ)) = ((n : ℤ), 0) + (1, 0) := by
          ext <;> simp
        rw [hcoord]
        simp [interfaceJointLimitShift, add_assoc]
      rw [he']
      exact hx.trans (Iff.of_eq h1)
  have hconstant (n : ℕ) : (Q : Measure _).real
      (E ∩ interfaceJointLimitShift ((n : ℤ), 0) ⁻¹' E) = (Q : Measure _).real E := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hpow n] with x hx
    exact propext ⟨And.left, fun h => ⟨h, hx.mpr h⟩⟩
  have hinj : Function.Injective (fun n : ℕ => ((n : ℤ), (0 : ℤ))) := by
    intro a b h
    have he : (a : ℤ) = (b : ℤ) := congrArg Prod.fst h
    exact_mod_cast he
  have ht : Tendsto (fun n : ℕ => ((n : ℤ), (0 : ℤ))) atTop cofinite :=
    Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite
  have heq : (Q : Measure _).real E = (Q : Measure _).real E * (Q : Measure _).real E :=
    tendsto_nhds_unique tendsto_const_nhds ((hQ.2 E E hE hE).comp ht |>.congr hconstant)
  have hz : (Q : Measure _).real E * ((Q : Measure _).real E - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _))
  · right
    have h₁ : (Q : Measure _).real E = 1 := by linarith
    exact (prob_compl_eq_zero_iff hE).mpr ((ENNReal.toReal_eq_one_iff _).mp h₁)

/-- The diagonal action on the complete marked configuration is ergodic
under the actual joint mixing hypothesis. -/
def interfaceJointDiagonalErgodicAction
    (Q : ProbabilityMeasure InterfaceJointLimitConfiguration) (hQ : InterfaceJointStationaryMixing Q) :
    TiltedIsing.Impl.ErgodicCorrectionFieldAction InterfaceJointLimitConfiguration (Q : Measure _) where
  shift := interfaceJointShiftEquiv
  shift_zero := by
    apply MeasurableEquiv.ext
    funext x
    change interfaceJointLimitShift 0 x = x
    simp [interfaceJointLimitShift]
  shift_add v w := by
    apply MeasurableEquiv.ext
    funext x
    change interfaceJointLimitShift (v + w) x =
      interfaceJointLimitShift v (interfaceJointLimitShift w x)
    simp [interfaceJointLimitShift, add_assoc]
  measurePreserving := hQ.1
  ergodic E hE h1 _ := interfaceJointShift_ergodic_of_mixing Q hQ E hE h1

/-- Ergodicity of the physical Palm shift of the actual complete joint
law, expressed on the proper horizontal section before normalization. -/
theorem interfaceJointPalm_ergodic_of_mixing
    (Q : ProbabilityMeasure InterfaceJointLimitConfiguration) (hQ : InterfaceJointStationaryMixing Q)
    (E : Set InterfaceJointPalmSample) (hE : MeasurableSet E)
    (hi : ∀ v, (interfaceJointPalmShift v ⁻¹' E) =ᵐ[
      (Q : Measure InterfaceJointLimitConfiguration).comap
        ((↑) : InterfaceJointPalmSample → InterfaceJointLimitConfiguration)] E) :
    (Q : Measure InterfaceJointLimitConfiguration).comap
        ((↑) : InterfaceJointPalmSample → InterfaceJointLimitConfiguration) E = 0 ∨
      (Q : Measure InterfaceJointLimitConfiguration).comap
        ((↑) : InterfaceJointPalmSample → InterfaceJointLimitConfiguration) Eᶜ = 0 := by
  apply physical_reconstruction_palm_section_ergodic
    (interfaceJointDiagonalErgodicAction Q hQ) interfaceJointPalmSection
    measurableSet_interfaceJointPalmSection interfaceJointPalmEquiv
    (by
      apply MeasurableEquiv.ext
      funext x
      exact interfaceJointPalmShift_zero x)
    (by
      intro v w
      apply MeasurableEquiv.ext
      funext x
      exact (interfaceJointPalmShift_add v w x).symm)
    E hE hi
  exact interfaceJointPalm_orbits

end TiltedIsing.Impl.Transfer
end
