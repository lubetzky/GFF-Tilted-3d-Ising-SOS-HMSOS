-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalRegimeKernel
public import TiltedIsing.Impl.Transfer.InterfaceActualWitnessTailFromRg

/-! # Coefficient RG on the actual interface diagonal sector -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped InterfaceDiscreteMeasurable

/-- Convert convergence of the orientation pushforwards into the equivalent
physical image cylinder statement. The finite observation is the same orientation
at the black anchor as in the joint encoder. -/
theorem interfaceSectorOrientationConvergence_of_imageMap {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ) (L : StationaryErgodicLozengeLaw)
    (h : ∀ (Θ : ℕ+ → ℕ+ × ℕ+), IsAdmissibleWinding θ₁ θ₂ Θ →
      ∃ Q : ℕ+ → Measure ((ℤ × ℤ) → InterfaceJointLimitBase),
        (∀ᶠ n : ℕ+ in atTop, ∀ hn : 3 ≤ (n : ℕ),
          Q n = (interfaceImageMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn).map
            interfaceJointBaseField) ∧
        ∀ (C : Finset (ℤ × ℤ)) (η : (ℤ × ℤ) → InterfaceJointLimitBase),
          Tendsto (fun n => Q n {φ | ∀ i ∈ C, φ i = η i}) atTop
            (𝓝 (interfaceLozengeBaseLaw L {φ | ∀ i ∈ C, φ i = η i}))) :
    InterfaceSectorOrientationConvergence U β θ₁ θ₂ L := by
  intro Θ hΘ C η
  obtain ⟨Q, hQ, hlim⟩ := h Θ hΘ
  let E : Set ((ℤ × ℤ) → InterfaceJointLimitBase) := {φ | ∀ i ∈ C, φ i = η i}
  have hE : MeasurableSet E := by
    have he : E = (C.restrict : ((ℤ × ℤ) → InterfaceJointLimitBase) →
        C → InterfaceJointLimitBase) ⁻¹' {C.restrict η} := by
      ext φ
      simp only [E, Set.mem_preimage, Set.mem_singleton_iff, Finset.restrict_def,
        funext_iff, Subtype.forall, Set.mem_ofPred_eq]
    rw [he]
    exact (measurableSet_singleton _).preimage (Finset.measurable_restrict _)
  apply (hlim C η).congr'
  filter_upwards [hQ, eventually_ge_atTop (3 : ℕ+)] with n hqn hn
  have hn3 : 3 ≤ (n : ℕ) := by exact_mod_cast hn
  rw [dite_eq_left hn3, hqn hn3, Measure.map_apply measurable_from_top hE]
  rfl

/-- Statement (§6.5.1 [`sec:interface-rooting`]).
For the same admissible family and compact slope set as the marked input,
the eventual diagonal sector law at the *limiting* slope has the cylinders
of the physical image. The prescribed sector limit supplies the selected
planar law and includes every admissible winding. -/
def InterfaceRgSectorTransferStatement (families : InterfaceWitnessRgFamilies) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K)
    (hbase : InterfaceWitnessRgBaseFamily U K (families U K hK)),
    let F := families U K hK
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (hβ : β ∈ F.betaRange)
      (θ₁ θ₂ : ℝ) (hθ : (θ₁, θ₂) ∈ K) (L : StationaryErgodicLozengeLaw),
      HmsosMixingLozengeLaw L →
      CoefficientRgPrescribedSectorLocalLimit F hβ θ₁ θ₂ (hbase.slopes hθ) L →
      InterfaceSectorOrientationConvergence U β θ₁ θ₂ L

end TiltedIsing.Impl.Transfer
