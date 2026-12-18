-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackSeed
import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import Mathlib.Tactic

/-! # The local quartic seed on the prepared ordinary label set -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- At depth zero the prescribed local quartic occupies its ordered
colour on the first interaction order of the actual seed label set. -/
@[expose] def nativePositionPureQuarticSeedLabel : NativeCenteredZeroIndex :=
  .inl ⟨⟨4, by decide⟩, 0, nativePositionLocalQuarticColors⟩

/-- The pure history begins with the prescribed quartic contact on the
same labels as the prepared ordinary UV seed. -/
@[expose] noncomputable def nativePositionPlanePureQuarticSeed
    (D : AdaptedInfraredCutoffData) (g : ℂ) : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2 := by
  classical
  refine Fin.cases (motive := fun m => ∀ l : nativePositionOrdinaryTrackSeedLabels.1 m,
    VectorMeasure ((Fin (nativePositionOrdinaryTrackSeedLabels.2.degree m l) ⊕ Fin m.val) →
      ℝ × ℝ) ℂ) ?_ (fun _ l => PEmpty.elim l)
  intro l
  exact if h : l = nativePositionPureQuarticSeedLabel then by
    subst l
    exact VectorMeasure.dirac 0
      (packet7C3ComplexQuartic D 0 g / ((packet7C3Parameters D).sqrtDisc : ℂ)^2)
  else 0

/-- The local seed has the degree-four weight times the prescribed
quartic amplitude in position units. -/
theorem nativePositionPlanePureQuarticSeed_mass
    (D : AdaptedInfraredCutoffData) (g : ℂ) (κ ρ : ℝ) :
    let labels := nativePositionOrdinaryTrackSeedLabels.2
    nativeJetPlaneFamilyMass (labels.degree 0) κ ρ 1 1 (labels.directions 0)
      (nativePositionPlanePureQuarticSeed D g 0) =
        ENNReal.ofReal (ρ^4) *
          ‖packet7C3ComplexQuartic D 0 g / ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ₑ := by
  classical
  intro labels
  let price (l : NativeCenteredZeroIndex) := nativePositionPlaneLabelMass κ ρ 1
    (labels.directions 0 l) (nativePositionPlanePureQuarticSeed D g 0 l)
  change (∑' l, price l) = _
  rw [tsum_eq_single nativePositionPureQuarticSeedLabel]
  · let a := packet7C3ComplexQuartic D 0 g / ((packet7C3Parameters D).sqrtDisc : ℂ)^2
    have hMeas : Measurable
        (referencePlanar_steinerWeight κ : ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) → ℝ≥0∞) :=
      referencePlanar_steinerWeight_measurable _
    have hWeight : referencePlanar_steinerWeight κ (0 : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) = 1 := by
      unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
      change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image
        (fun _ : Fin 4 ⊕ Fin 0 => (0 : ℝ × ℝ)))) = 1
      rw [Finset.image_const Finset.univ_nonempty]
      simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton]
    simp only [price, nativePositionPlaneLabelMass, nativePositionPlanePureQuarticSeed,
      Fin.cases_zero,
      Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
    split_ifs with h
    · change ENNReal.ofReal (ρ^4) * (∫⁻ x, referencePlanar_steinerWeight κ x
        ∂(VectorMeasure.dirac (0 : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) a).variation) = _
      rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hMeas,
        smul_eq_mul, hWeight, mul_one]
    · exact (h rfl).elim
  · intro l hl
    simp only [price, nativePositionPlanePureQuarticSeed, Fin.cases_zero]
    split_ifs with h
    · exact (hl h).elim
    · simp [nativePositionPlaneLabelMass]

end TiltedIsing.Impl.Reference.Packet7R1
