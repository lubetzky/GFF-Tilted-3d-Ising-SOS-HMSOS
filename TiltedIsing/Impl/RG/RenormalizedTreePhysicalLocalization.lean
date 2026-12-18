-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalFourier
public import TiltedIsing.Impl.RG.InfraredLocalizationNode
import Mathlib.Tactic

/-!
# Local jets of physical quasi-particle interactions

§5.4.1 [`sec:infrared-scales`]. At zero quasi-particle momentum, the local coefficient
retains precisely the reciprocal total Fermi-momentum sectors. This
restriction is derived by translation averaging in PhysicalFourier.
The resulting auxiliary position kernel is translation invariant and
alternating, so the ordered localization API applies to it. It represents
local jets, not the entire interaction away from the local point.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Reciprocal physical momenta give the trivial translation character. -/
theorem infraredReciprocal_character_eq_one {k : ℝ × ℝ}
    (hk : InfraredReciprocalMomentum k) (a : ℤ × ℤ) :
    Complex.exp (Complex.I * (sourceMomentumDot k (rgIntegerDisplacement a) : ℂ)) = 1 := by
  obtain ⟨m, n, rfl⟩ := hk
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨m * a.1 + n * a.2, ?_⟩
  simp only [sourceMomentumDot, rgIntegerDisplacement]
  push_cast
  ring

/-- Reordering occurrences preserves total Fermi momentum. -/
theorem infraredFermiMomentum_reindex {n : ℕ} (p : Fin 2 → ℝ × ℝ)
    (α : Fin n → Fin 4) (σ : Equiv.Perm (Fin n)) :
    (∑ i, infraredSignedMomentum (α (σ i)) (p (infraredLabelFlavor (α (σ i))))) =
      ∑ i, infraredSignedMomentum (α i) (p (infraredLabelFlavor (α i))) :=
  Equiv.sum_comp σ (fun i => infraredSignedMomentum (α i)
    (p (infraredLabelFlavor (α i))))

/-- Reordering both positions and labels preserves the actual Fermi phase. -/
theorem infraredFermiPhase_reindex {n : ℕ} (p : Fin 2 → ℝ × ℝ)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) (σ : Equiv.Perm (Fin n)) :
    infraredFermiPhase p (fun i => α (σ i)) (fun i => x (σ i)) =
      infraredFermiPhase p α x := by
  unfold infraredFermiPhase
  apply congrArg (fun z : ℂ => Complex.exp (Complex.I * z))
  exact Equiv.sum_comp σ (fun i => (sourceMomentumDot
    (infraredSignedMomentum (α i) (p (infraredLabelFlavor (α i))))
    (rgIntegerDisplacement (x i)) : ℂ))

/-- Auxiliary kernel representing the zero-quasi-momentum local sectors.
The reciprocal selector is the proved translation-average selector; it
is not an assumption that flavors are conserved. Nonresonant sectors
remain present in the full physical interaction away from zero.
§5.4.1 [`sec:infrared-scales`]. -/
@[expose] noncomputable def RenormalizedQuasiparticleInteraction.localResonantKernel
    (W : RenormalizedQuasiparticleInteraction) : RGTranslationInvariantOrderedKernel where
  coefficient n α x :=
    if InfraredReciprocalMomentum
      (∑ i, infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i))))
    then W.kernel n α x else 0
  translation_invariant n α x a := by
    split_ifs with h
    · rw [W.kernel_translate, infraredReciprocal_character_eq_one h, mul_one]
    · rfl
  alternating n i j hij α x := by
    rw [infraredFermiMomentum_reindex]
    split_ifs
    · rw [RenormalizedQuasiparticleInteraction.kernel,
        infraredFermiPhase_reindex, W.lattice.alternating n i j hij]
      simp only [kernel, neg_mul]
    · simp
  moment_summable k α r := by
    split_ifs
    · exact W.kernel_moment_summable k α r
    · simp

/-- The auxiliary local kernel has exactly the physical zero-momentum
coefficient of the original W. Thus the local projection is attached to
the interaction itself, rather than to an unrelated invariant scalar. -/
theorem RenormalizedQuasiparticleInteraction.localResonantKernel_value_eq
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) :
    rgOrderedKernelFourier W.localResonantKernel k α (fun _ => 0) =
      W.physicalFourier k α (fun _ => 0) := by
  have hphase (x : RGAnchoredPositionTuple k) :
      infraredFermiPhase W.fermiPoint α x.1 =
        rgOrderedKernelFourierPhase (infraredPhysicalMomenta W.fermiPoint α (fun _ => 0)) x := by
    simp only [infraredFermiPhase, rgOrderedKernelFourierPhase,
      infraredPhysicalMomenta, add_zero, rgIntegerDisplacement]
  have hzero (x : RGAnchoredPositionTuple k) :
      rgOrderedKernelFourierPhase (fun _ : Fin (k + 1) => (0 : ℝ × ℝ)) x = 1 := by
    simp [rgOrderedKernelFourierPhase, sourceMomentumDot]
  unfold physicalFourier infraredTranslationProjection
  simp only [infraredPhysicalMomenta, add_zero]
  split_ifs with h
  · simp only [rgOrderedKernelFourier, localResonantKernel, if_pos h, kernel, hzero, mul_one]
    apply tsum_congr
    intro x
    rw [hphase]
  · simp only [rgOrderedKernelFourier, localResonantKernel, if_neg h, zero_mul, tsum_zero]

/-- Every physical cross-flavor quadratic has zero local resonant
position coefficient. This is derived from separation and momentum
conservation, for every lattice W in the class. -/
theorem RenormalizedQuasiparticleInteraction.localResonantKernel_crossFlavor
    (W : RenormalizedQuasiparticleInteraction) (α : Fin 2 → Fin 4)
    (hb : InfraredBalancedLabels α)
    (hne : infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1))
    (x : Fin 2 → ℤ × ℤ) :
    W.localResonantKernel.coefficient 2 α x = 0 := by
  have hk : ¬ InfraredReciprocalMomentum
      (∑ i, infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i)))) := by
    intro hc
    have hcons : InfraredReciprocalMomentum
        (∑ i, infraredPhysicalMomenta W.fermiPoint α (fun _ => 0) i) := by
      simpa only [infraredPhysicalMomenta, add_zero] using hc
    have hq : ∀ i : Fin 2, momentumNorm ((fun _ => (0 : ℝ × ℝ)) i) ≤ W.radius := by
      intro i
      simpa [momentumNorm] using W.radius_pos.le
    exact hne ((⟨fun _ => 0, hq, hcons⟩ : RenormalizedPhysicalMomenta W α).quadratic_sameFlavor hb)
  simp only [localResonantKernel, if_neg hk]

/-- The constant and linear jets of every cross-flavor balanced quadratic
are zero for the physically derived local kernel (§5.4.1 [`sec:infrared-scales`]). -/
theorem RenormalizedQuasiparticleInteraction.localResonantKernel_crossFlavor_jet
    (W : RenormalizedQuasiparticleInteraction) (α : Fin 2 → Fin 4)
    (hb : InfraredBalancedLabels α)
    (hne : infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1)) :
    (rgOrderedKernelFermiJet W.localResonantKernel 1 α).value = 0 ∧
      ∀ i axis, (rgOrderedKernelFermiJet W.localResonantKernel 1 α).firstDerivative i axis = 0 := by
  simp [rgOrderedKernelFermiJet, rgOrderedKernelFourier,
    rgOrderedKernelFirstMoment, W.localResonantKernel_crossFlavor α hb hne]

/-- The local relevant and marginal interaction of a physical W. The
auxiliary kernel only extracts its local jets; the full nonlocal Fourier
interaction is `W.physicalFourier`. -/
@[expose] noncomputable def infraredPhysicalLocalPart
    (W : RenormalizedQuasiparticleInteraction) (q : Fin 2 → Fin 2 → ℝ × ℝ) :
    Grassmann.Algebra 2 := infraredOrderedLocalizedInteraction W.localResonantKernel q

/-- Physical-class local-form classification (§5.4.1 [`sec:infrared-scales`]). Unlike the old
canonical assembly identity alone, this statement also excludes every
balanced cross-flavor quadratic of the SAME W by a derived zero-jet
statement. All quartic orders are covered by the exterior classification,
including repeated flavors, with no arithmetic nonresonance premise.
This helper does not assert the physical remainder estimates. -/
theorem infraredPhysicalLocalization_localForm
    (W : RenormalizedQuasiparticleInteraction) :
    (∀ (α : Fin 2 → Fin 4), InfraredBalancedLabels α →
      infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1) →
      (rgOrderedKernelFermiJet W.localResonantKernel 1 α).value = 0 ∧
        ∀ i axis, (rgOrderedKernelFermiJet W.localResonantKernel 1 α).firstDerivative i axis = 0) ∧
    (∀ α : Fin 4 → Fin 4, ∃ c : ℂ, infraredLocalWord α =
      c • (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)) ∧
    (∀ q : Fin 2 → Fin 2 → ℝ × ℝ,
      infraredPhysicalLocalPart W q =
        (∑ ω : Fin 2,
          ((rgOrderedKernelQuadraticLocalJet W.localResonantKernel ω).1 +
            ((q ω 1).1 : ℂ) * (rgOrderedKernelQuadraticLocalJet W.localResonantKernel ω).2 0 +
            ((q ω 1).2 : ℂ) * (rgOrderedKernelQuadraticLocalJet W.localResonantKernel ω).2 1) •
              Grassmann.pair ω ω) +
        rgOrderedKernelQuarticLocalValue W.localResonantKernel •
          (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)) :=
  ⟨W.localResonantKernel_crossFlavor_jet, infraredLocalWord_quartic_unique,
    infraredOrderedLocalizedInteraction_eq W.localResonantKernel⟩

end TiltedIsing.Impl.RG
