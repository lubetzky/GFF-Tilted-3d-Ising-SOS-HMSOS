-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceLocalInputs
public import TiltedIsing.Impl.RG.ReferencePlanarSampledPhase

/-! # The S5 quasi-momentum endpoint and the Fermi gauge -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable (D : AdaptedInfraredCutoffData)
  (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)

private theorem s5_zeroFermiMomentum {n : ℕ} (a : Fin n → JetLeg) :
    jetWordMomentum 0 a = 0 := by
  simp [jetWordMomentum, infraredSignedMomentum]

/-- In a neutral word the restored S5 endpoint is the signed exterior projection
of the planar sample. The carrier still uses the physical Fermi points. -/
theorem o4PretrimEndpoint_value_eq_projected_of_neutral
    (n : ℕ) (a : Fin (n+1) → JetLeg) (x : Fin (n+1) → ℤ × ℤ)
    (h : 2 ≤ n+1 ∧ Even (n+1) ∧ InfraredBalancedLabels (fun i => (a i).1))
    (hcharge : jetWordMomentum D.shell.p a = 0) :
    (o4PretrimEndpoint D ν).value (n+1) a x =
      referencePlanar_projectedSampledAmplitude
        ((jetF54SamplingKernel D).kernel D.shell 0) (referencePlanar_endpointMarks ν) n a x := by
  let k := (jetF54SamplingKernel D).kernel D.shell 0
  let μ := referencePlanar_endpointMarks ν
  let f := referencePlanar_markRelative 0 k μ
  have hrestore (π : Equiv.Perm (Fin (n+1))) :
      jetRestoreRelative D.shell.p f (n+1) (a ∘ π) (x ∘ π) =
        jetRestoreRelative 0 f (n+1) (a ∘ π) (x ∘ π) := by
    simp only [jetRestoreRelative, jetWordMomentum_comp, hcharge, s5_zeroFermiMomentum]
  calc
    _ = (referencePlanar_sampledKernel 0 k μ).value (n+1) a x := by
      have he : o4PretrimEndpoint D ν = JetKernel.ofRelative D.shell.p f := by
        simp only [o4PretrimEndpoint, f, k, μ]
      rw [he]
      simp only [referencePlanar_sampledKernel, JetKernel.ofRelative, JetKernel.ofOrdered,
        jetAntisymmetrize, hrestore, f]
    _ = _ := by
      rw [referencePlanar_sampledKernel_phaseFactorization 0 k μ n a x h]
      simp [referencePlanar_legMomentum, infraredSignedMomentum,
        renormalizedLatticeCharacter, sourceMomentumDot, k, μ]

/-- Exact pre-trim gauge conversion of a neutral word. On the right the leg
characters are the ones used in the periodization. -/
theorem o4PretrimEndpoint_phaseBridge_of_neutral
    (n : ℕ) (a : Fin (n+1) → JetLeg) (x : Fin (n+1) → ℤ × ℤ)
    (h : 2 ≤ n+1 ∧ Even (n+1) ∧ InfraredBalancedLabels (fun i => (a i).1))
    (hcharge : jetWordMomentum D.shell.p a = 0) :
    (referencePlanar_sampledKernel D.shell.p
      ((jetF54SamplingKernel D).kernel D.shell 0) (referencePlanar_endpointMarks ν)).value
        (n+1) a x =
      (o4PretrimEndpoint D ν).value (n+1) a x *
        ∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum D.shell.p (a i).1) (x i) := by
  rw [referencePlanar_sampledKernel_phaseFactorization _ _ _ _ _ _ h,
    o4PretrimEndpoint_value_eq_projected_of_neutral D ν n a x h hcharge]

end TiltedIsing.Impl.RG
