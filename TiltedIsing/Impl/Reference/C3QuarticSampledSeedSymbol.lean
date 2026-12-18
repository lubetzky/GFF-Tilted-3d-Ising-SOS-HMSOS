-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed
public import TiltedIsing.Impl.RG.O4ReferenceEndpointJets
public import TiltedIsing.Impl.RG.JetKernelSymbolClasses
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import TiltedIsing.Impl.RG.ReferencePlanarPhysicalMarkBound
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import Mathlib.Tactic

/-! # Signed Fourier convention for the sampled C.3 seed -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem seedSymbolPhase_add_fermi
    {n : ℕ} (p : Fin 2 → ℝ × ℝ) (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ)
    (x : Fin n → ℤ × ℤ) :
    (∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum p (α i)) (x i)) *
        jetSymbolPhase α q x =
      jetSymbolPhase α (fun i => p (infraredLabelFlavor (α i)) + q i) x := by
  unfold jetSymbolPhase
  simp only [renormalizedLatticeCharacter, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [referencePlanar_legMomentum, infraredSignedMomentum, jetLabelSign]
  split <;> simp [sourceMomentumDot, momentumPairing] <;> push_cast <;> ring

/-- The untrimmed sampled seed includes the Fermi leg phases. The
phase-free continuum sampling symbol consequently takes shifted
momenta, even for words with zero total Fermi momentum. -/
theorem packet7C3GaugedPretrim_symbol_eq_shifted
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
    (hdegree : 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels α)
    (hcharge : jetWordMomentum G.shell.p (fun i => (α i, JetMultiIndex.zero)) = 0) :
    let N := packet7C3OrdinaryPhysicalCoefficients G ν
    let K := referencePlanar_sampledKernel G.shell.p
      (coefficientRgReferenceSampler.kernel G.shell 0) (referencePlanar_endpointMarks N)
    K.symbol n α q = (o4PretrimEndpoint G N).symbol n α
      (fun i => G.shell.p (infraredLabelFlavor (α i)) + q i) := by
  classical
  intro N K
  let q' (i : Fin (n + 1)) := G.shell.p (infraredLabelFlavor (α i)) + q i
  let B := o4PretrimEndpoint G N
  have hcharge' (m : Fin (n + 1) → JetMultiIndex) :
      jetWordMomentum G.shell.p (fun i => (α i, m i)) = 0 := hcharge
  have hvalue (m : Fin (n + 1) → JetMultiIndex) (x : RGAnchoredPositionTuple n) :
      K.value (n + 1) (fun i => (α i, m i)) x.val * jetSymbolPhase α q x.val =
        B.value (n + 1) (fun i => (α i, m i)) x.val * jetSymbolPhase α q' x.val := by
    have h := o4PretrimEndpoint_phaseBridge_of_neutral G N n (fun i => (α i, m i)) x.val
      hdegree (hcharge' m)
    dsimp only [K] at ⊢
    rw [coefficientRgReferenceSampler_kernel, h, mul_assoc, seedSymbolPhase_add_fermi]
  have hzero (m : Fin (n + 1) → JetMultiIndex) (hm : m ≠ fun _ => JetMultiIndex.zero)
      (x : RGAnchoredPositionTuple n) : B.value (n + 1) (fun i => (α i, m i)) x.val = 0 := by
    rw [show B = o4PretrimEndpoint G N from rfl,
      o4PretrimEndpoint_value_eq_projected_of_neutral G N n _ x.val hdegree (hcharge' m)]
    have hm' (π : Equiv.Perm (Fin (n + 1))) : ¬ ∀ i, m (π i) = JetMultiIndex.zero := by
      intro H
      exact hm (funext fun i => by simpa only [π.apply_symm_apply] using H (π.symm i))
    simp only [referencePlanar_projectedSampledAmplitude, ite_eq_right (hm' _), mul_zero,
      Finset.sum_const_zero]
  change K.symbol n α q = B.symbol n α q'
  unfold JetKernel.symbol
  apply Finset.sum_congr rfl
  intro m _
  change ((∑' x : RGAnchoredPositionTuple n,
    K.value (n+1) (fun i => (α i, m i)) x.val * jetSymbolPhase α q x.val) *
      jetWordMultiplier α m q) =
    (∑' x : RGAnchoredPositionTuple n,
      B.value (n+1) (fun i => (α i, m i)) x.val * jetSymbolPhase α q' x.val) *
        jetWordMultiplier α m q'
  rw [tsum_congr (hvalue m)]
  by_cases hm : m = fun _ => JetMultiIndex.zero
  · subst m
    simp only [jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one, mul_one]
  · simp only [hzero m hm, zero_mul, tsum_zero]

/-- The native seed is the normalized, trimmed quasi-momentum sample.
The carrier still uses the selected chart's physical Fermi points. -/
theorem packet7C3SampledOrdinarySeed_eq_trim_pretrimEndpoint
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ζ : ℂ) :
    let K := (o4PretrimEndpoint G (packet7C3OrdinaryPhysicalCoefficients G ν)).normalize ζ
    packet7C3SampledOrdinarySeed G ν ζ = @JetKernel.trim (jetF54SamplingKernel G) _ K G.shell 0 := by
  intro K
  simp only [packet7C3SampledOrdinarySeed, coefficientRgReferenceSampler_kernel,
    coefficientRgReferenceSampler_trim, K, o4PretrimEndpoint]

/-- The trimmed seed on a neutral retained word equals the signed
continuum endpoint in physical quasi-momentum coordinates, normalized
by the outgoing field factor and with the exact local subtraction. -/
theorem packet7C3SampledOrdinarySeed_symbol_eq_continuum_sub_of_finitePinned
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ζ : ℂ) (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = G.shell.p)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hR : W.radius ≤ jetEnlargedSamplingRadius G 0)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hdegree : Even (n + 2) ∧ InfraredBalancedLabels α)
    (hcharge : jetWordMomentum G.shell.p (fun i => (α i, JetMultiIndex.zero)) = 0)
    (hqnorm : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G 0)
    (hzero : jetQuasiMomentum α q = 0)
    (hq : JetPhysicalCarrier W.fermiPoint W.radius α q) :
    let N := packet7C3OrdinaryPhysicalCoefficients G ν
    let K := (o4PretrimEndpoint G N).normalize ζ
    (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N (n + 1) b).variation) →
    (∀ b, ∀ᵐ u ∂(referencePlanar_endpointMarks N (n + 1) b).variation, u 0 = 0) →
    K.FiniteAt κ ρ s →
    (packet7C3SampledOrdinarySeed G ν ζ).FiniteAt κ ρ s →
    (packet7C3SampledOrdinarySeed G ν ζ).symbol (n + 1) α q =
      ζ⁻¹ ^ ((n + 2) / 2) * o4ContinuumEndpointSymbol N (n + 1) α q -
        (JetKernel.localize G.shell.p (infraredScale G.shell 0)
          (K.localReadout (infraredScale G.shell 0))).symbol (n + 1) α q := by
  intro N K hfin hpin hK hSeed
  rcases W with ⟨lattice, balanced, p, r, hr, hsep⟩
  change p = G.shell.p at hp
  subst p
  have hTrim := packet7C3SampledOrdinarySeed_eq_trim_pretrimEndpoint G ν ζ
  dsimp only at hTrim
  rw [hTrim] at hSeed ⊢
  rw [criticalF54_trim_symbol_eq_sub G 0
    ⟨lattice, balanced, G.shell.p, r, hr, hsep⟩ hK hκ hρ hs hR hSeed n α q hq]
  rw [JetKernel.symbol_normalize,
    o4PretrimEndpoint_symbol_eq_of_finitePinned G N (n + 1) α
      ⟨by omega, hdegree.1, hdegree.2⟩ hcharge q hqnorm hzero hfin hpin]

end TiltedIsing.Impl.Reference
