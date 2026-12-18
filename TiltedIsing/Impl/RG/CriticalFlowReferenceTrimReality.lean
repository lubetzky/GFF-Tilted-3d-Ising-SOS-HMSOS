-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
public import TiltedIsing.Impl.RG.CriticalFlowReferenceSymmetry
import TiltedIsing.Impl.RG.InfraredCutoffReality
import Mathlib.Tactic

/-! # Reality of the sampled reference history

§5.4.2 [`sec:critical-flow`], after Remark 5.24 [`rem:cutoff-ward`]. The sampler is real. Exchanging the two
Fermi labels conjugates the restored translation character and
commutes with the ordered Taylor remainders and exterior projection.
-/

public section
open Classical MeasureTheory
open scoped ComplexConjugate BigOperators
namespace TiltedIsing.Impl.RG

private theorem exchange_derivative (l : JetLeg) : (criticalJetLegExchange l).2 = l.2 := rfl

private theorem exchange_flavor_injective : Function.Injective criticalFermiExchange := by
  have h : Function.Involutive criticalFermiExchange := by
    intro a
    fin_cases a <;> decide
  exact h.injective

private theorem irrelevantWord_exchange {n : ℕ} (a : Fin n → JetLeg) :
    jetIrrelevantWord (criticalJetLegExchange ∘ a) ↔ jetIrrelevantWord a := by
  simp only [jetIrrelevantWord, jetCrossQuadratic, jetWordOrder, Function.comp_apply,
    exchange_derivative, criticalJetLegExchange_flavor, exchange_flavor_injective.eq_iff]

private theorem balanced_exchange {n : ℕ} (a : Fin n → JetLeg) :
    InfraredBalancedLabels (fun i => (criticalJetLegExchange (a i)).1) ↔
      InfraredBalancedLabels (fun i => (a i).1) := by
  simp only [InfraredBalancedLabels, criticalJetLegExchange_color]

private theorem referenceWordMomentum_exchange
    (D : AdaptedInfraredCutoffData) {n : ℕ} (a : Fin n → JetLeg) :
    jetWordMomentum D.shell.p (criticalJetLegExchange ∘ a) = -jetWordMomentum D.shell.p a := by
  have h (w : Fin 2) : D.shell.p (criticalFermiExchange w) = -D.shell.p w := by
    fin_cases w
    · change D.shell.p 1 = _
      exact D.opposite_zeros
    · change D.shell.p 0 = -D.shell.p 1
      rw [D.opposite_zeros, neg_neg]
  unfold jetWordMomentum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, infraredSignedMomentum, criticalJetLegExchange_color,
    criticalJetLegExchange_flavor, h]
  split_ifs <;> simp

private theorem relative_physicalReal (D : AdaptedInfraredCutoffData)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (hf : ∀ n a x, f n (criticalJetLegExchange ∘ a) x = conj (f n a x)) :
    (JetKernel.ofRelative D.shell.p f).PhysicalReal := by
  have hrestore (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      jetRestoreRelative D.shell.p f n (criticalJetLegExchange ∘ a) x =
        conj (jetRestoreRelative D.shell.p f n a x) := by
    cases n with
    | zero => simp [jetRestoreRelative]
    | succ n =>
      simp only [jetRestoreRelative, Function.comp_apply, balanced_exchange]
      split_ifs
      · rw [hf n a, referenceWordMomentum_exchange, map_mul]
        congr 1
        simp [renormalizedLatticeCharacter, sourceMomentumDot, ← Complex.exp_conj,
          Complex.conj_I, map_mul] <;> ring
      · simp
  intro n a x
  change jetAntisymmetrize (jetRestoreRelative D.shell.p f) n (criticalJetLegExchange ∘ a) x =
    conj (jetAntisymmetrize (jetRestoreRelative D.shell.p f) n a x)
  unfold jetAntisymmetrize
  simp only [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [Function.comp_assoc, hrestore, map_intCast]

private theorem f54_taylorSampling_real (D : AdaptedInfraredCutoffData)
    (k r : ℕ) (z y : ℤ × ℤ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    conj (jetTaylorSampling D.shell k r z y) = jetTaylorSampling D.shell k r z y := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have h (x : ℝ × ℝ) :
      conj (JetSamplingKernel.kernel D.shell k x) = JetSamplingKernel.kernel D.shell k x := by
    change conj (shellInverseFourierInterpolation (jetCircularSamplingCutoff _) x) =
      shellInverseFourierInterpolation (jetCircularSamplingCutoff _) x
    apply firstIntegrationInverse_real
    intro q
    simp [jetCircularSamplingCutoff, smul_neg, infraredExternalCutoffProfile_even]
  simp only [jetTaylorSampling, intervalIntegral, map_sub, ← integral_conj, RCLike.conj_smul, h]

private theorem taylorMonomial_real (z : ℤ × ℤ) (m : JetMultiIndex) :
    conj (jetTaylorMonomial z m) = jetTaylorMonomial z m := by
  simp [jetTaylorMonomial, map_prod, map_div₀]

private theorem conjugate_ite (P : Prop) [Decidable P] (x y : ℂ) :
    conj (if P then x else y) = if P then conj x else conj y := by
  split_ifs <;> rfl

private theorem wordOrder_exchange {n : ℕ} (a : Fin n → JetLeg) :
    jetWordOrder (criticalJetLegExchange ∘ a) = jetWordOrder a := by
  simp only [jetWordOrder, Function.comp_apply, exchange_derivative]

/-- The actual trimming map preserves coefficientwise reality on the
paired dispersion. This includes the carry and both Taylor remainders. -/
theorem JetKernel.PhysicalReal.trim_f54
    (D : AdaptedInfraredCutoffData) {K : JetKernel D.shell.p} (hK : K.PhysicalReal) (k : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (K.trim D.shell k).PhysicalReal := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hq (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
      K.quadraticTrimCoefficient D.shell k (criticalJetLegExchange ∘ a) y =
      conj (K.quadraticTrimCoefficient D.shell k a y) := by
    simp only [JetKernel.quadraticTrimCoefficient, map_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro m _
    rw [conjugate_ite]
    refine ite_congr rfl (fun _ => ?_) (fun _ => (map_zero _).symm)
    rw [Complex.conj_tsum]
    apply tsum_congr
    intro z
    rw [map_mul, map_mul, map_mul, map_natCast, taylorMonomial_real, f54_taylorSampling_real D]
    exact congrArg (fun x => x * jetTaylorMonomial z m * (m.order.factorial : ℂ) *
      jetTaylorSampling D.shell k m.order z y) (hK 2 (fun i => ((a i).1, b i)) ![0, z])
  have h4 (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
      K.quarticTrimCoefficient D.shell k (criticalJetLegExchange ∘ a) x =
      conj (K.quarticTrimCoefficient D.shell k a x) := by
    simp only [JetKernel.quarticTrimCoefficient, map_sum, Function.comp_apply, exchange_derivative]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro e _
    split_ifs
    · rw [Complex.conj_tsum]
      apply tsum_congr
      intro z
      split_ifs
      · rw [map_mul, map_mul, taylorMonomial_real, f54_taylorSampling_real D]
        exact congrArg (fun c => c * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
          jetTaylorSampling D.shell k 1 (z.val j.succ) (x j.succ))
          (hK 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val)
      · simp
    · simp
  have hrel (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
      K.trimRelativeCoefficients D.shell k n (criticalJetLegExchange ∘ a) x =
      conj (K.trimRelativeCoefficients D.shell k n a x) := by
    rcases n with _ | _ | _ | _ | n <;>
      simp only [JetKernel.trimRelativeCoefficients, irrelevantWord_exchange,
        wordOrder_exchange, hq, h4, conjugate_ite, map_zero]
  have hR := relative_physicalReal D (K.trimRelativeCoefficients D.shell k) hrel
  intro n a x
  simp only [JetKernel.trim, JetKernel.add, map_add, hR n a x]
  congr 1
  simp only [JetKernel.retainIrrelevant, irrelevantWord_exchange]
  split_ifs <;> simp [hK n a x]

/-- The actual canonical reference output preserves the reality
relations at every admissible causal prefix. In particular the
quartic readout before its division by the real ratio is real. -/
theorem criticalCanonicalReferenceUnrescaled_localReadout_real
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (j : ℕ) :
    CriticalLocalCoefficientsReal ((criticalCanonicalReferenceUnrescaled D l z j).localReadout
      (infraredScale D.shell (j + 1))) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let d := criticalHalfCutoff D
  let initial := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
  let g := criticalCausalShells d initial z (criticalCumulativeNormalization z) true
  let G := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)
  let H := criticalCanonicalReadoutHistory l z j
  let V := JetKernel.zero D.shell.p
  have hi : ∀ w q, initial (criticalFermiExchange w) (-q) = conj (initial w q) :=
    criticalMatchingShell_reflect d (adaptedInfraredCutoff D 0) (adaptedInfraredCutoff_even D 0) true
  have hg := criticalCausalShells_reflect d initial hi z (criticalCumulativeNormalization z) true
  have hstep (k : ℕ) {U : JetKernel D.shell.p} (hU : U.PhysicalReal) :
      (G.integration k U).PhysicalReal :=
    sourceRGGaussianStep_physicalReal_of_reflect D k g (hg k) U hU
  have hloc (k : ℕ) : CriticalLocalCoefficientsReal (H.localCoefficients k) :=
    ⟨fun _ => by simp [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory],
      fun _ _ => by simp [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory],
      Complex.conj_ofReal _⟩
  have hζ (k : ℕ) : ∃ r : ℝ, H.normalization k = (r : ℂ) := by
    by_cases hk : k < j
    · exact ⟨1 + z (k + 1), by simp [H, criticalCanonicalReadoutHistory,
        criticalPureReferenceHistory, hk]⟩
    · exact ⟨1, by simp [H, criticalCanonicalReadoutHistory, hk]⟩
  have hzero : V.PhysicalReal := by
    intro n a x
    simp [V, JetKernel.zero]
  have hadd {U W : JetKernel D.shell.p} (hU : U.PhysicalReal) (hW : W.PhysicalReal) :
      (U.add W).PhysicalReal := by
    intro n a x
    simp only [JetKernel.add, hU n a x, hW n a x, map_add]
  have hI (k : ℕ) : (G.irrelevantFlow D.shell H V k).PhysicalReal := by
    induction k with
    | zero => exact hzero.trim_f54 D 0
    | succ k ih =>
      have hlocal := JetKernel.localize_physicalReal D.shell.p (infraredScale D.shell k)
        (H.localCoefficients k) (hloc k)
      obtain ⟨r, hr⟩ := hζ k
      rw [JetKernelIntegration.irrelevantFlow, hr]
      exact ((hstep k (hadd hlocal ih)).normalize r).trim_f54 D (k + 1)
  have hlocal := JetKernel.localize_physicalReal D.shell.p (infraredScale D.shell j)
    (H.localCoefficients j) (hloc j)
  exact (hstep j (hadd hlocal (hI j))).localReadout _

end TiltedIsing.Impl.RG
