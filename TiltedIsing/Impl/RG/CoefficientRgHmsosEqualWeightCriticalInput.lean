-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightSlopeIndex
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightEndpoint
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensationReality
import Mathlib.Tactic

/-! # Reality of the actual endpoint for the moving critical recursion -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Dimers Filter
open scoped ComplexConjugate

/-- Exchanging Fermi flavors preserves the ordered site coefficient and
conjugates its phase. Thus the entire initial jet kernel has the reality
needed by the causal critical recursion (the proof of Lemma 5.27 [`lem:moving-first-integration`]; Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem movingFirstStep_physicalReal_of_signedCoefficients
    [LinearOrder FieldOccurrence] (W : RenormalizedQuasiparticleInteraction)
    (K : Finset FieldOccurrence → ℂ)
    (hW : ∀ n α x, W.lattice.coefficient n α x =
      initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => -x i)))
    (hK : ∀ S, conj (K S) = K S) (hp : W.fermiPoint 1 = -W.fermiPoint 0) :
    W.toJetKernel.PhysicalReal := by
  intro n a x
  simp only [RenormalizedQuasiparticleInteraction.toJetKernel, Function.comp_apply]
  change (if 2 ≤ n ∧ ∀ i, (a i).2 = JetMultiIndex.zero then
      W.kernel n (fun i => (criticalJetLegExchange (a i)).1) x else 0) =
    conj (if 2 ≤ n ∧ ∀ i, (a i).2 = JetMultiIndex.zero then
      W.kernel n (fun i => (a i).1) x else 0)
  split_ifs
  · let α : Fin n → Fin 4 := fun i => (a i).1
    let α' : Fin n → Fin 4 := fun i => (criticalJetLegExchange (a i)).1
    change W.kernel n α' x = conj (W.kernel n α x)
    have hsite : initialEndpoint_originalTuple α' (fun i => -x i) =
        initialEndpoint_originalTuple α (fun i => -x i) := by
      funext i
      apply Prod.ext
      · apply Fin.ext
        exact criticalJetLegExchange_color (a i)
      · rfl
    have hcoef : conj (W.lattice.coefficient n α x) = W.lattice.coefficient n α x := by
      rw [hW]
      let v := initialEndpoint_originalTuple α (fun i => -x i)
      change conj (initialEndpoint_orderedSupport K v) = initialEndpoint_orderedSupport K v
      by_cases hv : Function.Injective v
      · obtain ⟨τ, hτ⟩ := initialEndpoint_orderingSign_isSign v hv
        rw [initialEndpoint_orderedSupport, map_mul, hK, hτ, map_intCast]
      · rw [initialEndpoint_orderedSupport_repeated K v hv, map_zero]
    have hpoints (ω : Fin 2) :
        W.fermiPoint (criticalFermiExchange ω) = -W.fermiPoint ω := by
      fin_cases ω
      · exact hp
      · change W.fermiPoint 0 = -W.fermiPoint 1
        rw [hp, neg_neg]
    have hmomentum i :
        infraredSignedMomentum (α' i) (W.fermiPoint (infraredLabelFlavor (α' i))) =
          -infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i))) := by
      unfold infraredSignedMomentum
      simp only [α', α, criticalJetLegExchange_color, criticalJetLegExchange_flavor, hpoints]
      split <;> simp
    rw [RenormalizedQuasiparticleInteraction.kernel, RenormalizedQuasiparticleInteraction.kernel,
      map_mul, hcoef]
    have hsame : W.lattice.coefficient n α' x = W.lattice.coefficient n α x := by
      rw [hW, hW, hsite]
    rw [hsame]
    congr 1
    unfold infraredFermiPhase
    rw [← Complex.exp_conj]
    have hphase : (∑ i, sourceMomentumDot
        (infraredSignedMomentum (α' i) (W.fermiPoint (infraredLabelFlavor (α' i))))
        (rgIntegerDisplacement (x i))) =
      -(∑ i, sourceMomentumDot
        (infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i))))
        (rgIntegerDisplacement (x i))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hmomentum i]
      simp only [sourceMomentumDot, Prod.fst_neg, Prod.snd_neg]
      ring
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, hphase]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]
  · simp

/-- With the lattice lift, the quartic readout is the signed anchored
sum with negated phase arguments. Reflecting the summation positions pairs
that phase with the original signed coefficient (Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem movingFirstStep_quarticReadout_eq_of_reflectedLattice
    [LinearOrder FieldOccurrence] (W : RenormalizedQuasiparticleInteraction)
    (K : Finset FieldOccurrence → ℂ)
    (hW : ∀ n α x, W.lattice.coefficient n α x =
      initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => -x i))) :
    W.toJetKernel.symbol 3 id 0 =
      ∑' x : RGAnchoredPositionTuple 3,
        initialEndpoint_fermiKernel K (fun ω => -W.fermiPoint ω) 4 rgLocalQuarticLabels x.val := by
  rw [W.toJetKernel_symbol 3 (by decide)]
  change rgOrderedKernelFourier W.lattice 3 rgLocalQuarticLabels
      (infraredPhysicalMomenta W.fermiPoint rgLocalQuarticLabels 0) = _
  let f (x : RGAnchoredPositionTuple 3) :=
    initialEndpoint_fermiKernel K (fun ω => -W.fermiPoint ω) 4 rgLocalQuarticLabels x.val
  change _ = ∑' x, f x
  rw [← (movingFirstStepReflectAnchored 3).tsum_eq f]
  unfold rgOrderedKernelFourier
  apply tsum_congr
  intro x
  rw [hW]
  change _ = initialEndpoint_orderedSupport K _ * infraredFermiPhase
    (fun ω => -W.fermiPoint ω) rgLocalQuarticLabels (fun i => -x.val i)
  congr 1
  unfold rgOrderedKernelFourierPhase infraredFermiPhase
  congr 3
  funext i
  by_cases h : (rgLocalQuarticLabels i).val % 2 = 0 <;>
    simp [sourceMomentumDot, infraredPhysicalMomenta, infraredSignedMomentum, h, rgIntegerDisplacement]

/-- The real first-step kernel has a real localized remainder, as required
by the moving tuned-data equation (Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem JetKernel.PhysicalReal.sourceRGRemainder
    {p : Fin 2 → ℝ × ℝ} {U : JetKernel p} (hU : U.PhysicalReal) (s : ℝ) :
    (sourceRGRemainder s U).PhysicalReal := by
  let L := JetKernel.localize p s (U.localReadout s)
  have hloc : L.PhysicalReal :=
    JetKernel.localize_physicalReal p s (U.localReadout s) (hU.localReadout s)
  intro n α x
  change U.value n (criticalJetLegExchange ∘ α) x + (-1 : ℂ) *
    L.value n (criticalJetLegExchange ∘ α) x =
      conj (U.value n α x + (-1 : ℂ) * L.value n α x)
  rw [hU n α x, hloc n α x]
  simp only [map_add, map_mul, map_neg, map_one]

/-- At equal weights, the actual signed first integration and its
localized remainder are real on the entire selected chart at every large
temperature. Their reality holds in the chart and norm of the existing
endpoint estimate (Lemma 5.27 [`lem:moving-first-integration`]; Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem hmsosEqualWeight_criticalRemainder_real_of_externalInputs
    [LinearOrder FieldOccurrence] (ε : ConditionalRGDegreeParameter)
    (A : HmsosEqualWeightMovingSourceClass (4 / ε.val))
    (D : DressedSourceParameter A.s.val A.b → AdaptedInfraredCutoffData)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ hmsosEqualWeightSlopeSlice.betaRange)
        (hξ : (1, 1) ∈ hmsosEqualWeightSlopeSlice.parameterRange)
        (Q : RGCoefficientSplitCertificate hmsosEqualWeightSlopeSlice β hβ (1, 1) hξ)
        (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (y : DressedSourceParameter A.s.val A.b) (a r : {u : ℝ // 0 < u})
        (hp : ∀ ω ω', ω ≠ ω' →
          2 * r.val < momentumTorusDistance ((D y).shell.p ω) ((D y).shell.p ω')),
      let c : {u : ℝ // 0 < u} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
      ∀ hK : anchoredKernelNorm (movingFirstStepSignedKernel Q A.data L T 1 sites y)
          a c ≠ ⊤,
        let W := movingFirstStepPhysicalInteraction Q L T A.data y sites a c r
          (D y).shell.p hp hK
        W.toJetKernel.PhysicalReal ∧
          (sourceRGRemainder (infraredScale (criticalHalfCutoff (D y)).shell 0)
            W.toJetKernel).PhysicalReal := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hdata⟩ :=
    hmsosEqualWeight_signedEndpoint_of_externalInputs ε A hexistence hparity
  refine hdata.mono ?_
  intro β hβdata hβ hξ Q L T sites y a r hp c hK W
  obtain ⟨_, _, _, hreal⟩ := hβdata hβ (hmsosEqualWeight_unitSplit Q) L T sites
  have hW : W.toJetKernel.PhysicalReal :=
    movingFirstStep_physicalReal_of_signedCoefficients W
      (movingFirstStepSignedKernel Q A.data L T 1 sites y) (fun _ _ _ => rfl)
      (hreal y) (D y).opposite_zeros
  exact ⟨hW, hW.sourceRGRemainder _⟩

/-! ## Statement

At every large temperature, `Q` splits the actual physical HMSOS
coefficients. `W` is the signed first integration from that split with
the opposite Fermi points of the chosen chart. `PhysicalReal` holds
coefficientwise, including the unanchored phase. The half-chart
remainder retains reality after subtracting localization. The existing
endpoint estimate can use its original reserve, prefactor and rate.
-/

end TiltedIsing.Impl.RG
