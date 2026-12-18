-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUntrimmedReceivingCanonical
import TiltedIsing.Impl.Reference.W4SectorOneCalibrationProof
import TiltedIsing.Impl.RG.JetKernelClassOperations
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open TiltedIsing.Impl.Reference.Packet7R1

/-- Equality of the pairing at the receiving shell suffices to transport
each marked term and its signed carry to the sampled field order. -/
private theorem signedMarkedStep_eq_of_pairing
    {p : Fin 2 → ℝ × ℝ} [JetSamplingKernel]
    (q q' : ℕ → JetKernelOneStepPairingData p) (j : ℕ) (hPair : q j = q' j)
    (O J : JetKernel p) :
    (J.smul (-1)).add
        (JetKernel.tsum (markedTerm (jetKernelCanonicalIntegration q) j O (J.smul (-1)))) =
      (J.add (JetKernel.tsum (markedTerm (jetKernelCanonicalIntegration q') j O J))).smul (-1) := by
  rw [← packet7W4_add_smul, ← packet7W4_tsum_smul]
  congr 1
  apply congrArg JetKernel.tsum
  funext a
  rw [packet7W4_markedTerm_smul]
  rcases a with a | ⟨t, a, i⟩
  · simp only [markedTerm, jetKernelCanonicalIntegration, hPair]
  · simp only [markedTerm, jetKernelCanonicalIntegration, hPair]

/-- The sampled normalized untrimmed marginal reads the signed native
canonical step at every positive even degree. The two pairings need agree
only at this shell. -/
theorem shortLag_untrimmedSymbol_eq_signedCanonical_of_marginals
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ s c₁ cΓ)
    (hκ : 0 < κ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (J O K : JetKernel D.p) (hJ : J.FiniteAt κ ρ s)
    (hOrd : X.sourcePrepared j [] = O.value) (hO : O.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (O.normAt κ ρ s).toReal ≤ 1/2)
    (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared j))
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖)
    (hPair : ∀ l m, (X.paired j).value l m ≠ 0 →
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    (hPrep : ∀ w n (a : Fin n → JetLeg) x,
      (∑ i, referenceFlavorCharge (a i).1) ≠ 0 → X.sourcePrepared j w n a x = 0)
    (hJM : ∀ n a x, HasSum (fun t : Pt => X.sourcePrepared j [(selectedPatchFourierCoord t,e)]
      n a x) ((J.smul (-1)).value n a x))
    (hKM : ∀ n a x, HasSum (fun t : Pt => sourceRGRawNormalize (1 + (X.history (j+1)).2)
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n a x)
      (K.value n a x))
    (q : ℕ → JetKernelOneStepPairingData D.p) (hq : X.paired j = q j)
    (k : ℕ) (α : Fin (2*k+2) → Fin 4) (u : Fin (2*k+2) → ℝ × ℝ) :
    let ζ := 1 + (X.history (j+1)).2
    let N := J.add (JetKernel.tsum (markedTerm (jetKernelCanonicalIntegration q) j O J))
    K.symbol (2*k+1) α u = ((N.smul (-1)).normalize ζ).symbol (2*k+1) α u := by
  intro ζ N
  rw [JetKernel.symbol_normalize, show (2*k+1+1)/2 = k+1 by omega]
  rw [X.zeroTransfer_untrimmed_symbol_eq_canonical_of_discMass j e G hκ hs hρ hReserve
    (J.smul (-1)) O K (hJ.smul (-1)) hOrd hO hSmall hCov hDisc hPair hPrep hJM hKM k α u]
  rw [signedMarkedStep_eq_of_pairing X.paired q j hq O J]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
