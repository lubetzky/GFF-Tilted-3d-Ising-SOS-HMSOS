-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootTupleReadout
import TiltedIsing.Impl.RG.WardRootedCarryReadout
import all TiltedIsing.Impl.RG.WardNativeSelfContraction
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import Mathlib.Tactic

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Each mixed tuple reads as the native projected cumulant with its
two divisors on the incoming words. The Haar-restored ordinary words
can use unit input scale. -/
theorem wardTwoRootTuple_coord_masked_rescale
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    {n m : ℕ} {f src : Fin (n+2) → ℕ} (hf : ∀ l, Even (f l))
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (inputScale : Fin (n+2) → ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : u ≠ ∅) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let Q := nativeReceivingLowModeProjection c L j
    let obs := (basis _).coord u
    let V l := if l.val < 2 then U l else referenceUV_restoreCoefficient T (U l)
    let X l := rootedJetWord D L (β l) (dirs l) (V l)
    let row (K : NativePositionRetainedSubset f β) :=
      wardTwoRootSubsetCoefficient D g j L K dirs keep U inputScale
    (∑ K : NativePositionRetainedSubset f β,
      obs (Q (rootedJetWord D L K.colors (K.directions dirs) (row K)))) =
      (n.factorial : ℂ)⁻¹ * obs (Q (phiEmbed (gaussianCovarianceJointCumulant C
        (fun l => splitAlg (substitute (rescaleEven (inputScale l) (X l))))))) := by
  intro c T C Q obs V X row
  let F := centeredCumulantTest C (n := n+2) obs
  let a (l : Fin (n+2)) := inputScale l ^ (f l / 2)
  haveI (l : Fin (n+2)) : IsFiniteMeasure (V l).variation := by
    by_cases hl : l.val < 2
    · simpa only [V, hl, ite_true] using (inferInstance : IsFiniteMeasure (U l).variation)
    · simpa only [V, hl, ite_false] using
        isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U l))
  have hSc (l : Fin (n+2)) : rescaleEven (inputScale l) (X l) = a l • X l := by
    dsimp only [X, a]
    rw [rootedJetWord_rescaleEven, rootedJetWord_complex_smul]
  have hF : obs (phiEmbed (gaussianCovarianceJointCumulant C
      (fun l => splitAlg (substitute (rescaleEven (inputScale l) (X l)))))) =
      (∏ l, a l) * obs (phiEmbed (gaussianCovarianceJointCumulant C
        (fun l => splitAlg (substitute (X l))))) := by
    simp_rw [hSc]
    simpa only [F, centeredCumulantTest_apply, smul_eq_mul] using F.map_smul_univ a X
  obtain ⟨v, _, hv⟩ := coord_receivingProjection c L j u
  have hQ (w : Field D L) : obs (Q w) = v * obs w := hv w
  simp only [hQ, ← Finset.mul_sum]
  have h := wardTwoRootTuple_coord_eq_cumulant D g j hL hf β dirs keep U inputScale u hu
  change (∑ K, obs (rootedJetWord D L K.colors (K.directions dirs) (row K))) = _ at h
  rw [h, hF]
  change v * ((n.factorial : ℂ)⁻¹ * (∏ l, a l) * _) = _
  ring

end TiltedIsing.Impl.RG.Weak51.WardMerger
