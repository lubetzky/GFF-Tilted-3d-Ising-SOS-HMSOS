-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNormSummability
public import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-!
# Continuity of the complete jet symbol
 The full derivative-label sum is finite and the
relative-position Fourier series converges uniformly from the pinned
L1 mass. This supplies continuity at closed-carrier boundary momenta.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Every leg multiplier is a smooth polynomial in its momentum. -/
theorem jetLegMultiplier_contDiff (α : Fin 4) (m : JetMultiIndex) :
    ContDiff ℝ ∞ (jetLegMultiplier α m) := by
  apply contDiff_prod
  intro a _
  have hc : ContDiff ℝ ∞ (fun q : ℝ × ℝ => jetMomentumCoordinate q a) := by
    fin_cases a
    · exact contDiff_fst
    · exact contDiff_snd
  exact (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hc))).pow _

/-- The product of all actual leg multipliers is smooth jointly in
the external momenta. -/
theorem jetWordMultiplier_contDiff {n : ℕ}
    (α : Fin n → Fin 4) (m : Fin n → JetMultiIndex) :
    ContDiff ℝ ∞ (jetWordMultiplier α m) := by
  apply contDiff_prod
  intro i _
  exact (jetLegMultiplier_contDiff (α i) (m i)).comp
    (contDiff_apply ℝ (fun _ : Fin n => ℝ × ℝ) i)

/-- The complete symbol is continuous when all its finitely many
derivative-sector position series are absolutely summable. -/
theorem JetKernel.symbol_continuous {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (α : Fin (n + 1) → Fin 4)
    (hK : ∀ m : Fin (n + 1) → JetMultiIndex,
      Summable (fun x : RGAnchoredPositionTuple n =>
        ‖K.value (n + 1) (fun i => (α i, m i)) x.val‖)) :
    Continuous (K.symbol n α) := by
  apply continuous_finset_sum
  intro m _
  apply Continuous.mul
  · apply continuous_tsum (fun x => ?_) (hK m)
    · intro x q
      simp [norm_mul, Complex.norm_exp]
    · have hc : Continuous (fun q : Fin (n + 1) → ℝ × ℝ =>
          ∑ i, (jetLabelSign (α i) : ℂ) *
            (momentumPairing (q i) (rgIntegerDisplacement (x.val i)) : ℂ)) := by
        apply continuous_finset_sum
        intro i _
        have hp : Continuous (fun q : Fin (n + 1) → ℝ × ℝ =>
            momentumPairing (q i) (rgIntegerDisplacement (x.val i))) := by
          unfold momentumPairing
          exact ((continuous_fst.comp (continuous_apply i)).mul continuous_const).add
            ((continuous_snd.comp (continuous_apply i)).mul continuous_const)
        exact continuous_const.mul (Complex.ofRealCLM.continuous.comp hp)
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul hc))
  · exact (jetWordMultiplier_contDiff α m).continuous

/-- C4 supplies the continuity hypothesis on every actual field
degree, without an additional kernel regularity assumption. -/
theorem JetKernel.FiniteAt.symbol_continuous {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ) (α : Fin (n + 2) → Fin 4) :
    Continuous (K.symbol (n + 1) α) :=
  K.symbol_continuous (n + 1) α (fun m =>
    hK.pinned_summable hκ hρ hs n (fun i => (α i, m i)))

end TiltedIsing.Impl.RG
