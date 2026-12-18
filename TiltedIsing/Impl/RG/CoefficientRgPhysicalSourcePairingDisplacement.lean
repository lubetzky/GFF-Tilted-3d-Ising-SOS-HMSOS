-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLineDisplacement
import Mathlib.Tactic

/-! # A displaced line of the pairing used by the physical source step -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- The norm of the displaced physical shell line is the norm of the
displaced continuous jet sampled at the same two positions. The
white-leg sign has modulus one (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_jetShellMultiplierJets_displacement_eq
    (G : Fin 2 → ℝ × ℝ → ℂ) (w : Fin 2)
    (hG : ContDiff ℝ ∞ (G w)) (hGc : HasCompactSupport (G w))
    (m n : JetMultiIndex) (x u : ℤ × ℤ) :
    let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) m n w
    let f := sourceShellJetInterpolation (G w) (m.val 0 + n.val 0) (m.val 1 + n.val 1)
    ‖J (x + u) - J x‖ = ‖f (jetShellSite x + jetShellSite u) - f (jetShellSite x)‖ := by
  dsimp only
  rw [jetShellMultiplierJets_eq_multiPartial G 1 w hG hGc,
    jetShellMultiplierJets_eq_multiPartial G 1 w hG hGc]
  simp only [one_mul, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  congr 1
  have hadd : jetShellSite (x + u) = jetShellSite x + jetShellSite u := by
    apply Complex.ext <;> simp [jetShellSite]
  rw [← hadd]
  rfl

/-- The differentiated line used in the connected Gaussian step has a
uniform weighted displacement estimate. Each moved leg costs one
relative displacement, with no loss of the additional scale power. -/
theorem jetShellMultiplierJets_weightedDifference_of_rescaledJets
    (D : AdaptedInfraredCutoffData) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (w : Fin 2),
        ContDiff ℝ ∞ (G w) →
        Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B →
        ∀ (m n : JetMultiIndex) (u : ℤ × ℤ),
          let s := infraredScale D.shell j
          let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) m n w
          let h (x : ℤ × ℤ) := J (x + u) - J x
          Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
            (s * momentumNorm (x.1, x.2))) * ‖h x‖) ∧
          infraredWeightedL1 s c h ≤ C * s ^ (m.order + n.order) * ‖jetShellSite u‖ *
            Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖)) := by
  obtain ⟨C, c, hC, hc, hdecay⟩ := sourceShellJet_weightedDifference_of_rescaledJets D A B hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro j G w hG hsupp hjets m n u
  let a := m.val 0 + n.val 0
  let b := m.val 1 + n.val 1
  have hab : a + b = m.order + n.order := by
    simp [a, b, JetMultiIndex.order, Fin.sum_univ_two]
    omega
  have hdeg : a + b ≤ 4 := by
    rw [hab]
    have hm : m.order ≤ 2 := m.property
    have hn : n.order ≤ 2 := n.property
    omega
  have hcompact := hasCompactSupport_of_support_adaptedAnnulus D j hsupp
  have h := hdecay j (G w) hG hsupp hjets a b hdeg u
  dsimp only at h ⊢
  rw [hab] at h
  have hnorm := fun x => norm_jetShellMultiplierJets_displacement_eq G w hG hcompact m n x u
  refine ⟨?_, ?_⟩
  · simpa only [hnorm] using h.1
  · unfold infraredWeightedL1 at h ⊢
    simpa only [hnorm] using h.2

/-! ## Statement

The bound applies at each shell scale to its actual black/white differentiated
covariance sampled on the lattice. The Fourier symbol is assumed smooth,
supported in the adapted annulus, and controlled by its normalized Gevrey jets,
the same inputs as the undisturbed shell estimate. The constants come before
the scale, both leg indices, and the displacement. The bound keeps the factor
`s ^ (m.order + n.order)` after the lattice sum, plus the explicit displacement
factor. This estimates one marked selected line in the proof of Proposition 5.31 [`prop:source-flow-bound`].
The compatible-history sum and short memory remain separate proof steps.
-/

end TiltedIsing.Impl.RG
