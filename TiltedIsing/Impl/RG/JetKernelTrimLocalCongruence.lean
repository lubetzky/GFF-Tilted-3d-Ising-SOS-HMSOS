-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSelfLocalCongruence
import Mathlib.Tactic

/-!
# Trimming ignores local quadratic coefficient differences

Each comparison is made in
the defining Taylor integrand, so it does not require linearity of an
infinite sum without a convergence proof.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Two kernels agreeing outside on-site zero-jet quadratic coefficients
have exactly the same trimmed representative. All quantifiers are universal;
`hKL` is a coefficient comparison, discharged for canonical self sums below. -/
theorem JetKernel.trim_eq_of_eq_off_selfLocal
    {p : Fin 2 → ℝ × ℝ} (K L : JetKernel p)
    (hKL : ∀ n a x, ¬ jetSelfLocalWord a x → K.value n a x = L.value n a x)
    (D : InfraredShellData) (k : ℕ) : K.trim D k = L.trim D k := by
  have hr : K.retainIrrelevant = L.retainIrrelevant := by
    apply JetKernel.ext_value
    funext n a x
    change (if jetIrrelevantWord a then K.value n a x else 0) =
      (if jetIrrelevantWord a then L.value n a x else 0)
    split_ifs with ha
    · apply hKL
      rintro ⟨hn, hm, _⟩
      have hh := ha.2.1 hn
      omega
    · rfl
  have hq (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
      K.quadraticTrimCoefficient D k a y = L.quadraticTrimCoefficient D k a y := by
    unfold quadraticTrimCoefficient
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro m _
    split_ifs with hm
    · apply tsum_congr
      intro z
      by_cases hz : z = 0
      · subst z
        rw [jetTaylorMonomial_zero m (by omega)]
        simp
      · rw [hKL 2 _ _ (by
          rintro ⟨_, _, hx⟩
          have hh := hx 0 1
          exact hz (by simpa using hh.symm))]
    · rfl
  have hf (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
      K.quarticTrimCoefficient D k a x = L.quarticTrimCoefficient D k a x := by
    unfold quarticTrimCoefficient
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro e _
    split_ifs
    · apply tsum_congr
      intro z
      rw [hKL 4 _ _ (by rintro ⟨hn, _⟩; omega)]
    · rfl
  have hc : K.trimRelativeCoefficients D k = L.trimRelativeCoefficients D k := by
    funext n a x
    rcases n with _ | _ | _ | _ | n <;>
      simp only [trimRelativeCoefficients, hq, hf]
  unfold trim
  rw [hr, hc]

/-- Canonical self-contractions of a local-plus-irrelevant input have
exactly the same trimmed representative as those of the irrelevant input.
This holds for any `I`; the norm estimate later supplies its finiteness. -/
theorem jetCanonicalSelfPart_trim_add_local
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (h : ℕ) (s : ℝ) (l : JetLocalCoefficients) (I : JetKernel p)
    (ζ : ℂ) (D : InfraredShellData) (k : ℕ) :
    (((jetKernelCanonicalIntegration g).selfPart h
      ((JetKernel.localize p s l).add I)).normalize ζ).trim D k =
    (((jetKernelCanonicalIntegration g).selfPart h I).normalize ζ).trim D k := by
  apply JetKernel.trim_eq_of_eq_off_selfLocal
  intro n a x hx
  change ζ⁻¹ ^ (n / 2) * _ = ζ⁻¹ ^ (n / 2) * _
  rw [jetCanonicalSelfPart_add_local_value g h s l I n a x hx]

end TiltedIsing.Impl.RG
