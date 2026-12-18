-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import Mathlib.Tactic

/-! # The Taylor reference scalar on a finite prescribed prefix -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG

/-- The causal Taylor reference scalar has a quadratic bound from the same
radius and constant at every finite terminal shell. In particular the
outgoing reference scalar of shell one is the bound at index two. The
quartic smallness only concerns the prescribed prefix through shell `j`. -/
theorem canonicalTaylorRatio_quadratic_prefix (D : AdaptedInfraredCutoffData) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ (j : ℕ) (l : CriticalQuarticHistory) (η : ℝ), 0 ≤ η → η ≤ r →
      (∀ k ≤ j, |l k| ≤ η) →
      ∀ k ≤ j + 1,
        |(criticalCausalNormalization (criticalCanonicalNormalizationJet D l)).z k| ≤ K * η ^ 2 := by
  obtain ⟨ε, κ, c₁, cΓ, hε, hκ, hc₁, hcΓ, hshell⟩ :=
    criticalCausalShells_sourceRGShellBounds D
  obtain ⟨r, A, hr, hA, H⟩ :=
    coefficientRgCanonicalReferencePrefix_scalar_le_of_shellControl κ c₁ cΓ hκ hc₁ hcΓ
  let L := ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖
  let K := A / L
  have hK : 0 ≤ K := div_nonneg hA.le (norm_nonneg _)
  let b := min ε (1 / 96 : ℝ)
  have hb : 0 < b := lt_min hε (by norm_num)
  refine ⟨min r (min 1 (b / (1 + K))), K, lt_min hr (lt_min one_pos (by positivity)), hK, ?_⟩
  intro j l η hη hηr hl k hk
  have hη₁ : η ≤ 1 := hηr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηb : (1 + K) * η ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 1 + K)).mp
      (hηr.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBud : K * η ^ 2 ≤ b := calc
    _ ≤ K * η := mul_le_mul_of_nonneg_left
      (by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hη₁ hη) hK
    _ ≤ (1 + K) * η := mul_le_mul_of_nonneg_right (by linarith) hη
    _ ≤ b := hηb
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
  have hstep (i : ℕ) : R.z (i + 1) = criticalReferenceScalarReadout D i
      (criticalCanonicalReferenceUnrescaled D l R.z i) := by
    have hpre (u : ℕ → ℝ) (m : ℕ) (hm : m ≤ i) :
        criticalExtendPrefix (fun m : Fin (i + 1) => u m.val) m = u m := by
      simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hm)]
    rw [(R.step i).1]
    exact congrArg (criticalReferenceScalarReadout D i)
      (criticalCanonicalReferenceUnrescaled_congr_prefix D i (hpre l) (hpre R.z))
  change |R.z k| ≤ K * η ^ 2
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa only [R.z_zero, abs_zero] using (show 0 ≤ K * η ^ 2 by positivity)
    | succ i =>
      have hij : i ≤ j := Nat.le_of_succ_le_succ hk
      have hprefix (m : ℕ) (hm : m ≤ i) : |R.z m| ≤ b :=
        (ih m (Nat.lt_succ_of_le hm) (hm.trans (hij.trans (Nat.le_succ j)))).trans hBud
      have hS (m : ℕ) (hm : m ≤ i) :
          Nonempty (JetKernelTreeShellControl (criticalCanonicalReferencePairing D R.z m)
            κ (infraredScale D.shell m) c₁ cΓ) :=
        (hshell R.z (criticalCumulativeNormalization R.z) R.z_zero rfl (fun _ => rfl)
          true i (fun n hn => (hprefix n hn).trans (min_le_left _ _)) m hm).1.2
      rw [hstep i]
      have h := H D l R.z i η hη (hηr.trans (min_le_left _ _))
        (fun m hm => hl m (hm.trans hij))
        (fun m hm => (hprefix m hm).trans (min_le_right _ _)) hS
      exact h.trans_eq (by dsimp only [K, L]; ring)

end TiltedIsing.Impl.Reference.GMT17Printed
