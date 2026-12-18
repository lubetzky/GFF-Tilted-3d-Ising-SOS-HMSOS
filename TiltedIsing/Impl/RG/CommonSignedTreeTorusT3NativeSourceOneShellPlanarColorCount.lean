-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarColorMass

/-! # The real planar colour masses used in the selection count -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Finite planar degree masses partition into the real masses used by
the selected-word comparison. -/
theorem planarSourcedJetColorMass_sum_of_norm
    {m : ℕ} (e : Fin m → ℤ × ℤ) (K : PlanarSourcedJetRows) (κ ρ s : ℝ)
    (hK : planarSourcedJetRowNorm e K 2 κ ρ s < ⊤) (n : ℕ) :
    (∑ b : Fin (n + 2) → Bool,
      (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm e K κ ρ s b a x)).toReal) =
      (∑' a : Fin (n + 2) → JetLeg, ∑' x : Fin (n + 2) → ℤ × ℤ,
        ENNReal.ofReal ((ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial) *
          (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x)))) *
            ‖K n a x‖)).toReal := by
  let M (n : ℕ) (b : Fin (n + 2) → Bool) :=
    ∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm e K κ ρ s b a x)
  have hM (b : Fin (n + 2) → Bool) : M n b ≠ ⊤ := by
    have hle : M n b ≤ ∑' k : ℕ, ∑ b : Fin (k + 2) → Bool, M k b :=
      (Finset.single_le_sum (f := M n) (fun _ _ => bot_le) (Finset.mem_univ b)).trans
        (ENNReal.le_tsum (f := fun k => ∑ b : Fin (k + 2) → Bool, M k b) n)
    have he := planarSourcedJetRowNorm_eq_sum_color e K κ ρ s
    exact (hle.trans_lt (he ▸ hK)).ne
  change (∑ b, (M n b).toReal) = _
  rw [← ENNReal.toReal_sum (fun b _ => hM b)]
  congr 1
  simp only [M, tsum_fintype]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr
  intro x
  simp [planarSourcedJetColorTerm, jetKernelOneStepWordColorMask_iff, apply_ite]

end TiltedIsing.Impl.RG
