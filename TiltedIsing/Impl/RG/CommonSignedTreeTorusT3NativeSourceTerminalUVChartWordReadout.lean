-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReadout
import Mathlib.Tactic

/-! # Ordered-word normalization for the shell-zero sourced chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- Embed raw signed exterior-word coefficients in the sourced chart.
Its polynomial divides the stored coefficients by the degree factorial.
The same factorial cancels in the weighted absolute chart mass. -/
theorem sourcedJetChartOfDegree_rawWord_readout_and_norm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m d n cap : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hn : n < cap) (ψ : JetLeg → ((ℤ × ℤ) ⧸ Γ) → GeneratorSpace d)
    (F : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → ((ℤ × ℤ) ⧸ Γ)) → ℂ) :
    let R a x := ((n+2).factorial : ℂ) * F a x
    let chart := sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n R
    sourcedJetChartPolynomial Γ e κ ρ s cap ψ chart =
      (∑ a, ∑ x, F a x • ExteriorAlgebra.ιMulti ℂ (n+2) (fun j => ψ (a j) (x j))) ∧
    ‖chart‖ =
      (∑ a, ∑ x, (ρ ^ (n+2) * s ^ ((n+2 : ℝ) / 2 - 2)) *
        (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x)))) *
        ‖F a x‖) := by
  classical
  intro R chart
  let k : Fin cap := ⟨n, hn⟩
  constructor
  · unfold sourcedJetChartPolynomial
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]
    · apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [k, chart]
      rw [sourcedJetChartOfDegree_decode]
      simp only [sourcedJetRowsOfDegree, dite_true]
      have hf : ((n+2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp only [R]
      congr 1
      exact mul_div_cancel_left₀ _ hf
    · intro i _ hi
      have hni : n ≠ i.val := fun h => hi (Fin.ext h.symm)
      dsimp only [chart]
      rw [sourcedJetChartOfDegree_decode]
      simp [sourcedJetRowsOfDegree, hni]
    · simp
  · dsimp only [chart]
    rw [sourcedJetChartOfDegree_norm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro x _
    simp only [R, norm_mul, Complex.norm_natCast, sourcedJetChartWeight]
    have hf : ((n+2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf]

end TiltedIsing.Impl.RG.Packet3
