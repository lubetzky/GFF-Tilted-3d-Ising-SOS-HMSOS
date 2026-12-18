-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartCovarianceMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSharedInput

/-! # Signed covariance changes in the sourced chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- With a fixed receiving word, an absolutely summable signed covariance
telescope gives the chart difference at that word. Its absolute sum retains
the norm of the actual receiving chart at scalar one. -/
theorem physicalT3_uvSlottedScalar_hasSum_sub_of_sameReadout
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m n : ℕ}
    (e : Fin m → Q[Γ]) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (label : Fin (n+2) → Fin 2 ↪ Fin 4)
    (recv : (Fin (n+2) → Fin 2) → (Fin (n+2) → Q[Γ]) → ℂ)
    {J : Type*} (changeRow : J → ℂ) (b c : ℂ)
    (hAbs : Summable (fun j => ‖changeRow j‖)) (hSum : HasSum changeRow (b-c)) :
    let L (w : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
      fun i => (label i (w i), JetMultiIndex.zero)
    let R A a x :=
      ((n+2).factorial : ℂ) * Function.extend L (fun w => A * recv w x) (fun _ => 0) a
    let chart A := sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n (R A)
    Summable (fun j => ‖chart (changeRow j)‖) ∧
    HasSum (fun j => chart (changeRow j)) (chart b - chart c) ∧
    (∑' j, ‖chart (changeRow j)‖) = (∑' j, ‖changeRow j‖) * ‖chart 1‖ := by
  intro L R chart
  have hR (A : ℂ) (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → Q[Γ]) :
      R A a x = A * R 1 a x := by
    have hL : Function.Injective L := by
      intro w v h
      funext i
      exact (label i).injective (congrArg Prod.fst (congrFun h i))
    by_cases h : ∃ w, L w = a
    · obtain ⟨w, rfl⟩ := h
      simpa only [R, hL.extend_apply, one_mul] using
        mul_left_comm ((n+2).factorial : ℂ) A (recv w x)
    · simp only [R, Function.extend_apply' _ _ _ h, mul_zero]
  have hChart (A : ℂ) : chart A = A • chart 1 := by
    apply sourcedJetChartDecode_injective Γ e 2 κ ρ s hρ hs
    have hDecode (u : SourcedJetChart Γ) :
        sourcedJetChartDecode Γ e 2 κ ρ s (A • u) =
          A • sourcedJetChartDecode Γ e 2 κ ρ s u := by
      funext k a x
      simp only [sourcedJetChartDecode, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    rw [hDecode]
    simp only [chart, sourcedJetChartOfDegree_decode]
    funext k a x
    by_cases hk : n = k
    · subst k
      simpa only [sourcedJetRowsOfDegree, dite_true, Pi.smul_apply, smul_eq_mul]
        using hR A a x
    · simp [sourcedJetRowsOfDegree, hk]
  have hRow : (fun j => chart (changeRow j)) = fun j => changeRow j • chart 1 :=
    funext fun j => hChart (changeRow j)
  have hNorm : (fun j => ‖chart (changeRow j)‖) = fun j => ‖changeRow j‖ * ‖chart 1‖ := by
    funext j
    exact (congrArg norm (hChart (changeRow j))).trans (norm_smul _ _)
  rw [hNorm, hRow, hChart b, hChart c, ← sub_smul, tsum_mul_right]
  exact ⟨hAbs.mul_right _, hSum.smul_const _, rfl⟩

end TiltedIsing.Impl.RG.Packet3
