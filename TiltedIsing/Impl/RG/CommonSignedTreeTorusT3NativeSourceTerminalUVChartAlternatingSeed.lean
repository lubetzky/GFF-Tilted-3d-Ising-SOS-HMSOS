-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWindingSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularFibreSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSharedInput
import Mathlib.Tactic

/-! # Pass a wordwise alternating winding bound through restart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

universe u

private noncomputable def sourcedJetChartAlternatingCLM
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    SourcedJetChart Γ →L[ℂ] SourcedJetChart Γ := by
  let A := sourcedJetChartAlternating Γ e 2 κ ρ s hρ hs
  let decode := sourcedJetChartDecode Γ e 2 κ ρ s
  have hAdd (u v : SourcedJetChart Γ) : decode (u + v) = decode u + decode v := by
    funext n a x
    simp only [decode, sourcedJetChartDecode, lp.coeFn_add, Pi.add_apply, add_div]
  have hSmul (c : ℂ) (u : SourcedJetChart Γ) : decode (c • u) = c • decode u := by
    funext n a x
    simp only [decode, sourcedJetChartDecode, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  let lin : SourcedJetChart Γ →ₗ[ℂ] SourcedJetChart Γ :=
    { toFun := A
      map_add' := fun u v => by
        apply sourcedJetChartDecode_injective Γ e 2 κ ρ s hρ hs
        change decode (A (u+v)) = decode (A u + A v)
        rw [hAdd]
        simp only [A, decode, sourcedJetChartAlternating_decode]
        rw [show sourcedJetChartDecode Γ e 2 κ ρ s (u+v) = decode u + decode v from hAdd u v]
        funext n a x
        simp only [decode, jetKernelOneStepAlternating, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        apply sourcedJetChartDecode_injective Γ e 2 κ ρ s hρ hs
        change decode (A (c • u)) = decode (c • A u)
        rw [hSmul]
        simp only [A, decode, sourcedJetChartAlternating_decode]
        rw [show sourcedJetChartDecode Γ e 2 κ ρ s (c • u) = c • decode u from hSmul c u]
        funext n a x
        simp only [decode, jetKernelOneStepAlternating, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ac_rfl }
  exact lin.mkContinuous 1 fun u => by
    have h := sourcedJetChartAlternating_sub_norm_le Γ e 2 κ ρ s hρ hs u 0
    change ‖lin u - lin 0‖ ≤ ‖u - 0‖ at h
    simpa only [map_zero, sub_zero, one_mul] using h

/-- Alternating histories may be summed and then restarted. The
unprojected absolute budgets still bound both series on the source
disc, with the same constants. -/
theorem physicalT3_uvAlternatingChartSeed_sub_norm_of_wordSums
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ)
    {E : Finset CoefficientRgEdge} {I J : (l : ℕ) → (Fin (l+1) → E) → Type u}
    {N κ ρ s c R B C BT BP : ℝ} (hN : 0 ≤ N) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hc : 0 ≤ c) (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hRadius : (E.card : ℝ) * R * C ≤ 1/2)
    (torus : PhysicalT3RootedSourceIndex E I → SourcedJetChart Γ)
    (plane : PhysicalT3RootedSourceIndex E J → SourcedJetChart Γ)
    (hT : PhysicalT3RootedSourceBudget R BT torus) (hP : PhysicalT3RootedSourceBudget R BP plane) :
    let A := sourcedJetChartAlternating Γ e 2 κ ρ s hρ hs
    (∀ l w, ‖(∑' i : I l w, A (torus ⟨l,w,i⟩)) - (∑' j : J l w, A (plane ⟨l,w,j⟩))‖ ≤
      B * Real.exp (-c * Real.sqrt (N * s)) * C^(l+1)) →
    ∀ {X : CoefficientRgFiniteSource E}, ‖X‖ ≤ R →
    let carry := sourcedJetHalfCarry Γ e 2 κ ρ s hκ hρ hs
    ‖carry (A (∑' i, physicalT3RootedSourceTerm torus X i)) -
      carry (A (∑' j, physicalT3RootedSourceTerm plane X j))‖ ≤
      2 * B * Real.exp (-c * Real.sqrt (N * (s / 2))) := by
  intro A hWord X hX carry
  let L := sourcedJetChartAlternatingCLM Γ e κ ρ s hρ hs
  have hL (v : SourcedJetChart Γ) : ‖L v‖ ≤ ‖v‖ := by
    have h := sourcedJetChartAlternating_sub_norm_le Γ e 2 κ ρ s hρ hs v 0
    change ‖L v - L 0‖ ≤ ‖v - 0‖ at h
    simpa only [map_zero, sub_zero] using h
  have hBudget {F : (l : ℕ) → (Fin (l+1) → E) → Type u} {D : ℝ}
      (row : PhysicalT3RootedSourceIndex E F → SourcedJetChart Γ)
      (hRow : PhysicalT3RootedSourceBudget R D row) :
      PhysicalT3RootedSourceBudget R D (L ∘ row) := by
    intro W
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hRow W)
    exact mul_le_mul_of_nonneg_left (hL (row i)) (pow_nonneg hR _)
  have hT' := hBudget torus hT
  have hP' := hBudget plane hP
  have h := physicalT3_uvChartSeed_sub_norm_of_wordSums Γ e hN hκ hρ hs hc hR hB hC hRadius
    (L ∘ torus) (L ∘ plane) hT' hP' hWord hX
  have hSum {F : (l : ℕ) → (Fin (l+1) → E) → Type u} {D : ℝ}
      (row : PhysicalT3RootedSourceIndex E F → SourcedJetChart Γ)
      (hRow : PhysicalT3RootedSourceBudget R D row) :
      A (∑' i, physicalT3RootedSourceTerm row X i) =
        ∑' i, physicalT3RootedSourceTerm (L ∘ row) X i := by
    change L (∑' i, physicalT3RootedSourceTerm row X i) = _
    rw [L.map_tsum (physicalT3_rootedSourceTerm_summable_norm_of_budget row hRow hX).of_norm]
    exact tsum_congr fun i => by simp only [physicalT3RootedSourceTerm, Function.comp_apply, map_smul]
  rw [hSum torus hT, hSum plane hP]
  exact h

end TiltedIsing.Impl.RG.Packet3
