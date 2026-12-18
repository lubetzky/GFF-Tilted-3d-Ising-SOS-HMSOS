-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartDiscSum
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSitePolynomial

/-! # The signed UV chart series in regular shell-zero units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvSmoothChartRow_decode_odd
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (i : PhysicalT3UVChartFibre T w)
    {n : ℕ} (a : Fin (n+2) → JetLeg)
    (x : Fin (n+2) → HexCoord ⧸ Γ[T]) (hn : ¬ Even (n+2)) :
    let e := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    sourcedJetChartDecode Γ[T] e 2 κ ρ s
      (physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o w κ ρ s hρ hs i) n a x = 0 := by
  intro e
  unfold physicalT3_uvSmoothChartRow
  dsimp only
  split
  · rename_i hd
    let H := i.2.2.2.assign (n := 1) (fun _ => 0)
    have he : Even i.2.2.2.degree := physicalT3OuterEmittedDegree_even H
    have hneq : i.2.2.2.degree - 2 ≠ n := by
      intro h
      have hsum := Nat.sub_add_cancel hd
      rw [h] at hsum
      exact hn (hsum.symm ▸ he)
    unfold physicalT3_uvAllocatedSmoothChart
    rw [sourcedJetChartOfDegree_decode]
    simp only [sourcedJetRowsOfDegree, dite_eq_right hneq, Pi.zero_apply]
  · simp only [sourcedJetChartDecode, lp.coeFn_zero, Pi.zero_apply, zero_div]

/-- The absolute series of the actual smooth signed UV rows survives
the re-encoding at half the scale and has even field degree. -/
theorem physicalT3_uvSmoothChartSeed_halfCarry_of_budget
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {R B : ℝ} {X : CoefficientRgFiniteSource E} (hX : ‖X‖ ≤ R) :
    let e := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let row (i : PhysicalT3RootedSourceIndex E (fun _ w => PhysicalT3UVChartFibre T w)) :=
      physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o i.2.1 κ ρ s hρ hs i.2.2
    let u := physicalT3RootedSourceTerm row X
    let carry := sourcedJetHalfCarry Γ[T] e 2 κ ρ s hκ hρ hs
    let seed := carry (∑' i, u i)
    PhysicalT3RootedSourceBudget R B row →
    HasSum (fun i => carry (u i)) seed ∧ ‖seed‖ ≤ 2 * B ∧
      ∀ n a x, ¬ Even (n+2) → sourcedJetChartDecode Γ[T] e 2 κ ρ (s/2) seed n a x = 0 := by
  intro e row u carry seed hBudget
  have hu := (physicalT3_rootedSourceTerm_summable_norm_of_budget row hBudget hX).of_norm.hasSum
  refine ⟨carry.hasSum hu, ?_, ?_⟩
  · have hCarry : ‖carry‖ ≤ 2 := by
      simpa only [carry, sub_self, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
        sourcedJetHalfCarry_norm_le Γ[T] e 2 κ ρ s hκ hρ hs
    exact (carry.le_opNorm _).trans (mul_le_mul hCarry
      (physicalT3_rootedSourceTerm_norm_le row hBudget hX hu) (norm_nonneg _) (by norm_num))
  · intro n a x hn
    rw [show seed = sourcedJetHalfCarry Γ[T] e 2 κ ρ s hκ hρ hs (∑' i, u i) from rfl,
      sourcedJetHalfCarry_decode]
    let j : SourcedJetIndex Γ[T] := ⟨n, a, x⟩
    let weight : ℂ := sourcedJetChartWeight Γ[T] e 2 κ ρ s j
    let read : SourcedJetChart Γ[T] →L[ℂ] ℂ :=
      weight⁻¹ • lp.evalCLM ℂ (fun _ : SourcedJetIndex Γ[T] => ℂ) 1 j
    have hre (v : SourcedJetChart Γ[T]) :
        read v = sourcedJetChartDecode Γ[T] e 2 κ ρ s v n a x := by
      change weight⁻¹ * v j = v j / weight
      rw [div_eq_mul_inv, mul_comm]
    rw [← hre, ← (read.hasSum hu).tsum_eq]
    have hz (i : PhysicalT3RootedSourceIndex E (fun _ w => PhysicalT3UVChartFibre T w)) :
        read (u i) = 0 := by
      rw [show u i = (∏ p, X (i.2.1 p)) • row i from rfl, map_smul, hre,
        uvSmoothChartRow_decode_odd F β ξ hT G S O cut r o i.2.1 κ ρ s hρ hs i.2.2 a x hn, smul_zero]
    exact (tsum_congr hz).trans tsum_zero

end TiltedIsing.Impl.RG.Packet3
