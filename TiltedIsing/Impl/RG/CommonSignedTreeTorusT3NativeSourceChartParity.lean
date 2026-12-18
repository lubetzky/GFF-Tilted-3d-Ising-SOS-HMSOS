-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartHistory
import Mathlib.Tactic

/-! # Parity of the carried connected chart -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private noncomputable def sourcedChartDecodeCLM
    (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ} (e : Fin m → Q[Γ]) (κ ρ s : ℝ)
    (i : SourcedJetIndex Γ) : SourcedJetChart Γ →L[ℂ] ℂ :=
  letI _one_le : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  (sourcedJetChartWeight Γ e 2 κ ρ s i : ℂ)⁻¹ •
    lp.evalCLM ℂ (fun _ : SourcedJetIndex Γ => ℂ) 1 i

private theorem sourcedChartDecodeCLM_apply
    (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ} (e : Fin m → Q[Γ]) (κ ρ s : ℝ)
    (i : SourcedJetIndex Γ) (u : SourcedJetChart Γ) :
    sourcedChartDecodeCLM Γ e κ ρ s i u =
      sourcedJetChartDecode Γ e 2 κ ρ s u i.1 i.2.1 i.2.2 := by
  change _ * u i = _
  rw [sourcedJetChartDecode, div_eq_inv_mul]

private theorem sourcedBBFRescaledDatumChart_decode_otherDegree
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m r q k n : ℕ}
    (e : Fin m → Q[Γ]) (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (hk : 2 ≤ k) (hne : k ≠ n + 2) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + k))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
      (sourcedBBFRescaledDatumChart Γ e κ ρ s cg hρ hs ζ hk a g K) n α x = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  have h : l ≠ n := by omega
  change sourcedJetChartDecode Γ e 2 κ ρ (s / 2) (sourcedJetChartOfDegree Γ e 2 κ ρ
    (s / 2) hρ (by positivity) l (sourcedBBFRescaledOutput Γ ρ s cg ζ a g K)) n α x = 0
  simp only [sourcedJetChartOfDegree_decode, sourcedJetRowsOfDegree, dite_eq_right h, Pi.zero_apply]

/-- Each complete signed datum is supported on its even retained degree. -/
theorem JetKernelOneStepColorDatum.sourcedChart_decode_odd
    {r m n : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (e : Fin m → Q[Γ]) (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (c : Fin (r + 1) → SourcedBBFChild Γ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) (hn : ¬Even (n + 2)) :
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2) (d.sourcedChart Γ τ e κ ρ s cg hρ hs ζ g c)
      n α x = 0 :=
  sourcedBBFRescaledDatumChart_decode_otherDegree Γ e κ ρ s cg hρ hs ζ
    d.nonconstant (fun he => hn (he ▸ d.external_even)) d.family g _ α x

/-- All centered connected orders, and their carry-adjusted sum, stay
on even degrees. -/
theorem sourcedBBFGridOrderChart_centered_tsum_sub_halfCarry_decode_odd_of_even
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m cap n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → Q[Γ])
    (κ ρ s cg : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (b : FiniteVolumeJetChart Γ) (u loc : SourcedJetChart Γ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) (hn : ¬Even (n + 2))
    (hLoc : sourcedJetChartDecode Γ e 2 κ ρ s loc n α x = 0) :
    let orders (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ g
        (fun i => if a i then .sourced m e u else .bulk b)
    Summable orders →
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
      ((∑' r, orders r) - sourcedJetHalfCarry Γ e 2 κ ρ s hκ hρ hs loc) n α x = 0 := by
  intro orders hOrders
  let L := sourcedChartDecodeCLM Γ e κ ρ (s / 2) ⟨n, α, x⟩
  have hDec (v : SourcedJetChart Γ) :
      L v = sourcedJetChartDecode Γ e 2 κ ρ (s / 2) v n α x :=
    sourcedChartDecodeCLM_apply Γ e κ ρ (s / 2) ⟨n, α, x⟩ v
  rw [← hDec]
  rw [map_sub]
  have hCarry : L (sourcedJetHalfCarry Γ e 2 κ ρ s hκ hρ hs loc) = 0 := by
    rw [hDec, sourcedJetHalfCarry_decode]
    exact hLoc
  rw [hCarry, sub_zero]
  have h (r : ℕ) : L (orders r) = 0 := by
    dsimp only [orders, sourcedBBFGridOrderChart, sourcedBBFColorChartSum]
    simp only [map_sum]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun j _ => ?_
    exact (sourcedChartDecodeCLM_apply Γ e κ ρ (s / 2) ⟨n, α, x⟩ _).trans
      (JetKernelOneStepColorDatum.sourcedChart_decode_odd _ Γ τ e κ ρ s cg hρ hs ζ g _ α x hn)
  have hZero : HasSum (fun r => L (orders r)) 0 := by
    simpa only [h] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  exact (L.hasSum hOrders.hasSum).unique hZero

end TiltedIsing.Impl.RG
