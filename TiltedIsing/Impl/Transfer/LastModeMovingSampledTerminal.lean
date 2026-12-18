-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledWinding
public import Mathlib.Analysis.InnerProductSpace.Basic
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResponse
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridDegreeReserve
import Mathlib.Tactic

/-! # The norm of the sampled history at the stopping scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Bootstrap the actual sampled torus history from a UV comparison and
the one-shell winding defects. The finite grid response and absolute
summability follow from the same Gram and line bounds on a ball of
radius proportional to the bulk small parameter. At the terminal
index only the uncorrected sampled chart is needed (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledTerminalChart_le_of_shellComparison
    (a c c' κ cGram Λ M B : ℝ)
    (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c) (hκ : 0 ≤ κ)
    (hGram : 0 < cGram) (hΛ : 0 < Λ) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ C E ε : ℝ, 0 < C ∧ 0 ≤ E ∧ 0 < ε ∧
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
      (D : InfraredShellData) (first : ℕ) (N : ℝ) (d : ℕ)
      (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
      (g : SourceRGNormalizedShells) (ρ : ℝ) (hρ : 0 < ρ)
      (ζ : ℕ → ℂ) (A sampled rawBulk : ℕ → FiniteVolumeJetChart Γ)
      (U₀ : FiniteVolumeJetChart Γ) (J : ℕ) (δ : ℝ),
    let s j := infraredScale D (first + j)
    let hs (j : ℕ) : 0 < s j := div_pos D.dStar.property (by positivity)
    let gram j := finiteVolumeJetBBFUnitPairing Γ τ (g j) (s j) (cGram * s j)
    let order j X r := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) cGram
      hρ (hs j) (ζ j) X r
    let alt j := witnessGridChartAlternating Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j))
    let shift j := sampled (j + 1) - rawBulk j
    let U := lastModeSampledChartHistory Γ d τ hτ g κ ρ s (fun _ => cGram) hρ hs ζ A shift U₀
    0 ≤ δ → δ ≤ ε →
    (∀ j ≤ J, a ≤ N * s j) →
    (∀ j < J, ζ j ≠ 0) →
    (∀ j < J, (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cGram / ρ)) ≤ 1) →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (L W : ℕ → JetLeg × Q[Γ] → H),
    (∀ j < J, ∀ l m, gram j l m = ⟪L j l, W j m⟫_ℂ) →
    (∀ j < J, ∀ l, ‖L j l‖ ≤ 1) → (∀ j < J, ∀ m, ‖W j m‖ ≤ 1) →
    (∀ j < J, ∀ l m, (∑' z, ‖gram j (l, z) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ (s j) z) ≤ Λ / (s j) ^ 2) →
    (∀ j < J, ‖sampled j + A j‖ ≤ M * δ) → ‖sampled J‖ ≤ M * δ →
    ‖U₀ - sampled 0‖ ≤ B * δ * Real.exp (-c * Real.sqrt (N * s 0)) →
    (∀ j < J, ‖alt j (∑' r, order j (sampled j + A j) r) - rawBulk j‖ ≤
      B * δ * Real.exp (-c * Real.sqrt (N * s (j + 1)))) →
    ‖U J‖ ≤ C * δ ∧
    (∀ j ≤ J, ‖U j - sampled j‖ ≤ E * δ * Real.exp (-c' * Real.sqrt (N * s j))) ∧
    (∀ j < J, ‖U j + A j‖ ≤ C * δ ∧ Summable (fun r => ‖order j (U j + A j) r‖)) := by
  obtain ⟨K, hK, hwind⟩ := lastMode_sampledChartHistory_winding_of_shells a c c' ha hc' hcc'
  let E := B * K
  let C := 1 + M + E
  have hE : 0 ≤ E := mul_nonneg hB hK.le
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, E, (Λ * C)⁻¹, hC, hE, inv_pos.mpr (mul_pos hΛ hC), ?_⟩
  intro Γ finΓ D first N d τ hτ g ρ hρ ζ A sampled rawBulk U₀ J δ s hs gram order alt shift U
    hδ hδmax hstop hζ hreserve H hnorm hinner L W hpair hL hW hline hreference hterminal hzero hdefect
  have hball : Λ * (C * δ) ≤ 1 := by
    rw [← mul_assoc]
    rw [mul_comm]
    apply (le_div_iff₀ (mul_pos hΛ hC)).mp
    simpa only [one_div] using hδmax
  have htranslate (j : ℕ) (t : Q[Γ]) (l m : JetLeg × Q[Γ]) :
      gram j (l.1, l.2 + t) (m.1, m.2 + t) = gram j l m := by
    simp only [gram, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hresponse (j : ℕ) (hj : j < J) (X Y : FiniteVolumeJetChart Γ)
      (hX : ‖X‖ ≤ C * δ) (hY : ‖Y‖ ≤ C * δ) :
      ‖alt j (∑' r, order j X r) - alt j (∑' r, order j Y r)‖ ≤ 8 * ‖X - Y‖ := by
    rw [← map_sub]
    exact (witnessGridChartAlternating_norm_le Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j)) _).trans
      (finiteVolumeBBFGridStep_response Γ τ hτ (gram j) (htranslate j) (L j) (W j)
        (hpair j hj) (hL j hj) (hW j hj) κ ρ (s j) cGram Λ hκ hρ (hs j) hGram hΛ
        (hline j hj) (ζ j) (hζ j hj) d (g j) rfl (hreserve j hj) (C * δ) hball X Y hX hY)
  let incoming j := if j < J then A j else 0
  have hsame (j : ℕ) (hj : j ≤ J) :
      lastModeSampledChartHistory Γ d τ hτ g κ ρ s (fun _ => cGram) hρ hs ζ incoming shift U₀ j =
        U j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [U, lastModeSampledChartHistory, incoming, ite_eq_left (Nat.lt_of_succ_le hj),
        ih ((Nat.le_succ j).trans hj)]
  have herror (j : ℕ) :
      B * δ * K * Real.exp (-c' * Real.sqrt (N * s j)) ≤ E * δ := by
    have h : Real.exp (-c' * Real.sqrt (N * s j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) (Real.sqrt_nonneg _))
    rw [show B * δ * K = E * δ from by dsimp [E]; ring]
    exact mul_le_of_le_one_right (mul_nonneg hE hδ) h
  have hbudget (j : ℕ) (hj : j ≤ J) :
      ‖sampled j + incoming j‖ + B * δ * K * Real.exp (-c' * Real.sqrt (N * s j)) ≤ C * δ := by
    have hsample : ‖sampled j + incoming j‖ ≤ M * δ := by
      by_cases hj' : j < J
      · simpa only [incoming, ite_eq_left hj'] using hreference j hj'
      · obtain rfl : j = J := le_antisymm hj (le_of_not_gt hj')
        simpa only [incoming, lt_irrefl, ite_false, add_zero] using hterminal
    exact (add_le_add hsample (herror j)).trans (by dsimp [C]; nlinarith)
  have hstep (j : ℕ) (hj : j < J) :
      ‖alt j (∑' r, order j (sampled j + incoming j) r) - rawBulk j‖ ≤
        B * δ * Real.exp (-c * Real.sqrt (N * s (j + 1))) := by
    simpa only [incoming, ite_eq_left hj] using hdefect j hj
  have hw := hwind Γ D first N d τ hτ g κ ρ (fun _ => cGram) hρ ζ incoming sampled rawBulk U₀ J
    (B * δ) (fun _ => C * δ) (mul_nonneg hB hδ) hstop hzero hresponse hstep hbudget
  let U' := lastModeSampledChartHistory Γ d τ hτ g κ ρ s (fun _ => cGram) hρ hs ζ
    incoming shift U₀
  have hw' (j : ℕ) (hj : j ≤ J) :
      ‖U j + incoming j‖ ≤ C * δ ∧
      ‖U j - sampled j‖ ≤ E * δ * Real.exp (-c' * Real.sqrt (N * s j)) := by
    have h := hw j hj
    change ‖U' j + incoming j‖ ≤ C * δ ∧
      ‖U' j - sampled j‖ ≤ B * δ * K * Real.exp (-c' * Real.sqrt (N * s j)) at h
    have he : B * δ * K = E * δ := by dsimp [E]; ring
    rw [show U' j = U j from hsame j hj, he] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · simpa only [incoming, lt_irrefl, ite_false, add_zero] using (hw' J le_rfl).1
  · exact fun j hj => (hw' j hj).2
  · intro j hj
    have hU : ‖U j + A j‖ ≤ C * δ := by
      simpa only [incoming, ite_eq_left hj] using (hw' j hj.le).1
    refine ⟨hU, finiteVolumeBBFGridOrderChart_summable_of_reservedShell Γ d τ hτ (g j)
      κ ρ (s j) cGram Λ hκ hρ (hs j) hGram hΛ.le (ζ j) (hζ j hj) (hreserve j hj)
      (U j + A j) ((mul_le_mul_of_nonneg_left hU hΛ.le).trans hball)
      (htranslate j) (L j) (W j) (hpair j hj) (hL j hj) (hW j hj) (hline j hj)⟩

end TiltedIsing.Impl.Transfer
