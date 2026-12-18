-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import TiltedIsing.Impl.RG.JetKernelOneStepCarrier
import Mathlib.Tactic

/-! # Black–white balance in the physical shifted-grid chart -/

public section

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A quotient chart vanishes on every word with unequal black and white
counts. This condition is independent of the weight used to decode it. -/
@[expose] def FiniteVolumeJetChart.Balanced {Γ : AddSubgroup (ℤ × ℤ)}
    (u : FiniteVolumeJetChart Γ) : Prop :=
  ∀ k (a : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (a j).1) →
    ∀ x, u ⟨k, a, x⟩ = 0

private theorem FiniteVolumeJetChart.balanced_of_decode
    {Γ : AddSubgroup (ℤ × ℤ)} {u : FiniteVolumeJetChart Γ}
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (h : ∀ k (a : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (a j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k a x = 0) : FiniteVolumeJetChart.Balanced u := by
  intro k a ha x
  exact (div_eq_zero_iff.mp (h k a ha x)).resolve_right
    (Complex.ofReal_ne_zero.mpr (finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs _).ne')

/-- The periodized bulk seed and every periodized correction have the
same black–white support as the planar kernel. -/
theorem JetKernel.periodizedChart_balanced
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (phase : ∀ k (_a : Fin (k + 2) → JetLeg), Fin (k + 1) → AddChar Γ ℂ)
    (hphase : ∀ k a j x, ‖phase k a j x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s) :
    FiniteVolumeJetChart.Balanced (V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV) := by
  apply FiniteVolumeJetChart.balanced_of_decode hρ hs
  intro k a ha x
  rw [(V.periodizedChart_norm_le Γ phase hphase κ ρ s hκ hρ hs hV).1]
  have hz (z : Fin (k + 2) → ℤ × ℤ) : V.value (k + 2) a z = 0 :=
    V.support _ _ (fun h => ha h.2.2) z
  simp [JetKernel.periodizedRelativeRow, finiteVolumeRelativePeriodization, hz]

private theorem FiniteVolumeJetChart.Balanced.add
    {Γ : AddSubgroup (ℤ × ℤ)} {u v : FiniteVolumeJetChart Γ}
    (hu : FiniteVolumeJetChart.Balanced u) (hv : FiniteVolumeJetChart.Balanced v) : FiniteVolumeJetChart.Balanced (u + v) := by
  intro k a ha x
  simp only [lp.coeFn_add, Pi.add_apply, hu k a ha x, hv k a ha x, add_zero]

private theorem FiniteVolumeJetChart.balanced_finset_sum
    {Γ : AddSubgroup (ℤ × ℤ)} {I : Type*} (S : Finset I)
    (u : I → FiniteVolumeJetChart Γ) (hu : ∀ i ∈ S, FiniteVolumeJetChart.Balanced (u i)) :
    FiniteVolumeJetChart.Balanced (∑ i ∈ S, u i) := by
  intro k a ha x
  let ev := lp.evalCLM ℂ (fun _ : FiniteVolumeJetIndex Γ => ℂ) 1 ⟨k, a, x⟩
  change ev (∑ i ∈ S, u i) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => hu i hi k a ha x

private theorem FiniteVolumeJetChart.balanced_tsum
    {Γ : AddSubgroup (ℤ × ℤ)} (u : ℕ → FiniteVolumeJetChart Γ)
    (hu : ∀ i, FiniteVolumeJetChart.Balanced (u i)) : FiniteVolumeJetChart.Balanced (∑' i, u i) := by
  intro k a ha x
  by_cases hs : Summable u
  · let ev := lp.evalCLM ℂ (fun _ : FiniteVolumeJetIndex Γ => ℂ) 1 ⟨k, a, x⟩
    change ev (∑' i, u i) = 0
    rw [ev.map_tsum hs]
    simp only [show ∀ i, ev (u i) = 0 from fun i => hu i k a ha x, tsum_zero]
  · rw [tsum_eq_zero_of_not_summable hs]
    rfl

private theorem finiteVolumeBBFRescaledDatumChart_balanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    {r q n : ℕ} (hn : 2 ≤ n)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × Q[Γ] → (JetLeg × Q[Γ]) → ℂ)
    (hg : ∀ l m, g l m ≠ 0 → jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i α x, K i α x ≠ 0 → ∑ j, jetKernelOneStepColorCharge (α j) = 0) :
    FiniteVolumeJetChart.Balanced (finiteVolumeBBFRescaledDatumChart Γ τ κ ρ s cΓ hρ hs ζ hn a g K) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      apply FiniteVolumeJetChart.balanced_of_decode (κ := κ) hρ (show 0 < s / 2 by positivity)
      intro k α hα x
      change finiteVolumeJetChartDecode Γ κ ρ (s / 2)
        (finiteVolumeJetChartOfDegree Γ κ ρ (s / 2) hρ (by positivity) n
          (finiteVolumeBBFRescaledOutput Γ τ ρ s cΓ ζ a g K)) k α x = 0
      rw [finiteVolumeJetChartOfDegree_decode]
      by_cases hk : n = k
      · subst k
        simp only [finiteVolumeJetRowsOfDegree, dite_true, finiteVolumeBBFRescaledOutput,
          jetKernelOneStepNormalizedContraction]
        rw [jetKernelOneStepContraction_charge_support a heven g jetKernelOneStepColorCharge hg K hK
          α (Fin.cons 0 x) (fun h => hα ((jetKernelOneStep_balanced_iff_charge α).mpr h)), mul_zero,
          mul_zero]
      · simp [finiteVolumeJetRowsOfDegree, hk]

private theorem JetKernelOneStepColorDatum.quotientChart_balanced
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → (JetLeg × Q[Γ]) → ℂ)
    (hg : ∀ l m, g l m ≠ 0 → jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0)
    (u : Fin (r + 1) → FiniteVolumeJetChart Γ) (hu : ∀ i, FiniteVolumeJetChart.Balanced (u i)) :
    FiniteVolumeJetChart.Balanced (d.quotientChart Γ τ κ ρ s cΓ hρ hs ζ g u) := by
  apply finiteVolumeBBFRescaledDatumChart_balanced Γ τ κ ρ s cΓ hρ hs ζ d.nonconstant
    d.family (fun i => (d.length i).symm ▸ d.even i) g hg
  intro i α x hα
  let a := α ∘ Fin.cast (d.length i).symm
  have ha : InfraredBalancedLabels (fun j => (a j).1) := by
    by_contra h
    exact hα (by
      simp only [JetKernelOneStepColorDatum.quotientInput, finiteVolumeBBFRescaledInput]
      split_ifs
      · rw [hu i (d.degree i) a h, mul_zero, zero_mul]
      · rfl)
  have hsum := (jetKernelOneStep_balanced_iff_charge a).mp ha
  change (∑ j, (jetKernelOneStepColorCharge ∘ α) ((finCongr (d.length i).symm) j)) = 0 at hsum
  rwa [Equiv.sum_comp] at hsum

/-- Each signed order of the actual shifted-grid Gaussian contraction
preserves black–white balance. The finite cap on input degrees
commutes with this statement (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem finiteVolumeBBFGridOrderChart_balanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ s cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ) (u : FiniteVolumeJetChart Γ)
    (hu : FiniteVolumeJetChart.Balanced u) (r : ℕ) :
    FiniteVolumeJetChart.Balanced (finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u r) := by
  classical
  cases r with
  | zero => intro k a ha x; rfl
  | succ r =>
    simp only [finiteVolumeBBFGridOrderChart, finiteVolumeBBFCanonicalChart]
    apply FiniteVolumeJetChart.balanced_finset_sum
    intro f _
    simp only [finiteVolumeBBFColorChartSum, finiteVolumeBBFCanonicalChart]
    apply FiniteVolumeJetChart.balanced_finset_sum
    intro i _
    apply JetKernelOneStepColorDatum.quotientChart_balanced
    · intro l m hn
      simp only [finiteVolumeJetBBFUnitPairing] at hn
      split at hn
      · rename_i h
        simp [jetKernelOneStepColorCharge, h.1, h.2.1]
      · contradiction
    · exact fun _ => hu

/-- Balance propagates from the shifted-grid initial interaction and
local corrections to the entire assembled chart history. -/
theorem finiteVolumeBBFGridChartHistory_balanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (ζ : ℕ → ℂ) (A : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ)
    (hA : ∀ j, FiniteVolumeJetChart.Balanced (A j)) (hU₀ : FiniteVolumeJetChart.Balanced U₀) (j : ℕ) :
    FiniteVolumeJetChart.Balanced (finiteVolumeBBFGridChartHistory Γ d τ g κ ρ s cΓ hρ hs ζ A U₀ j) := by
  induction j with
  | zero => exact hU₀
  | succ j ih =>
    apply FiniteVolumeJetChart.balanced_tsum
    intro r
    exact finiteVolumeBBFGridOrderChart_balanced Γ d τ (g j) κ ρ (s j) (cΓ j) hρ (hs j)
      (ζ j) _ (FiniteVolumeJetChart.Balanced.add ih (hA j)) r

end TiltedIsing.Impl.RG
