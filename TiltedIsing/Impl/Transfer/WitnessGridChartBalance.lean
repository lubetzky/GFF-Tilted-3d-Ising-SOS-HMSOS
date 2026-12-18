-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.JetKernelOneStepCarrier
import Mathlib.Tactic

/-! # Color balance of the shifted-grid chart integration -/

public section
open Classical
namespace TiltedIsing.Impl.Transfer
open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Zero coefficients in all sectors of nonzero color charge. The
condition is independent of the weights used to encode the chart. -/
@[expose] def WitnessGridChartBalanced {Γ : AddSubgroup (ℤ × ℤ)}
    (U : FiniteVolumeJetChart Γ) : Prop :=
  ∀ n (a : Fin (n + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (a i).1) →
    ∀ x, U ⟨n, a, x⟩ = 0

theorem witnessGridChartBalanced_iff_decode
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (U : FiniteVolumeJetChart Γ) :
    WitnessGridChartBalanced U ↔
      ∀ n (a : Fin (n + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (a i).1) →
        ∀ x, finiteVolumeJetChartDecode Γ κ ρ s U n a x = 0 := by
  have hw (i : FiniteVolumeJetIndex Γ) :
      (finiteVolumeJetChartWeight Γ κ ρ s i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs i).ne'
  simp only [WitnessGridChartBalanced, finiteVolumeJetChartDecode, div_eq_zero_iff, hw, or_false]

theorem WitnessGridChartBalanced.add {Γ : AddSubgroup (ℤ × ℤ)}
    {U V : FiniteVolumeJetChart Γ} (hU : WitnessGridChartBalanced U)
    (hV : WitnessGridChartBalanced V) : WitnessGridChartBalanced (U + V) := by
  intro n a ha x
  rw [lp.coeFn_add, Pi.add_apply, hU n a ha x, hV n a ha x, add_zero]

/-- Both the bulk chart and the prescribed correction inherit the
color balance of their underlying planar jet kernel. -/
theorem witnessGridChart_periodizedChart_balanced
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n a i γ, ‖τ n a i γ‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s) :
    WitnessGridChartBalanced (V.periodizedChart Γ τ hτ κ ρ s hκ hρ hs hV) := by
  apply (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs _).mpr
  rw [JetKernel.periodizedChart, finiteVolumeJetChartDecode_encode]
  intro n a ha x
  have hz (z : Fin (n + 2) → ℤ × ℤ) : V.value (n + 2) a z = 0 :=
    V.support (n + 2) a (fun h => ha h.2.2) z
  simp [JetKernel.periodizedRelativeRow, finiteVolumeRelativePeriodization, hz]

private theorem quotientInput_balanced
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ s : ℝ) (u : Fin r → FiniteVolumeJetChart Γ)
    (hu : ∀ i, WitnessGridChartBalanced (u i))
    (i : Fin r) (a : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → Q[Γ])
    (ha : d.quotientInput Γ τ κ s u i a x ≠ 0) :
    ∑ j, jetKernelOneStepColorCharge (a j) = 0 := by
  let e := (finCongr (d.length i)).symm
  have hb : InfraredBalancedLabels (fun j => (a (e j)).1) := by
    by_contra hn
    apply ha
    have hz : ∀ y, u i ⟨d.degree i, a ∘ Fin.cast (d.length i).symm, y⟩ = 0 :=
      hu i _ _ hn
    unfold JetKernelOneStepColorDatum.quotientInput finiteVolumeBBFRescaledInput
    dsimp only
    split_ifs
    · rw [hz, mul_zero, zero_mul]
    · rfl
  have h := (jetKernelOneStep_balanced_iff_charge (a ∘ e)).mp hb
  rw [← e.sum_comp (fun j => jetKernelOneStepColorCharge (a j))]
  exact h

private theorem rescaledDatumChart_balanced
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
    WitnessGridChartBalanced (finiteVolumeBBFRescaledDatumChart Γ τ κ ρ s cΓ hρ hs ζ hn a g K) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  apply (witnessGridChartBalanced_iff_decode Γ κ ρ (s / 2) hρ (half_pos hs) _).mpr
  change ∀ l α, ¬ InfraredBalancedLabels (fun i => (α i).1) → ∀ x,
    finiteVolumeJetChartDecode Γ κ ρ (s / 2)
      (finiteVolumeJetChartOfDegree Γ κ ρ (s / 2) hρ (half_pos hs) k
        (finiteVolumeBBFRescaledOutput Γ τ ρ s cΓ ζ a g K)) l α x = 0
  rw [finiteVolumeJetChartOfDegree_decode]
  intro l α hα x
  by_cases h : k = l
  · subst l
    have hcharged : ∑ i, jetKernelOneStepColorCharge (α i) ≠ 0 :=
      fun hzero => hα ((jetKernelOneStep_balanced_iff_charge α).mpr hzero)
    simp only [finiteVolumeJetRowsOfDegree, dite_eq_left True.intro, finiteVolumeBBFRescaledOutput,
      jetKernelOneStepNormalizedContraction,
      jetKernelOneStepContraction_charge_support a heven g jetKernelOneStepColorCharge hg K hK
        α (Fin.cons 0 x) hcharged, mul_zero]
  · simp [finiteVolumeJetRowsOfDegree, h]

/-- The actual capped shifted-grid integration preserves color balance.
For every selected term the contracted pairs cancel their color charges. -/
theorem witnessGridChart_step_balanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (hsum : Summable (finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ U)) :
    WitnessGridChartBalanced (∑' r, finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ U r) := by
  intro n α hα x
  let S := finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ U
  let ev := lp.evalCLM ℂ (fun _ : FiniteVolumeJetIndex Γ => ℂ) 1 ⟨n, α, x⟩
  let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s)
  have hJ (l m : JetLeg × Q[Γ]) (h : J l m ≠ 0) :
      jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0 := by
    unfold J finiteVolumeJetBBFUnitPairing at h
    dsimp only at h
    split_ifs at h with hp
    · simp [jetKernelOneStepColorCharge, hp.1, hp.2.1]
    · exact (h rfl).elim
  have hdatum {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1)) :
      WitnessGridChartBalanced (a.quotientChart Γ τ κ ρ s cΓ hρ hs ζ J (fun _ => U)) :=
    rescaledDatumChart_balanced Γ τ κ ρ s cΓ hρ hs ζ a.nonconstant a.family
      (fun i => (a.length i).symm ▸ a.even i) J hJ (a.quotientInput Γ τ κ s (fun _ => U))
      (quotientInput_balanced a Γ τ κ s (fun _ => U) (fun _ => hU))
  change ev (∑' r, S r) = 0
  rw [ev.map_tsum hsum]
  have hterm (r : ℕ) : ev (S r) = 0 := by
    cases r with
    | zero => exact ev.map_zero
    | succ r =>
      simp only [S, finiteVolumeBBFGridOrderChart, finiteVolumeBBFColorChartSum,
        finiteVolumeBBFCanonicalChart, map_sum]
      apply Finset.sum_eq_zero
      intro f _
      apply Finset.sum_eq_zero
      intro i _
      exact hdatum _ n α hα x
  change (∑' r, ev (S r)) = 0
  simp only [hterm, tsum_zero]

/-- The exterior alternating projection does not create unbalanced rows. -/
theorem witnessGridChart_alternating_balanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U) :
    WitnessGridChartBalanced (witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs U) := by
  apply (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs _).mpr
  rw [witnessGridChartAlternating_decode]
  intro n a ha x
  have hu := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
  have hz (σ : Equiv.Perm (Fin (n + 2))) (y : Fin (n + 1) → Q[Γ]) :
      finiteVolumeJetChartDecode Γ κ ρ s U n (a ∘ σ) y = 0 :=
    hu n _ (fun hb => ha ((jetBalanced_comp a σ).mp hb)) y
  simp [finiteVolumeBBFAlternatingRow, hz]

end TiltedIsing.Impl.Transfer
