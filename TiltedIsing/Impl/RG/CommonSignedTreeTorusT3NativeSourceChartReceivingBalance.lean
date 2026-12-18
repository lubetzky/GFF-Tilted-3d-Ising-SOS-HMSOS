-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternating
import TiltedIsing.Impl.RG.JetKernelOneStepConservation
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import Mathlib.Tactic

/-! # Charge support of the sourced receiving chart -/

public section

namespace TiltedIsing.Impl.RG

open Classical Transfer
open scoped ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sourcedBBFRescaledDatumChart_decode_unbalanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m r q k n : ℕ}
    (e : Fin m → Q[Γ]) (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (hk : 2 ≤ k) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + k))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (hg : ∀ l m, g l m ≠ 0 → jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i α x, K i α x ≠ 0 → ∑ j, jetKernelOneStepColorCharge (α j) = 0)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ])
    (hα : ¬ InfraredBalancedLabels (fun j => (α j).1)) :
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
      (sourcedBBFRescaledDatumChart Γ e κ ρ s cg hρ hs ζ hk a g K) n α x = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  change sourcedJetChartDecode Γ e 2 κ ρ (s / 2) (sourcedJetChartOfDegree Γ e 2 κ ρ
    (s / 2) hρ (by positivity) l (sourcedBBFRescaledOutput Γ ρ s cg ζ a g K)) n α x = 0
  rw [sourcedJetChartOfDegree_decode]
  by_cases heq : l = n
  · subst l
    simp only [sourcedJetRowsOfDegree, dite_true, sourcedBBFRescaledOutput,
      jetKernelOneStepNormalizedContraction]
    rw [jetKernelOneStepContraction_charge_support a heven g jetKernelOneStepColorCharge hg K hK
      α x (fun h => hα ((jetKernelOneStep_balanced_iff_charge α).mpr h)),
      mul_zero, mul_zero]
  · simp [sourcedJetRowsOfDegree, heq]

/-- At every connected order the mixed bulk and sourced inputs retain
black–white balance after contraction in the absolute receiving chart. -/
theorem sourcedBBFGridOrderChart_decode_unbalanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m r n : ℕ} (cap : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → Q[Γ])
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (hg : ∀ l m, g l m ≠ 0 → jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0)
    (c : Fin (r + 1) → SourcedBBFChild Γ)
    (hc : ∀ i, match c i with
      | .bulk b => WitnessGridChartBalanced b
      | .sourced _ _ u => ∀ k (a : Fin (k + 2) → JetLeg),
          ¬ InfraredBalancedLabels (fun j => (a j).1) → ∀ x, u ⟨k, a, x⟩ = 0)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ])
    (hα : ¬ InfraredBalancedLabels (fun j => (α j).1)) :
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
      (sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ g c) n α x = 0 := by
  let p : SourcedJetIndex Γ := ⟨n, α, x⟩
  have hw : (sourcedJetChartWeight Γ e 2 κ ρ (s / 2) p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sourcedJetChartWeight_pos Γ e 2 κ ρ (s / 2) hρ (half_pos hs) p).ne'
  have decode_zero (v : SourcedJetChart Γ) :
      sourcedJetChartDecode Γ e 2 κ ρ (s / 2) v n α x = 0 ↔ v p = 0 := by
    simp only [sourcedJetChartDecode, div_eq_zero_iff, p, hw, or_false]
  rw [decode_zero]
  simp only [sourcedBBFGridOrderChart, sourcedBBFColorChartSum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun i _ => ?_
  let dg := fun j => (f j).val
  let d := jetKernelOneStepDatumOfFiber (by omega) dg i.1.val i.2.1 i.2.2
  change (d.sourcedChart Γ τ e κ ρ s cg hρ hs ζ g c) p = 0
  apply (decode_zero _).mp
  apply sourcedBBFRescaledDatumChart_decode_unbalanced Γ e κ ρ s cg hρ hs ζ d.nonconstant d.family
    (fun i => (d.length i).symm ▸ d.even i) g hg _ ?_ α x hα
  intro i a y hne
  let a' := a ∘ Fin.cast (d.length i).symm
  have hBalanced : InfraredBalancedLabels (fun j => (a' j).1) := by
    by_contra h
    apply hne
    change (c i).kernel τ κ s (d.degree i) (d.color i) (d.length i) a y = 0
    have hi := hc i
    cases hChild : c i with
    | bulk b =>
      simp only [hChild] at hi ⊢
      simp only [SourcedBBFChild.kernel, SourcedBBFChild.input, finiteVolumeBBFRescaledInput]
      split_ifs
      · rw [hi _ a' h, mul_zero, zero_mul]
      · rfl
    | sourced arity sources u =>
      simp only [hChild] at hi ⊢
      simp only [SourcedBBFChild.kernel, SourcedBBFChild.input, sourcedBBFRescaledInput]
      split_ifs
      · rw [hi _ a' h, mul_zero]
      · rfl
  have hsum := (jetKernelOneStep_balanced_iff_charge a').mp hBalanced
  change (∑ j, (jetKernelOneStepColorCharge ∘ a) ((finCongr (d.length i).symm) j)) = 0 at hsum
  rwa [Equiv.sum_comp] at hsum

/-- The centered connected series and the transported correction preserve
the same charge support at the receiving scale. -/
theorem sourcedBBFGridOrderChart_centered_tsum_sub_halfCarry_decode_unbalanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m cap n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → Q[Γ])
    (κ ρ s cg : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (hg : ∀ l m, g l m ≠ 0 → jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0)
    (b : FiniteVolumeJetChart Γ) (u loc : SourcedJetChart Γ)
    (hb : WitnessGridChartBalanced b)
    (hu : ∀ k (a : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (a j).1) →
      ∀ x, u ⟨k, a, x⟩ = 0)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ])
    (hα : ¬ InfraredBalancedLabels (fun j => (α j).1))
    (hLoc : sourcedJetChartDecode Γ e 2 κ ρ s loc n α x = 0) :
    let orders (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ g
        (fun i => if a i then .sourced m e u else .bulk b)
    Summable orders →
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
      ((∑' r, orders r) - sourcedJetHalfCarry Γ e 2 κ ρ s hκ hρ hs loc) n α x = 0 := by
  intro orders hOrders
  let p : SourcedJetIndex Γ := ⟨n, α, x⟩
  letI normIndex : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let L : SourcedJetChart Γ →L[ℂ] ℂ :=
    (sourcedJetChartWeight Γ e 2 κ ρ (s / 2) p : ℂ)⁻¹ •
      lp.evalCLM ℂ (fun _ : SourcedJetIndex Γ => ℂ) 1 p
  have hDec (v : SourcedJetChart Γ) :
      L v = sourcedJetChartDecode Γ e 2 κ ρ (s / 2) v n α x := by
    let w : ℂ := sourcedJetChartWeight Γ e 2 κ ρ (s / 2) p
    change w⁻¹ * v p = v p / w
    exact (div_eq_inv_mul _ _).symm
  have hEach (r : ℕ) : L (orders r) = 0 := by
    dsimp only [orders]
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hDec]
    apply sourcedBBFGridOrderChart_decode_unbalanced Γ cap τ e κ ρ s cg hρ hs ζ g hg
      _ ?_ α x hα
    intro i
    cases a i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact hb
    · exact hu
  have hZero : HasSum (fun r => L (orders r)) 0 := by
    simpa only [hEach] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  rw [← hDec, map_sub, (L.hasSum hOrders.hasSum).unique hZero, hDec,
    sourcedJetHalfCarry_decode, hLoc, sub_zero]

/-- The signed permutation average preserves charge support, so it can
be applied after the centered receiving sum. -/
theorem sourcedJetChartAlternating_decode_unbalanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m n : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (v : SourcedJetChart Γ)
    (hv : ∀ a x, ¬ InfraredBalancedLabels (fun j => (a j).1) →
      sourcedJetChartDecode Γ e σ κ ρ s v n a x = 0)
    (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ])
    (ha : ¬ InfraredBalancedLabels (fun j => (a j).1)) :
    sourcedJetChartDecode Γ e σ κ ρ s
      (sourcedJetChartAlternating Γ e σ κ ρ s hρ hs v) n a x = 0 := by
  rw [sourcedJetChartAlternating_decode]
  have hPerm (p : Equiv.Perm (Fin (n + 2))) :
      ¬ InfraredBalancedLabels (fun j => (a (p j)).1) := by
    intro hp
    apply ha
    rw [jetKernelOneStep_balanced_iff_charge] at hp ⊢
    change (∑ j, (jetKernelOneStepColorCharge ∘ a) (p j)) = 0 at hp
    rwa [Equiv.sum_comp] at hp
  have hRow (p : Equiv.Perm (Fin (n + 2))) :
      sourcedJetChartDecode Γ e σ κ ρ s v n (a ∘ p) (x ∘ p) = 0 :=
    hv _ _ (hPerm p)
  simp only [jetKernelOneStepAlternating, hRow, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG
