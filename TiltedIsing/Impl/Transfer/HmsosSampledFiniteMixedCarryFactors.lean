-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedMeasuredInputs
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedSelectedFactor
import Mathlib.Tactic

/-! # Signed carried defects with a marked child on the measured grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledMixed_prod_split
    {I W : Type*} [Fintype I] (p : I → Bool × W) (u k : W → ℂ) :
    (∏ i, if (p i).1 then k (p i).2 else u (p i).2) =
      (∏ i with (p i).1 = false, u (p i).2) *
        (∏ i with (p i).1 = true, k (p i).2) := by
  classical
  let f (i : I) := if (p i).1 then k (p i).2 else u (p i).2
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => (p i).1 = false) f]
  have hb (i : I) : ¬ (p i).1 = false ↔ (p i).1 = true := by cases (p i).1 <;> simp
  simp_rw [hb]
  congr 1
  · exact Finset.prod_congr rfl (fun i hi => by
      simp [(Finset.mem_filter.mp hi).2, f])
  · exact Finset.prod_congr rfl (fun i hi => by
      simp [(Finset.mem_filter.mp hi).2, f])

/-- For the same Wick selection, subtracting the zero-source row on
each side cancels every all-ordinary assignment. The ordinary
difference is multiplied by a product with at least one marked child
on the planar side (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_twoEndpointProducts_sub
    {I W : Type*} [Fintype I] (p : I → Bool × W) (U V K P : W → ℂ) :
    let prod (u k : W → ℂ) := ∏ i, if (p i).1 then k (p i).2 else u (p i).2
    let ordinary (u : W → ℂ) := ∏ i with (p i).1 = false, u (p i).2
    let marked (k : W → ℂ) := ∏ i with (p i).1 = true, k (p i).2
    (prod U K - prod U 0) - (prod V P - prod V 0) =
      if ∃ i, (p i).1 = true then
        ordinary U * (marked K - marked P) + (ordinary U - ordinary V) * marked P
      else 0 := by
  classical
  intro prod ordinary marked
  have he (u k : W → ℂ) : prod u k = ordinary u * marked k :=
    sampledMixed_prod_split p u k
  simp only [he]
  by_cases hp : ∃ i, (p i).1 = true
  · rw [ite_eq_left hp]
    obtain ⟨i, hi⟩ := hp
    have hzero : marked 0 = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) rfl
    rw [hzero]
    ring
  · rw [ite_eq_right hp]
    have hempty : (Finset.univ.filter (fun i : I => (p i).1 = true)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun i _ h => hp ⟨i, h⟩)
    simp [marked, hempty]

set_option backward.isDefEq.respectTransparency false in
/-- Separate the carried marked and ordinary differences in the actual
grid row using the quotient covariance for both endpoint assignments.
The winding comparison can use the intermediate row on the right
without changing any retained set, position, sign or Wick factor
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridOrderRow_carried_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K V P : HmsosSampledShellAbsoluteWord Γ d → ℂ) (r : ℕ)
    (q : HmsosSampledShellAbsoluteWord Γ d) :
    let W := HmsosSampledShellAbsoluteWord Γ d
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l =>
      ∑ a, finiteVolumeBBFGridBlack Γ τ (site i) (grid a) * G.eigenvalue j a *
        finiteVolumeBBFGridWhite Γ τ (site l) (grid a)
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let slot (x : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ x)
    let word (p : Bool × W) := List.ofFn p.2.2
    let O (p : W) := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U 0 (false, p)
    let row k := hmsosSampledShell_gridOrderRow Γ τ grid site G j κ ρ s U k r q
    let reference k := hmsosSampledShell_orderAbsoluteRow Γ C word
      (fun p => if p.1 then k p.2 else V p.2) black slot slot r q
    let carried (p : Fin (r + 1) → Bool × W) :=
      let ordinary (u : W → ℂ) := ∏ i with (p i).1 = false, u (p i).2
      let marked (k : W → ℂ) := ∏ i with (p i).1 = true, k (p i).2
      if ∃ i, (p i).1 = true then
        ordinary O * (marked K - marked P) + (ordinary O - ordinary V) * marked P
      else 0
    (row K - row 0) - (reference P - reference 0) =
      ∑ p : Fin (r + 1) → Bool × W,
        ∑ S : Finset (Fin (Fintype.card (FirstTreeInputSlot (word ∘ p)))),
          ((r + 1).factorial : ℂ)⁻¹ * carried p *
            hmsosSampledShell_selectedWordFactor Γ (word ∘ p) C black slot slot S q := by
  classical
  intro W C black slot word O row reference carried
  have he (k : W → ℂ) : row k = hmsosSampledShell_orderAbsoluteRow Γ C word
      (fun p => if p.1 then k p.2 else O p.2) black slot slot r q := by
    rw [show row k = hmsosSampledShell_gridOrderRow Γ τ grid site G j κ ρ s U k r q from rfl,
      hmsosSampledShell_gridOrderRow_eq_completeInputs Γ τ grid site G j κ ρ s hρ hs U hU]
    rfl
  rw [he K, he 0]
  dsimp only [reference]
  rw [hmsosSampledShell_orderAbsoluteRow_sub_eq_selectedFactors,
    hmsosSampledShell_orderAbsoluteRow_sub_eq_selectedFactors, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [← sub_mul, ← mul_sub]
  have hcarry := hmsosSampledShell_twoEndpointProducts_sub p O V K P
  dsimp only at hcarry
  exact congrArg (fun z => ((r + 1).factorial : ℂ)⁻¹ * z *
    hmsosSampledShell_selectedWordFactor Γ (word ∘ p) C black slot slot S q)
    (by
      by_cases hp : ∃ i, (p i).1 = true
      · simpa only [carried, ite_eq_left hp] using hcarry
      · simpa only [carried, ite_eq_right hp] using hcarry)

end TiltedIsing.Impl.Transfer

end
