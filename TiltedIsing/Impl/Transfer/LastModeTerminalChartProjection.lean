-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeTerminalChartReadout
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import Mathlib.Tactic

/-! # Exact restriction of the terminal chart to its active fields -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped BigOperators Classical FirstSourceGaussianBanach

private theorem lastMode_terminalWedge_eq_zero_of_degree {f k : ℕ} (hf : 2 * k < f)
    (v : Fin f → GeneratorSpace k) :
    ExteriorAlgebra.ιMulti ℂ f v = 0 := by
  apply (monomialBasis k).repr.injective
  ext I
  rw [map_zero, Finsupp.zero_apply]
  have hI : I.card ≤ 2 * k := by simpa using (Finset.card_le_univ (s := I))
  exact monomialBasis_repr_eq_zero_of_mem_exteriorPower _
    (ExteriorAlgebra.ιMulti_range ℂ f ⟨v, rfl⟩) I (by omega)

/-- The terminal readout of a balanced chart can be computed using just
the labels of active fermions. Killing the other generators before or
after evaluating the chart gives the same polynomial. The upper limit on
the degrees is the dimension of the terminal carrier, and the remaining
terms use the same ordered symbols and factorials (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalChart_project_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {d k : ℕ}
    (hk : k ≤ d) {M : Type*} [Fintype M] (active : Finset M)
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (ψ : M → GeneratorSpace d) (f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace k)
    (hkill : ∀ a ∉ active, f (ψ a) = 0)
    (weight : ℕ → ℂ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U) :
    let K := finiteVolumeJetChartDecode Γ κ ρ s U
    ExteriorAlgebra.map f (finiteVolumeJetRowPolynomial Γ p α q ψ weight K) =
      ∑ j : Fin k, ∑ a : Fin (2 * (j.val + 1)) → ↥active,
        if InfraredReciprocalMomentum
          (∑ i, infraredPhysicalMomenta p (α ∘ Subtype.val ∘ a) (q ∘ Subtype.val ∘ a) i) then
          (weight (2 * j.val) *
            finiteVolumeJetRowSymbol Γ K (2 * j.val) (α ∘ Subtype.val ∘ a) (q ∘ Subtype.val ∘ a)) •
            ExteriorAlgebra.ιMulti ℂ (2 * (j.val + 1)) (f ∘ ψ ∘ Subtype.val ∘ a)
        else 0 := by
  classical
  intro K
  have hbal := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
  let term (n : ℕ) (a : Fin (n + 2) → M) : Algebra k :=
    if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p (α ∘ a) (q ∘ a) i) then
      (weight n * finiteVolumeJetRowSymbol Γ K n (α ∘ a) (q ∘ a)) •
        ExteriorAlgebra.ιMulti ℂ (n + 2) (f ∘ ψ ∘ a)
    else 0
  have hmap (n : ℕ) (a : Fin (n + 2) → M) :
      ExteriorAlgebra.map f
        (if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p (α ∘ a) (q ∘ a) i) then
          (weight n * finiteVolumeJetRowSymbol Γ K n (α ∘ a) (q ∘ a)) •
            ExteriorAlgebra.ιMulti ℂ (n + 2) (ψ ∘ a)
        else 0) = term n a := by
    unfold term
    split_ifs <;> simp only [map_smul, ExteriorAlgebra.map_apply_ιMulti, map_zero]
  have hlarge (n : ℕ) (hn : 2 * k ≤ n) (a : Fin (n + 2) → M) : term n a = 0 := by
    unfold term
    split_ifs with h
    · rw [lastMode_terminalWedge_eq_zero_of_degree (by omega), smul_zero]
    · rfl
  have hodd (n : ℕ) (hn : ¬Even n) (a : Fin (n + 2) → M) : term n a = 0 := by
    have ha : ¬InfraredBalancedLabels (α ∘ a) := by
      intro ha
      obtain ⟨r, hr⟩ := infraredBalancedLabels_even _ ha
      exact hn ⟨r - 1, by omega⟩
    have hz : finiteVolumeJetRowSymbol Γ K n (α ∘ a) (q ∘ a) = 0 := by
      unfold finiteVolumeJetRowSymbol
      apply Finset.sum_eq_zero
      intro μ _
      -- Every coefficient of the unbalanced ordered row vanishes.
      have hz' (x : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) :
          K n (fun i => ((α ∘ a) i, μ i)) x = 0 := hbal n _ ha x
      simp only [hz', zero_mul, tsum_zero]
    unfold term
    simp [hz]
  have houtside (n : ℕ) (a : Fin (n + 2) → M) (h : ¬ ∀ i, a i ∈ active) : term n a = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp h
    unfold term
    split_ifs with hmomentum
    · rw [AlternatingMap.map_coord_zero _ i (hkill (a i) hi), smul_zero]
    · rfl
  have hactive (n : ℕ) :
      (∑ a : Fin (n + 2) → M, term n a) =
        ∑ a : Fin (n + 2) → ↥active, term n (Subtype.val ∘ a) := by
    rw [← Finset.sum_filter_of_ne (p := fun a => ∀ i, a i ∈ active)
      (fun a _ hn => by
        by_contra ha
        exact hn (houtside n a ha))]
    refine Finset.sum_bij (fun a ha i => ⟨a i, (Finset.mem_filter.mp ha).2 i⟩) ?_ ?_ ?_ ?_
    · exact fun _ _ => Finset.mem_univ _
    · intro a _ b _ h
      exact funext fun i => congrArg Subtype.val (congrFun h i)
    · intro b _
      exact ⟨Subtype.val ∘ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (b i).property⟩,
        funext fun _ => Subtype.ext rfl⟩
    · exact fun _ _ => rfl
  have hdegree :
      (∑ n ∈ Finset.range (2 * d), ∑ a : Fin (n + 2) → M, term n a) =
        ∑ j : Fin k, ∑ a : Fin (2 * j.val + 2) → M, term (2 * j.val) a := by
    let degrees := Finset.univ.image (fun j : Fin k => 2 * j.val)
    have hsubset : degrees ⊆ Finset.range (2 * d) := by
      intro n hn
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsubset]
    · rw [Finset.sum_image]
      intro i _ j _ h
      change 2 * i.val = 2 * j.val at h
      exact Fin.ext (by omega)
    · intro n _ hn
      apply Finset.sum_eq_zero
      intro a _
      by_cases hn' : 2 * k ≤ n
      · exact hlarge n hn' a
      · apply hodd n ?_ a
        rintro ⟨r, hr⟩
        exact hn (Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, by change 2 * r = n; omega⟩)
  unfold finiteVolumeJetRowPolynomial
  simp only [map_sum, hmap]
  rw [hdegree]
  simp only [hactive]
  rfl

/-- The terminal projection of the actual ordered-chart readout is
bounded by its chart norm. The constant is common when the terminal
table, adapted momenta, shape, and stopping scale have uniform caps
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalChart_project_le
    (b m : ℕ) (H lo hi L ρ : ℝ) (hlo : 0 < lo) (hL : 1 ≤ L) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : RGTorusShape) (s κ : ℝ), rgTorusShapeNorm T ≤ H →
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi → 0 ≤ κ →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (U : FiniteVolumeJetChart Γ) (p : Fin 2 → ℝ × ℝ) {d k : ℕ},
        k ≤ d → k ≤ b → WitnessGridChartBalanced U →
      ∀ (M : Type) [Fintype M] (active : Finset M), active.card ≤ m →
      ∀ (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → GeneratorSpace d)
        (f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace k),
      (∀ a ∉ active, f (ψ a) = 0) →
      (∀ v ∈ active, ∀ a, |jetMomentumCoordinate (q v) a| ≤ L * s) →
      (∀ v ∈ active, (∑ a, ‖f (ψ v) a‖) ≤ Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)) →
      let weight (n : ℕ) := (rgTorusVolume T : ℂ) / ((n + 2).factorial : ℂ)
      ‖ExteriorAlgebra.map f
        (finiteVolumeJetRowPolynomial Γ p α q ψ weight (finiteVolumeJetChartDecode Γ κ ρ s U))‖ ≤
        B * ‖U‖ := by
  obtain ⟨B, hB₀, hB⟩ := lastMode_terminalChartReadout_le b m H lo hi L ρ hlo hL hρ
  refine ⟨B, hB₀, ?_⟩
  intro T s κ hshape hstop htop hκ Γ _ U p d k hkd hkb hU M _ active hcard
    α q ψ f hkill hq hψ weight
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hs : 0 < s := pos_of_mul_pos_right (hlo.trans_le hstop) hN.le
  rw [lastMode_terminalChart_project_eq Γ hkd active p α q ψ f hkill weight κ ρ s hρ hs U hU]
  have h := hB T s κ hshape hstop htop hκ Γ U p k hkb (↥active)
    (by simpa using hcard) (α ∘ Subtype.val) (q ∘ Subtype.val)
    (f ∘ ψ ∘ Subtype.val) (fun v a => hq _ v.property a) (fun v => hψ _ v.property)
  simpa only [ite_smul, zero_smul, weight, Function.comp_assoc, Nat.mul_add, Nat.mul_one] using h

end TiltedIsing.Impl.Transfer
