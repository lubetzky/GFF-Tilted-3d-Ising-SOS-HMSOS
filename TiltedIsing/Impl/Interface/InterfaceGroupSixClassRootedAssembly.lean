-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedAnalysis

/-! # Assembly of the rooted shifted activity bound from the `fat` and `thin` rooted sums

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  The enhanced group activity times `exp(-ζ|footprint|)` is
`exp(c(g) |P(g)| - t E(g))` with `c(g) = 2(κ₀ - ζ)` for `fat` groups and `2(κ₀ - ζ + a)` for `thin`
groups (`|footprint| = 2|P|`); `InterfaceRootedGroupActivityBound` is the sum of the `fat` and the `thin`
rooted sums.  Also the energy-floor estimate `(t/2) d_β/(2B) ≥ β^{2/5}/16` for `t ≥ β/2`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
open scoped InterfaceDiscreteMeasurable
noncomputable section

variable {C₀ : ℕ}

/-- The shifted enhanced activity times `exp(-ζ|footprint|)` of a group, in exponential form
(`|footprint| = 2|P|`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceEnhancedTerm_eq (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (thin : Finset (Finset (InterfaceAtomOf M)) → Prop)
    (ts κ₀ a ζ : ℝ) (g : Finset (Finset (InterfaceAtomOf M))) :
    interfacePerturbedEnhancedGroupActivity
        (fun g => interfaceFaceFootprint (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g))
        interfacePerturbedGroupEnergy thin ts κ₀ a g *
      Real.exp (-ζ * ((interfaceFaceFootprint
        (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)).card : ℝ)) =
    Real.exp ((2 * (κ₀ - ζ) + if thin g then 2 * a else 0) *
      ((mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).card : ℝ) -
      ts * interfacePerturbedGroupEnergy g) := by
  have hE := interfaceWitnessEnlargement_props U β M
  have hcard : (interfaceFaceFootprint (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)).card =
      2 * (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).card :=
    interfaceFaceFootprint_card_of_reference (sosPhysicalImageReference_monotone M)
      (fun q hq => interfaceGroupPattern_mem_reference hE g hq)
  unfold interfacePerturbedEnhancedGroupActivity
  rw [← Real.exp_add, hcard]
  congr 1
  push_cast
  split_ifs <;> ring

/-- **The rooted shifted activity bound from the two rooted sums** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  If the `fat`
and the `thin` exponential sums over finite families of genuine groups through a triangle are bounded
by `ηf` and `ηt`, then `InterfaceRootedGroupActivityBound` holds with `η = ηf + ηt`. -/
theorem interfaceRootedBound_of_sums (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (a γ ζ ηf ηt : ℝ)
    (hfat : ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
      (L : Finset (Finset (Finset (InterfaceAtomOf M)))),
      (∀ g ∈ L, interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g ∧
        ¬ interfaceThinGroup β (interfaceWitnessEnlargement U β M) g ∧
        x ∈ interfaceFaceFootprint (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)) →
      ∑ g ∈ L, Real.exp ((2 * ((2 * (U.normC * Real.exp (-U.normc * β)) + 2 * γ) - ζ)) *
        ((mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).card : ℝ) -
        (β - U.normC * Real.exp (-U.normc * β) - γ) * interfacePerturbedGroupEnergy g) ≤ ηf)
    (hthin : ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
      (L : Finset (Finset (Finset (InterfaceAtomOf M)))),
      (∀ g ∈ L, interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g ∧
        interfaceThinGroup β (interfaceWitnessEnlargement U β M) g ∧
        x ∈ interfaceFaceFootprint (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)) →
      ∑ g ∈ L, Real.exp ((2 * ((2 * (U.normC * Real.exp (-U.normc * β)) + 2 * γ) - ζ) + 2 * a) *
        ((mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).card : ℝ) -
        (β - U.normC * Real.exp (-U.normc * β) - γ) * interfacePerturbedGroupEnergy g) ≤ ηt) :
    InterfaceRootedGroupActivityBound U M (interfaceWitnessEnlargement U β M)
      (interfaceThinGroup β (interfaceWitnessEnlargement U β M)) β a γ ζ (ηf + ηt) := by
  intro L hL x
  set p : Finset (Finset (InterfaceAtomOf M)) → Prop := fun g =>
    interfaceThinGroup β (interfaceWitnessEnlargement U β M) g with hp
  set L' := L.filter (fun g => x ∈ interfaceFaceFootprint
    (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)) with hL'
  have hmem : ∀ g ∈ L', interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g ∧
      x ∈ interfaceFaceFootprint (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g) := by
    intro g hg
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hg
    exact ⟨hL g h1, h2⟩
  rw [← Finset.sum_filter_add_sum_filter_not L' p, add_comm ηf ηt]
  refine add_le_add ?_ ?_
  · -- the thin groups
    refine le_trans (le_of_eq ?_) (hthin x (L'.filter p) ?_)
    · apply Finset.sum_congr rfl
      intro g hg
      have hgp := (Finset.mem_filter.mp hg).2
      rw [interfaceEnhancedTerm_eq U β M _ _ _ _ _ g, if_pos hgp]
    · intro g hg
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hg
      exact ⟨(hmem g h1).1, h2, (hmem g h1).2⟩
  · -- the fat groups
    refine le_trans (le_of_eq ?_) (hfat x (L'.filter fun g => ¬ p g) ?_)
    · apply Finset.sum_congr rfl
      intro g hg
      have hgp := (Finset.mem_filter.mp hg).2
      rw [interfaceEnhancedTerm_eq U β M _ _ _ _ _ g, if_neg hgp, add_zero]
    · intro g hg
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hg
      exact ⟨(hmem g h1).1, h2, (hmem g h1).2⟩

/-- The energy floor of the `thin` envelope: for `β ≥ 1` and `t ≥ β/2`,
`(t/2) · d_β/(2 B_β) ≥ β^{2/5}/16` (`d_β = β^{-1/10}`, `B_β = ⌈√β⌉ ≤ 2√β`). -/
theorem thinFloor_ge {β t : ℝ} (hβ : 1 ≤ β) (ht : β / 2 ≤ t) :
    β ^ (2 / 5 : ℝ) / 16 ≤ (t / 2) * (historyThinThreshold β / (2 * historyBudget β)) := by
  have hβ0 : 0 < β := by linarith
  have hsq : 1 ≤ Real.sqrt β := by rw [Real.one_le_sqrt]; exact hβ
  have hB : historyBudget β ≤ 2 * Real.sqrt β := by
    have := (Nat.ceil_lt_add_one (Real.sqrt_nonneg β)).le
    unfold historyBudget; linarith
  have hBpos := historyBudget_pos hβ0
  have hd : historyThinThreshold β = β ^ (-(1 / 10 : ℝ)) := rfl
  have hsqrt : Real.sqrt β = β ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow β
  have hdpos : 0 < historyThinThreshold β := Real.rpow_pos_of_pos hβ0 _
  have h1 : historyThinThreshold β / (4 * Real.sqrt β) ≤
      historyThinThreshold β / (2 * historyBudget β) := by
    apply div_le_div_of_nonneg_left hdpos.le (by positivity) (by linarith)
  have key : β * historyThinThreshold β / Real.sqrt β = β ^ (2 / 5 : ℝ) := by
    have h3 : β ^ ((1 : ℝ) + -(1 / 10) + -(1 / 2)) =
        β * β ^ (-(1 / 10 : ℝ)) * β ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_add hβ0, Real.rpow_add hβ0, Real.rpow_one]
    rw [hd, hsqrt, div_eq_mul_inv, ← Real.rpow_neg hβ0.le, ← h3]
    congr 1
    norm_num
  have hs0 : 0 < Real.sqrt β := by linarith
  calc β ^ (2 / 5 : ℝ) / 16 = (β / 4) * (historyThinThreshold β / (4 * Real.sqrt β)) := by
        rw [← key]; field_simp; ring
    _ ≤ (t / 2) * (historyThinThreshold β / (2 * historyBudget β)) :=
        mul_le_mul (by linarith) h1 (by positivity) (by linarith)

end
end TiltedIsing.Impl.Interface
