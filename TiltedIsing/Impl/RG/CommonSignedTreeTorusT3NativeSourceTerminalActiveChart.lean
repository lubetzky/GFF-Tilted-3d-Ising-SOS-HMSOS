-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalMixed
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import TiltedIsing.Impl.Grassmann.ExpAdd

/-! # Active-mode truncation of absolute sourced rows -/

public section

open Classical
namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Transfer

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem activeProjection_factor {m d : ℕ} (I : Fin m ↪ Fin d) :
    let ins := firstStepGaussianLinearGeneratorMap
      (fun i j => if I i = j then 1 else 0) (fun i j => if I i = j then 1 else 0)
    ins.comp (lastModeGridRestriction I) =
      finiteVolumeActiveModeProjection (Finset.univ.image I) := by
  intro ins
  have hinj (i j : Fin m) : I i = I j ↔ i = j := I.injective.eq_iff
  apply (Pi.basisFun ℂ (Fin (2 * d))).ext
  intro j
  obtain ⟨i | i, rfl⟩ := (colorSumEquiv d).surjective j
  · rw [Pi.basisFun_apply, colorSumEquiv_inl]
    change ins (lastModeGridRestriction I (blackVector i)) =
      finiteVolumeActiveModeProjection (Finset.univ.image I) (blackVector i)
    rw [finiteVolumeActiveModeProjection_black]
    by_cases h : i ∈ Set.range I
    · obtain ⟨k, rfl⟩ := h
      simp [ins, lastModeGridRestriction, hinj, Finset.mem_image_of_mem]
    · have hn (k : Fin m) : I k ≠ i := fun he => h ⟨k, he⟩
      have hm : i ∉ Finset.univ.image I := fun hi =>
        let ⟨k, _, hk⟩ := Finset.mem_image.mp hi
        hn k hk
      simp [lastModeGridRestriction, hm, hn]
  · rw [Pi.basisFun_apply, colorSumEquiv_inr]
    change ins (lastModeGridRestriction I (whiteVector i)) =
      finiteVolumeActiveModeProjection (Finset.univ.image I) (whiteVector i)
    rw [finiteVolumeActiveModeProjection_white]
    by_cases h : i ∈ Set.range I
    · obtain ⟨k, rfl⟩ := h
      simp [ins, lastModeGridRestriction, hinj, Finset.mem_image_of_mem]
    · have hn (k : Fin m) : I k ≠ i := fun he => h ⟨k, he⟩
      have hm : i ∉ Finset.univ.image I := fun hi =>
        let ⟨k, _, hk⟩ := Finset.mem_image.mp hi
        hn k hk
      simp [lastModeGridRestriction, hm, hn]

/-- The D2 active projection kills wedges above twice the active mode count. -/
theorem sourcedTerminal_project_wedge_eq_zero {m d n : ℕ}
    (I : Fin m ↪ Fin d) (hn : 2 * m < n) (w : Fin n → GeneratorSpace d) :
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
      (ExteriorAlgebra.ιMulti ℂ n w) = 0 := by
  rw [← activeProjection_factor I, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    ExteriorAlgebra.map_apply_ιMulti]
  suffices hz : ExteriorAlgebra.ιMulti ℂ n ((lastModeGridRestriction I) ∘ w) = 0 by
    rw [hz, map_zero]
  apply (monomialBasis m).repr.injective
  ext U
  rw [map_zero, Finsupp.zero_apply]
  have hU : U.card ≤ 2 * m := by simpa using Finset.card_le_univ (s := U)
  exact monomialBasis_repr_eq_zero_of_mem_exteriorPower _
    (ExteriorAlgebra.ιMulti_range ℂ n ⟨_, rfl⟩) U (by omega)

/-- An active set of size `m + 2` sees only the balanced degrees in D2.
The coefficient and the ordered wedge remain paired throughout. -/
theorem sourcedTerminal_project_balanced_sum {Γ : AddSubgroup (ℤ × ℤ)} [Fintype Q[Γ]]
    {d m : ℕ} (I : Fin (m + 2) ↪ Fin d)
    (K : SourcedJetRows Γ) (ψ : JetLeg → Q[Γ] → GeneratorSpace d) :
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
    project (∑ k : Fin d, ∑ i : SourcedTerminalBalancedRow Γ k.val,
      (K (2 * k.val) i.val.1 i.val.2 / ((2 * k.val + 2).factorial : ℂ)) •
        ExteriorAlgebra.ιMulti ℂ (2 * k.val + 2) (fun j => ψ (i.val.1 j) (i.val.2 j))) =
    project (∑ k : Fin (m + 2), ∑ i : SourcedTerminalBalancedRow Γ k.val,
      (K (2 * k.val) i.val.1 i.val.2 / ((2 * k.val + 2).factorial : ℂ)) •
        ExteriorAlgebra.ιMulti ℂ (2 * k.val + 2) (fun j => ψ (i.val.1 j) (i.val.2 j))) := by
  intro project
  have hm : m + 2 ≤ d := by
    simpa using Fintype.card_le_of_injective I I.injective
  let term (k : ℕ) :=
    ∑ i : SourcedTerminalBalancedRow Γ k,
      (K (2 * k) i.val.1 i.val.2 / ((2 * k + 2).factorial : ℂ)) •
        project (ExteriorAlgebra.ιMulti ℂ (2 * k + 2) (fun j => ψ (i.val.1 j) (i.val.2 j)))
  simp only [map_sum, map_smul]
  change (∑ k : Fin d, term k.val) = ∑ k : Fin (m + 2), term k.val
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
  intro k _ hk
  have hk' : m + 2 ≤ k := by simpa using hk
  apply Finset.sum_eq_zero
  intro i _
  rw [sourcedTerminal_project_wedge_eq_zero I (by omega), smul_zero]

/-- A full terminal chart readout and its dimension-two norm give the
balanced finite rows and polynomial equality required by D2. -/
theorem sourcedTerminal_project_rows_D2_of_chart
    (b' : ℕ) (ρ C : ℝ) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ),
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (e : Fin m₀ → Q[Γ])
        (κ s : ℝ), 0 ≤ κ → 0 < s →
      ∀ (u : SourcedJetChart Γ), ‖u‖ ≤ C * s ^ (-(3 / 2 : ℝ)) →
      ∀ {d m : ℕ} (I : Fin (m + 2) ↪ Fin d), m ≤ b' →
      ∀ (P : Algebra d) (ψ : JetLeg → Q[Γ] → GeneratorSpace d),
      let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
      let K := sourcedJetChartDecode Γ e 2 κ ρ s u
      let coeff (k : ℕ) (i : SourcedTerminalBalancedRow Γ k) :=
        K (2 * k) i.val.1 i.val.2 / ((2 * k + 2).factorial : ℂ)
      let term (k : ℕ) :=
        ∑ i : SourcedTerminalBalancedRow Γ k, coeff k i •
          ExteriorAlgebra.ιMulti ℂ (2 * k + 2) (fun j => ψ (i.val.1 j) (i.val.2 j))
      project P = project (∑ k : Fin d, term k.val) →
      project P = project (∑ k : Fin (m + 2), term k.val) ∧
        ∀ k : Fin (m + 2),
          (∑ i : SourcedTerminalBalancedRow Γ k.val, s ^ jetWordOrder i.val.1 * ‖coeff k.val i‖) ≤
            B * s ^ (1 / 2 - (k.val + 1 : ℝ)) := by
  obtain ⟨B, hB, hmass⟩ := sourcedTerminal_balancedRows_D2_of_chart b' ρ C hρ hC
  refine ⟨B, hB, ?_⟩
  intro Γ _ m₀ e κ s hκ hs u hu d m I hm P ψ project K coeff term hP
  exact ⟨hP.trans (sourcedTerminal_project_balanced_sum I K ψ),
    hmass Γ e κ s hκ hs u hu m hm⟩

end TiltedIsing.Impl.RG.Packet3
