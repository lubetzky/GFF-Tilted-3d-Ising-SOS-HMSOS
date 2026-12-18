-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedAndDiscarded
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalActiveReadout
import Mathlib.Tactic

/-! # Active marked rows on the physical terminal grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge
open scoped Classical

/-- The terminal covariance and selected field map of the marked pencil
use the same active cutoff as the last row of the post-bare prefix.
Restricting that row to the terminal grid therefore preserves its
readout and uses exactly the active discarded coordinates followed by
the two selected modes (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem LastModeMovingCoordinates.terminalRestriction_of_cutoffPlateau
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (Z : ℂ) (ω : Fin S.discarded → Fin 2)
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν))
    (hplateau : ∀ ν, adaptedInfraredCutoff D (S.J + 1) (S.q ν) = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := Finset.univ.filter (fun i => adaptedInfraredCutoff D (S.J + 1) (q i) ≠ 0)
    let eigen (ν : Fin 2) (k : ℝ × ℝ) :=
      Z * ((adaptedInfraredCutoff D (S.J + 1) k : ℂ) /
        (Z * linearDispersion D.shell ν k + (localDispersion D.shell ν k - linearDispersion D.shell ν k)))
    let e₀ := grid.symm ∘ S.discardedGridEmbedding ω
    let q₀ i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    let g i := eigen (ω i) (q₀ i)
    let v i := if i ∈ Finset.univ.image e₀ then eigen (grid i).1 (q i) else 0
    let discarded := Finset.univ.filter (fun i => g i ≠ 0)
    let e : Fin discarded.card ↪ Fin S.discarded :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe discarded)).symm.toEmbedding.trans
        ⟨Subtype.val, Subtype.val_injective⟩
    let E := (S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding
    let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let restrict := ExteriorAlgebra.map (lastModeGridRestriction E)
    (∀ i, i ∉ active → v i = 0) ∧
    (∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) → v i = 0) ∧
    (∀ i, E i ∈ active) ∧
    (∀ i, v (E (Fin.castAdd 2 i)) = g (e i)) ∧
    E ∘ Fin.natAdd discarded.card =
      grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘ Fin.natAdd S.discarded ∧
    (∀ R rows : Algebra d, P rows = P R → restrict (P R) = restrict rows) := by
  intro Γ τ q active eigen e₀ q₀ g v discarded e E P restrict
  have hcut (i : Fin d) : i ∈ active ↔ adaptedInfraredCutoff D (S.J + 1) (q i) ≠ 0 := by simp [active]
  have he₀ (i : Fin S.discarded) : grid (e₀ i) = S.discardedGridEmbedding ω i :=
    grid.apply_symm_apply _
  have hδ (i : Fin S.discarded) : v (e₀ i) = g i := by
    have hi : e₀ i ∈ Finset.univ.image e₀ := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    dsimp only [v, q]
    rw [ite_eq_left hi, he₀, S.discardedGridEmbedding_momentum D.shell.p ω i]
    rfl
  have hdisc (i : Fin discarded.card) : g (e i) ≠ 0 :=
    (Finset.mem_filter.mp ((Fintype.equivFinOfCardEq (Fintype.card_coe discarded)).symm i).property).2
  have hcast (i : Fin discarded.card) : E (Fin.castAdd 2 i) = e₀ (e i) := by
    simp only [E, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      S.terminalGridEmbedding_castAdd]
    rfl
  have hsupp : ∀ i, i ∉ active → v i = 0 := by
    intro i hi
    have h : adaptedInfraredCutoff D (S.J + 1) (q i) = 0 := by
      by_contra hn
      exact hi ((hcut i).mpr hn)
    simp [v, eigen, h]
  have hselected : E ∘ Fin.natAdd discarded.card =
      grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘ Fin.natAdd S.discarded := by
    funext ν
    simp only [Function.comp_apply, E, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      S.terminalGridEmbedding_natAdd]
  have hactive (i : Fin (discarded.card + 2)) : E i ∈ active := by
    obtain ⟨i | ν, rfl⟩ := (finSumFinEquiv : Fin discarded.card ⊕ Fin 2 ≃ _).surjective i
    · rw [finSumFinEquiv_apply_left]
      exact not_not.mp (fun hi => hdisc i (by
        rw [← hδ, ← hcast]; exact hsupp _ hi))
    · rw [finSumFinEquiv_apply_right]
      apply (hcut _).mpr
      have hm : q (E (Fin.natAdd discarded.card ν)) = S.q ν := by
        change finiteVolumeBBFGridMomentum Γ τ
          (grid (grid.symm (S.terminalGridEmbedding ω e (Fin.natAdd discarded.card ν)))) = _
        rw [grid.apply_symm_apply, S.terminalGridEmbedding_natAdd]
        exact S.selectedGridMomentum_eq D.shell.p ν (hq ν)
      rw [hm, hplateau]
      exact one_ne_zero
  refine ⟨hsupp, ?_, hactive, fun i => (congrArg v (hcast i)).trans (hδ _), hselected, ?_⟩
  · intro i hi
    by_cases hm : i ∈ Finset.univ.image e₀
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
      rw [hδ]
      by_contra hn
      let j : discarded := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
      let l := Fintype.equivFinOfCardEq (Fintype.card_coe discarded) j
      have hl : e l = k := congrArg Subtype.val
        ((Fintype.equivFinOfCardEq (Fintype.card_coe discarded)).symm_apply_apply j)
      exact hi ⟨l, (hcast l).trans (congrArg e₀ hl)⟩
    · exact if_neg hm
  · intro R rows h
    have hc := gridRestriction_comp_active E active hactive
    rw [← h]
    change (ExteriorAlgebra.map (lastModeGridRestriction E))
      (ExteriorAlgebra.map (finiteVolumeActiveModeProjection active) rows) = _
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hc]

/-- Terminal restriction for the matched dispersion, in its stopped field units. -/
theorem LastModeMovingCoordinates.sampledTerminalRestriction_of_selectedPlateau
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν))
    (hplateau : ∀ ν, adaptedInfraredCutoff M.infrared (S.J + 1) (S.q ν) = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := M.infrared
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := Finset.univ.filter (fun i => adaptedInfraredCutoff D (S.J + 1) (q i) ≠ 0)
    let Z := (M.bulk.referenceNormalization S.J : ℂ)
    let eigen (ν : Fin 2) (k : ℝ × ℝ) :=
      Z * ((adaptedInfraredCutoff D (S.J + 1) k : ℂ) /
        (Z * linearDispersion D.shell ν k + (localDispersion D.shell ν k - linearDispersion D.shell ν k)))
    let e₀ := grid.symm ∘ S.discardedGridEmbedding ω
    let q₀ i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    let g i := eigen (ω i) (q₀ i)
    let v i := if i ∈ Finset.univ.image e₀ then eigen (grid i).1 (q i) else 0
    let discarded := Finset.univ.filter (fun i => g i ≠ 0)
    let e : Fin discarded.card ↪ Fin S.discarded :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe discarded)).symm.toEmbedding.trans
        ⟨Subtype.val, Subtype.val_injective⟩
    let E := (S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding
    let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let restrict := ExteriorAlgebra.map (lastModeGridRestriction E)
    (∀ i, i ∉ active → v i = 0) ∧
    (∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) → v i = 0) ∧
    (∀ i, E i ∈ active) ∧
    (∀ i, v (E (Fin.castAdd 2 i)) = g (e i)) ∧
    E ∘ Fin.natAdd discarded.card =
      grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘ Fin.natAdd S.discarded ∧
    (∀ R rows : Algebra d, P rows = P R → restrict (P R) = restrict rows) :=
  S.terminalRestriction_of_cutoffPlateau M.infrared (M.bulk.referenceNormalization S.J : ℂ)
    ω hq hplateau grid

end TiltedIsing.Impl.Transfer
