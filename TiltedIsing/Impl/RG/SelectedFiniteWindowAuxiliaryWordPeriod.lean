-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMovingPlaneWordStep

/-! # Period limits of the auxiliary cutoff-free ordinary words -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The cutoff-free auxiliary trajectory at the moving ratios converges in
each prepared word. The plane table uses the same seed and signed grouped
successors at the limiting ratios. -/
theorem selectedStagedAuxiliaryWordPeriod_of_cutoffSteps
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ Γ θ : ℝ, 0 < κ₀ ∧ 1 ≤ Γ ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (κ A : ℝ),
        0 < κ → κ ≤ κ₀ → 16*Real.sqrt Γ ≤ A →
      ∀ (Z : ℕ → ℝ → ℂ) (n : ℕ → ℂ) (V : ℕ → ℝ → SelectedPlaneWords)
        (M : ℕ → PlaneInputIndex → ℝ≥0∞) (seed : ∀ q : SectorWord 0, VM q.1 0),
      let D := packet7C3SelectedChart P i
      let word (U : SelectedPlaneWords) (q : SelectedScalarInputWord) := U q.1.val 0 q.2 Fin.elim0
      let mass (j : ℕ) {f : ℕ} (μ : VM f 0) :=
        ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x) ∂μ.variation
      let atom (j : ℕ) (z Z : ℂ) (U : SelectedPlaneWords) (l : NativePositionLocalLabel 0) :=
        (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z (1+Z) j U l p) - finiteWindowKineticContacts Z 0 l
      let words := finiteWindowOrdinaryAsPlaneWords
      (∀ j p, M j p < ⊤) →
      (∀ j, (∑' p, envelopeActivity A 1 j (M j) p) < ⊤ ∧
        ENNReal.ofReal θ * (2 * ∑' p, envelopeActivity A 1 j (M j) p) ≤ (2 : ℝ≥0∞)⁻¹) →
      (∀ j, Tendsto (Z j) atTop (𝓝 (n j))) →
      (∀ q, Tendsto (fun L => mass 0 (word (V 0 L) q - word (words seed) q)) atTop (𝓝 0)) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ‖Z j L‖ ≤ 1/201 ∧
        ∀ q, mass j (word (V j L) q) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∃ v : ∀ q : SectorWord 0, VM q.1 0,
        StagedOrdinaryGroupedPlaneStep D (Z j L) (1+Z (j+1) L) j (V j L)
          (atom j (Z j L) (Z (j+1) L) (V j L)) v ∧
        ∀ q : SelectedScalarInputWord, word (words v) q = word (V (j+1) L) q) →
      ∀ J, ∃ Y : ℕ → ∀ q : SectorWord 0, VM q.1 0,
        Y 0 = seed ∧
        (∀ j < J, StagedOrdinaryGroupedPlaneStep D (n j) (1+n (j+1)) j (words (Y j))
          (atom j (n j) (n (j+1)) (words (Y j))) (Y (j+1))) ∧
        ∀ j ≤ J, ∀ q : SelectedScalarInputWord,
          Tendsto (fun L => mass j (word (V j L) q - word (words (Y j)) q)) atTop (𝓝 0) := by
  classical
  obtain ⟨κ₀,Γ,θ,hκ₀,hΓ,hθ,H⟩ := selectedStagedPlaneWordLimit_succ_of_movingWords P
  refine ⟨κ₀,Γ,θ,hκ₀,hΓ,hθ,?_⟩
  intro i κ A hκ hκcap hA Z n V M seed D word mass atom words hM hPrice hZ hSeed hBounds hSteps J
  let compare (j : ℕ) (Y : ∀ q : SectorWord 0, VM q.1 0) :=
    ∀ q : SelectedScalarInputWord,
      Tendsto (fun L => mass j (word (V j L) q - word (words Y) q)) atTop (𝓝 0)
  let step (j : ℕ) (X Y : ∀ q : SectorWord 0, VM q.1 0) :=
    StagedOrdinaryGroupedPlaneStep D (n j) (1+n (j+1)) j (words X) (atom j (n j) (n (j+1)) (words X)) Y
  change ∃ Y : ℕ → ∀ q : SectorWord 0, VM q.1 0, Y 0 = seed ∧ (∀ j < J, step j (Y j) (Y (j+1))) ∧ ∀ j ≤ J, compare j (Y j)
  have hNorm (j : ℕ) : ‖n j‖ ≤ 1/201 :=
    le_of_tendsto (hZ j).norm ((hBounds j).mono fun _ h => h.1)
  induction J with
  | zero =>
    refine ⟨fun _ => seed,rfl,fun j hj => (Nat.not_lt_zero j hj).elim,?_⟩
    intro j hj
    simpa only [Nat.eq_zero_of_le_zero hj] using hSeed
  | succ J ih =>
    obtain ⟨Y,hY₀,hYstep,hY⟩ := ih
    let good (L : ℝ) (v : ∀ q : SectorWord 0, VM q.1 0) :=
      StagedOrdinaryGroupedPlaneStep D (Z J L) (1+Z (J+1) L) J (V J L) (atom J (Z J L) (Z (J+1) L) (V J L)) v ∧
      ∀ q : SelectedScalarInputWord, word (words v) q = word (V (J+1) L) q
    let u (L : ℝ) := if h : ∃ v, good L v then h.choose else 0
    have hu : ∀ᶠ L : ℝ in atTop, good L (u L) := by
      filter_upwards [hSteps J] with L hL
      have hh : ∃ v, good L v := hL
      simpa only [u,dif_pos hh] using hh.choose_spec
    have hYprice (q : SelectedScalarInputWord) :
        mass J (word (words (Y J)) q) ≤ M J ⟨q.1.val,0,q.2,Fin.elim0⟩ :=
      weightedVariationMass_le_of_fixedWordLimit _ (fun L => word (V J L) q) _ _
        ((hBounds J).mono fun _ h => h.2 q) (hY J le_rfl q)
    obtain ⟨y,hy,hCompare⟩ := H i J κ A hκ hκcap hA atTop
      (Z J) (Z (J+1)) (n J) (n (J+1)) (V J) (words (Y J)) u (M J) (hM J)
      (hPrice J).1 (hPrice J).2 (hNorm J) (hNorm (J+1)) (hZ J) (hZ (J+1))
      (((hBounds J).and (hBounds (J+1))).mono fun _ h => ⟨h.1.1,h.2.1⟩)
      hYprice ((hBounds J).mono fun _ h => h.2) (hY J le_rfl) (hu.mono fun _ h => h.1)
    let T := Function.update Y (J+1) y
    have hOld (k : ℕ) (hk : k ≤ J) : T k = Y k := Function.update_of_ne (by omega) _ _
    have hNew : T (J+1) = y := Function.update_self _ _ _
    refine ⟨T,(hOld 0 (Nat.zero_le _)).trans hY₀,?_,?_⟩
    · intro j hj
      rw [hOld j (by omega)]
      by_cases hj' : j < J
      · rw [hOld (j+1) (by omega)]
        exact hYstep j hj'
      · obtain rfl : j = J := by omega
        simpa only [hNew] using hy
    · intro j hj
      by_cases hj' : j ≤ J
      · rw [hOld j hj']
        exact hY j hj'
      · obtain rfl : j = J+1 := by omega
        rw [hNew]
        intro q
        refine (hCompare q).congr' (hu.mono fun L h => ?_)
        change mass (J+1) (word (words (u L)) q - word (words y) q) =
          mass (J+1) (word (V (J+1) L) q - word (words y) q)
        rw [h.2 q]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
