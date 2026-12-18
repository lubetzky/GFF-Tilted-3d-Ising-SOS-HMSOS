-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedLineCost

/-! # Ordinary translation price on fully contracted histories -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- The integral of the absolute density of an assigned history
charges one parent line for each translated ordinary vertex. -/
theorem stagedFullHistory_lintegral_le_of_prescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      let R := ((2 : ℝ)^j)⁻¹
      ‖z‖ ≤ 1 / 2 → 1 ≤ R * L →
      ∀ {r p q t : ℕ} (tt : Fin (r+1) → StagedTerm w)
        (root : Fin (r+1)) (o : Fin p ↪ {v : Fin (r+1) // v ≠ root})
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
        (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
        (b' e' : Fin q → Σ i, Fin (tt i).f)
        (hb' : ∀ l, (b' l).1 = A.blackVertex l)
        (he' : ∀ l, (e' l).1 = A.whiteVertex l)
        (y : ∀ i, Pos (tt i).f 0),
      let T := stagedTorus w
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      let o' := o.trans (Function.Embedding.subtype _)
      let χ (l : Fin q) := ((tt (b' l).1).β (b' l).2).1
      let ψ (l : Fin q) := ((tt (e' l).1).β (e' l).2).1
      let d (l : Fin q) := (tt (b' l).1).dirs (b' l).2
      let e (l : Fin q) := (tt (e' l).1).dirs (e' l).2
      let C (x : Fin p → ReferenceUVSquareTorus T) :=
        torusCovarianceAtRatio w.D z j w.L χ ψ
          (stagedMixedHistoryPlacement tt o' y x ∘ b')
          (stagedMixedHistoryPlacement tt o' y x ∘ e') d e
      (∫⁻ x, ‖nativePositionHistoryDensity A (C x) H.1.val H.2.val‖ₑ
        ∂Measure.pi (fun _ : Fin p => volume)) ≤
        ENNReal.ofReal ((B / R)^p * ((384 / Real.pi ^ 2) * R)^(q-p) *
          (2 * R)^((∑ l, (d l).length) + ∑ l, (e l).length)) := by
  obtain ⟨B, hB, hDensity⟩ := stagedMixedHistoryDensity_lintegral_le_atRatio P
  refine ⟨B, hB, ?_⟩
  intro i z j L hL N w R hz hs r p q t tt root o A H b' e' hb' he' y T o' χ ψ d e C
  let k := o.trans (jetKernelOneStepParentLineIndex H.1.val H.1.property root).toEmbedding
  have hδ (l : Fin H.1.val.toList.length) :
      (d (jetKernelOneStepHistoryBlackEmbedding H.2.val l)).length +
      (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val l)).length ≤ 4 :=
    Nat.add_le_add ((tt _).dirs_len _) ((tt _).dirs_len _)
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  have h := hDensity i z j L hL hz hs A H root o χ ψ
    (fun l => y (b' l).1 (.inl (b' l).2)) (fun l => y (e' l).1 (.inl (e' l).2)) d e hδ
  have hCost := stagedMixedHistoryLineCost_le H.2.val k B (384 / Real.pi ^ 2) R
    hB.le (by positivity) (stagedScale_pos j) (fun l => (d l).length) (fun l => (e l).length)
  let C' (x : Fin p → ReferenceUVSquareTorus T) :=
    torusCovarianceAtRatio w.D z j w.L χ ψ
      (fun l => y (b' l).1 (.inl (b' l).2) +
        referenceUV_squareCellLift T (stagedOrdinaryShift o' x (A.blackVertex l)))
      (fun l => y (e' l).1 (.inl (e' l).2) +
        referenceUV_squareCellLift T (stagedOrdinaryShift o' x (A.whiteVertex l))) d e
  have hC : C = C' := by
    funext x
    have hb (l : Fin q) : (stagedMixedHistoryPlacement tt o' y x ∘ b') l =
        y (b' l).1 (.inl (b' l).2) +
          referenceUV_squareCellLift T (stagedOrdinaryShift o' x (A.blackVertex l)) := by
      change y (b' l).1 (.inl (b' l).2) +
          referenceUV_squareCellLift T (stagedOrdinaryShift o' x (b' l).1) = _
      exact congrArg (fun v => y (b' l).1 (.inl (b' l).2) +
        referenceUV_squareCellLift T (stagedOrdinaryShift o' x v)) (hb' l)
    have he (l : Fin q) : (stagedMixedHistoryPlacement tt o' y x ∘ e') l =
        y (e' l).1 (.inl (e' l).2) +
          referenceUV_squareCellLift T (stagedOrdinaryShift o' x (A.whiteVertex l)) := by
      change y (e' l).1 (.inl (e' l).2) +
          referenceUV_squareCellLift T (stagedOrdinaryShift o' x (e' l).1) = _
      exact congrArg (fun v => y (e' l).1 (.inl (e' l).2) +
        referenceUV_squareCellLift T (stagedOrdinaryShift o' x v)) (he' l)
    unfold C C'
    rw [funext hb, funext he]
  rw [hC]
  exact h.trans hCost

/-- The prescribed-ratio estimate evaluated at the selected incoming ratio. -/
theorem stagedFullHistory_lintegral_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      let R := ((2 : ℝ)^j)⁻¹
      ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ R * L →
      ∀ {r p q t : ℕ} (tt : Fin (r+1) → StagedTerm w)
        (root : Fin (r+1)) (o : Fin p ↪ {v : Fin (r+1) // v ≠ root})
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
        (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
        (b' e' : Fin q → Σ i, Fin (tt i).f)
        (hb' : ∀ l, (b' l).1 = A.blackVertex l)
        (he' : ∀ l, (e' l).1 = A.whiteVertex l)
        (y : ∀ i, Pos (tt i).f 0),
      let T := stagedTorus w
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      let o' := o.trans (Function.Embedding.subtype _)
      let χ (l : Fin q) := ((tt (b' l).1).β (b' l).2).1
      let ψ (l : Fin q) := ((tt (e' l).1).β (e' l).2).1
      let d (l : Fin q) := (tt (b' l).1).dirs (b' l).2
      let e (l : Fin q) := (tt (e' l).1).dirs (e' l).2
      let C (x : Fin p → ReferenceUVSquareTorus T) :=
        torusCovarianceAtRatio w.D (zAt w g j) j w.L χ ψ
          (stagedMixedHistoryPlacement tt o' y x ∘ b')
          (stagedMixedHistoryPlacement tt o' y x ∘ e') d e
      (∫⁻ x, ‖nativePositionHistoryDensity A (C x) H.1.val H.2.val‖ₑ
        ∂Measure.pi (fun _ : Fin p => volume)) ≤
        ENNReal.ofReal ((B / R)^p * ((384 / Real.pi ^ 2) * R)^(q-p) *
          (2 * R)^((∑ l, (d l).length) + ∑ l, (e l).length)) := by
  obtain ⟨B, hB, hPrice⟩ := stagedFullHistory_lintegral_le_of_prescribedRatio P
  refine ⟨B, hB, ?_⟩
  intro i g j L hL N w R
  exact hPrice i (zAt w g j) j L hL N

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
