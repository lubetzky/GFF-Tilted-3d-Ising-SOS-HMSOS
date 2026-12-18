-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionSectorSum
import Mathlib.Tactic

/-! # Fixed-source restriction of the corrected endpoint norm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private def fixedSourceRelativeWord {m : ℕ} (e : Fin m → CoefficientRgEdge)
    (z : SourceRGFixedMarkWord) : Σ n, CorrectionPositiveWord n m := by
  let n := z.1.val - 2
  let h : n + 2 = z.1.val := Nat.sub_add_cancel z.1.property
  let f (i : Fin (n + 2)) := z.2 (Fin.cast h i)
  let t := (f 0).2
  exact ⟨n, ⟨fun i => ((f i).1, (f i).2 - t), sub_self t⟩,
    fun i => selectedPatchFourierCoord (e i).1 - t⟩

private theorem fixedSourceRelativeWord_injective {m : ℕ} (i : Fin m)
    (e : Fin m → CoefficientRgEdge) : Function.Injective (fixedSourceRelativeWord e) := by
  rintro ⟨⟨n, hn⟩, z⟩ ⟨⟨n', hn'⟩, z'⟩ he
  have hdeg : n - 2 = n' - 2 := congrArg Sigma.fst he
  have : n = n' := by omega
  subst n'
  have he' : (fixedSourceRelativeWord e ⟨⟨n, hn⟩, z⟩).2 =
      (fixedSourceRelativeWord e ⟨⟨n, hn'⟩, z'⟩).2 :=
    eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hf := congrArg (fun u => u.1.val) he'
  have ht := congrArg (fun u => u.2.2 i) he
  simp only [fixedSourceRelativeWord] at ht
  have ht' := sub_right_injective ht
  congr 1
  funext j
  obtain ⟨k, rfl⟩ := (finCongr (Nat.sub_add_cancel hn)).surjective j
  have hpos := congrArg (fun u => (u k).2) hf
  change (z (Fin.cast (Nat.sub_add_cancel hn) k)).2 -
      (z (Fin.cast (Nat.sub_add_cancel hn) 0)).2 =
    (z' (Fin.cast (Nat.sub_add_cancel hn') k)).2 -
      (z' (Fin.cast (Nat.sub_add_cancel hn') 0)).2 at hpos
  rw [ht'] at hpos
  exact Prod.ext (congrArg (fun u => (u k).1) hf) (sub_left_injective hpos)

/-- A nonempty fixed tuple determines the removed translation from any
one of its labelled marks. The full relative sector norm therefore
bounds the running seed without summing additional copies at coincident
marks. The factor `s` converts the vacuum units to the running field units. -/
theorem fixedSourceWordMass_le_of_relativeSector
    (U B : SourceWord → Raw)
    (hB : ∀ (t : Pt) word n a x,
      ‖B (word.map (fun f => (f.1 + selectedPatchFourierCoord t, f.2))) n a
        (fun j => x j + t)‖ = ‖B word n a x‖)
    (hUB : ∀ word n a x, ‖U word n a x‖ ≤ ‖B word n a x‖)
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {m : ℕ} (hm : 0 < m)
    (e : Fin m → CoefficientRgEdge) :
    let sector := correctionSectorRow B (fun i => (e i).2) κ ρ s
    let row := fun z : SourceRGFixedMarkWord =>
      sourceRGFixedMarkWordWeight κ ρ s e z *
        ‖U (List.ofFn e) z.1.val (fun j => (z.2 j).1) (fun j => (z.2 j).2)‖
    Summable sector → Summable row ∧ (∑' z, row z) ≤ s * ∑' z, sector z := by
  intro sector row hSector
  have hi := fixedSourceRelativeWord_injective ⟨0, hm⟩ e
  have hnonneg (z : SourceRGFixedMarkWord) : 0 ≤ row z := by
    unfold row sourceRGFixedMarkWordWeight sourceRGFixedMarkOutgoingWeight
    positivity
  have hsec (z : Σ n, CorrectionPositiveWord n m) : 0 ≤ sector z := by
    unfold sector correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  suffices hRow : ∀ z, row z ≤ s * sector (fixedSourceRelativeWord e z) by
    have hPull := hSector.comp_injective hi
    have hSummable := (hPull.mul_left s).of_nonneg_of_le hnonneg hRow
    refine ⟨hSummable, (hSummable.tsum_le_tsum hRow (hPull.mul_left s)).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      (hPull.tsum_le_tsum_of_inj _ hi (fun z _ => hsec z) (fun _ => le_rfl) hSector) hs.le
  rintro ⟨⟨n, hn⟩, z⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  let a (j : Fin (n + 2)) := (z j).1
  let x (j : Fin (n + 2)) := (z j).2
  let b (i : Fin m) := selectedPatchFourierCoord (e i).1
  let t := -(x 0)
  let S := Set.range (fun j => rgIntegerDisplacement (x j)) ∪
    Set.range (fun i => rgIntegerDisplacement (b i))
  let S' := Set.range (fun j => rgIntegerDisplacement (x j + t)) ∪
    Set.range (fun i => rgIntegerDisplacement (b i + t))
  have hInt (v : Pt) : rgIntegerDisplacement (v + t) =
      rgIntegerDisplacement v + rgIntegerDisplacement t :=
    Prod.ext (Int.cast_add _ _) (Int.cast_add _ _)
  have hSet : S' = (fun v => v + rgIntegerDisplacement t) '' S := by
    simp only [S, S', Set.image_union, ← Set.range_comp, Function.comp_def, hInt]
  have hDiam := congrArg Metric.diam hSet
  rw [(isometry_add_right _).diam_image] at hDiam
  have hFourier (v : Pt) : selectedPatchFourierCoord (v + t) =
      selectedPatchFourierCoord v + selectedPatchFourierCoord t := by
    ext <;> simp [selectedPatchFourierCoord, add_comm]
  have hList : List.ofFn (fun i => (selectedPatchFourierCoord (b i + t), (e i).2)) =
      (List.ofFn e).map (fun f => (f.1 + selectedPatchFourierCoord t, f.2)) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    rw [hFourier, show selectedPatchFourierCoord (b i) = (e i).1 from by
      ext <;> simp [b, selectedPatchFourierCoord]]
    rfl
  have hPow : s * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) =
      s ^ (((n + 2 : ℕ) : ℝ) / 2 - 1) := by
    calc
      _ = s ^ (1 : ℝ) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs]; congr 1; ring
  have hSectorEq :
      sector (fixedSourceRelativeWord e ⟨⟨n + 2, hn⟩, z⟩) =
        (ρ ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
          (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * Metric.diam S')) /
            ((n + 2).factorial : ℝ) *
          ‖B (List.ofFn (fun i => (selectedPatchFourierCoord (b i + t), (e i).2)))
            (n + 2) a (fun j => x j + t)‖) := by
    simp only [sector, fixedSourceRelativeWord, Nat.add_sub_cancel,
      Fin.cast_eq_self,
      correctionSectorRow, correctionRelativeSourceMass, correctionRetainedWordWeight,
      S', a, x, b, t, Function.comp_def, sub_eq_add_neg]
    rfl
  rw [hSectorEq, hDiam, hList, hB]
  change (ρ ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 1) *
    (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * Metric.diam S))) /
      ((n + 2).factorial : ℝ)) * ‖U (List.ofFn e) (n + 2) a x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (hUB _ _ _ _) (by positivity)).trans_eq ?_
  rw [← hPow]
  ring

end TiltedIsing.Impl.RG.Packet3
