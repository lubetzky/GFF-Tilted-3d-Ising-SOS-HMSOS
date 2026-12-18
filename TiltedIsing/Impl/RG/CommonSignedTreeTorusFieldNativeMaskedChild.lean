-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeRelativeChild
import Mathlib.Tactic

/-! # The native relative estimate with the colour mask retained -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- The allocated history can use the relative mass of its own masked
child. This permits the subsequent sum over original colours to use a
partition of the absolute input budget. -/
theorem emittedNativeChild_mass_le_of_maskedRelativeMass
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    {I : Type*} {n m : ℕ} (start pivot : Fin n) (labels : Fin m ≃ I)
    (typ : I → Fin 3) (mask : (Fin n → JetLeg) → Prop) (κ : ℝ) {s : ℝ}
    (hs : 0 < s) :
    let full (u : CorrectionRetainedWord start m) :=
      if mask (Prod.fst ∘ u.1.val) then correctionRelativeSourceMass U start (typ ∘ labels) κ s u else 0
    Summable full →
    let row (u : {z : Fin n → JetLeg × Pt // (z pivot).2 = 0} × (I → Pt)) :=
      let a := Prod.fst ∘ u.1.val
      let x := Prod.snd ∘ u.1.val
      let w := List.ofFn (fun j => (selectedPatchFourierCoord (u.2 (labels j)),typ (labels j)))
      let X := Set.range (rgIntegerDisplacement ∘ x) ∪ Set.range (rgIntegerDisplacement ∘ u.2)
      ‖(s : ℂ)^jetWordOrder a * (if mask a then U w n a x else 0)‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    Summable row ∧ (∑' u, row u) ≤ (n.factorial : ℝ) * ∑' u, full u := by
  intro full hFull row
  let V (w : SourceWord) : Raw := sourceRGRawSector (fun a x => if mask a then U w n a x else 0)
  have hV (t : Pt) (w : SourceWord) (k : ℕ) (a : Fin k → JetLeg) (x : Fin k → Pt) :
      ‖V (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) k a (fun j => x j+t)‖ =
        ‖V w k a x‖ := by
    by_cases hk : k = n
    · subst k
      simp only [V, sourceRGRawSector, dite_true]
      split
      · exact hU t w n a x
      · rfl
    · simp only [V, sourceRGRawSector, dite_eq_right hk]
  have hEq (u : CorrectionRetainedWord start m) :
      full u = correctionRelativeSourceMass V start (typ ∘ labels) κ s u := by
    by_cases hm : mask (Prod.fst ∘ u.1.val)
    · simp only [full, correctionRelativeSourceMass, V, sourceRGRawSector, dite_true, ite_eq_left hm]
    · simp only [full, correctionRelativeSourceMass, V, sourceRGRawSector, dite_true, ite_eq_right hm,
        norm_zero, mul_zero]
  have h := emittedNativeChild_mass_le_of_relativeMass V hV start pivot labels typ (fun _ => True)
    κ hs (hFull.congr hEq)
  rw [← funext hEq] at h
  simpa only [V, sourceRGRawSector, dite_true, ite_true] using h

end TiltedIsing.Impl.RG.Packet3

