-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeRelativeChild
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootedBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeMaskedChild
import Mathlib.Tactic

/-! # Absolute mass of one emitted native history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private theorem emittedNative_allocatedWord_translate {I : Type*} {m : ℕ}
    (labels : Fin m ≃ I) (v : I → CoefficientRgEdge) (t : Pt) :
    List.ofFn (fun j => ((v (labels j)).1 + selectedPatchFourierCoord t,(v (labels j)).2)) =
      (List.ofFn (v ∘ labels)).map (fun f => (f.1 + selectedPatchFourierCoord t,f.2)) := by
  rw [List.map_ofFn]
  rfl

/-- For one compatible emitted history, the mass sums all internal
positions, emitted positions relative to the pin, and labelled source
offsets together. Only a residual Gram factor, one integrated mass
per selected line, and the original input masses survive. -/
theorem emittedNativeHistory_mass_le_of_maskedRelativeChildren
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (pin : Fin d.external) (root : Fin (r+1)) (pivot : (i : Fin (r+1)) → Fin (d.family.words i).length)
    (hPin : (d.family.words root).get (pivot root) = sourceRetainedBlock d.pairs d.external pin)
    (owner : Fin m → Fin (r+1)) (typ : Fin m → Fin 3)
    (count : Fin (r+1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {j : Fin m // owner j = i})
    (start : (i : Fin (r+1)) → Fin (d.family.words i).length) :
    let child (i : Fin (r+1)) (z : CorrectionRetainedWord (start i) (count i)) :=
      if d.mask i (Prod.fst ∘ z.1.val) then
        correctionRelativeSourceMass U (start i) (fun j => typ (labels i j).val) κ s z
      else 0
    (∀ i, Summable (child i)) →
    let K (v : Fin m → Pt) (i : Fin (r+1)) (a : Fin (d.family.words i).length → JetLeg)
        (x : Fin (d.family.words i).length → Pt) :=
      if d.mask i a then U
        (List.ofFn fun j => (selectedPatchFourierCoord (v (labels i j).val), typ (labels i j).val))
        (d.family.words i).length a x else 0
    let mass (u : CorrectionCompleteWord d.pairs pin m) :=
      correctionRootedHistoryMass d.family g.value K κ s pin (u,h)
    Summable mass ∧ (∑' u, mass u) ≤
      (Cg*s)^(d.pairs-h.1.val.toList.length) *
        (∏ _ : {i : Fin (r+1) // i ≠ root}, Ci*s) * (∏ i, ∑' z, child i z) / (s^2)^r := by
  classical
  intro child hChild K mass
  let childInput (i : Fin (r+1)) (a : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → Pt) (v : {j : Fin m // owner j = i} → CoefficientRgEdge) :=
    if d.mask i a then U (List.ofFn (v ∘ labels i)) (d.family.words i).length a x else 0
  have hTranslate (i : Fin (r+1)) (a) (x) (v) (t : Pt) :
      ‖childInput i a (fun j => x j+t) (fun j => ((v j).1+selectedPatchFourierCoord t,(v j).2))‖ =
        ‖childInput i a x v‖ := by
    unfold childInput
    by_cases hm : d.mask i a
    · simp only [ite_eq_left hm]
      rw [show List.ofFn ((fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2)) ∘ labels i) =
        _ from emittedNative_allocatedWord_translate (labels i) v t]
      exact hU t _ _ _ _
    · simp only [ite_eq_right hm]
  exact vacuumPlanar_correctionRootedHistory_mass_le_of_childMasses G d.family h root pivot pin hPin
    owner typ childInput hTranslate (fun i => ∑' z, child i z) (fun i =>
      emittedNativeChild_mass_le_of_maskedRelativeMass U hU (start i) (pivot i) (labels i)
        (fun j => typ j.val) (d.mask i) κ G.scale_pos (hChild i))

end TiltedIsing.Impl.RG.Packet3

