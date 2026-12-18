-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarLabel
import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct

/-! # A common planar window for one torus output support -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- The window containing all pinned lifts of the labelled torus outputs is
available before any BBF choices are made. In each lift its labels are
unique. This lets every balanced choice and contraction history use the
same window (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarLabel_commonWindow
    {T : RGTorusShape} {d k : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (hout : Function.Injective out) (g : Fin k → Fin (2 * d)) (hg : Function.Injective g)
    (sites : ℕ ≃ HexCoord) :
    let Γ := rgPeriodLattice T.basis
    let word (δ : Fin k → Γ) j :=
      let v := out (g j)
      torusFirstStepImageOutputOccurrence
        (infraredTorusImageEquiv Γ (v.1, 0) + (δ j).val, v.2)
    let window δ := firstTreeSupportWindowSize sites (Finset.univ.image (word δ))
    ∃ label : ∀ δ, Fin k → Fin (2 * window δ),
      (∀ δ, Function.Injective (label δ)) ∧
      ∀ δ j, firstTreeWindowOutput sites (window δ) (label δ j) = word δ j := by
  intro Γ word window
  have hinj (δ : Fin k → Γ) : Function.Injective (word δ) := by
    intro i j h
    have hv := firstTreePlanarOccurrence_injective h
    change (infraredTorusImageEquiv Γ ((out (g i)).1, 0) + (δ i).val, !(out (g i)).2) =
      (infraredTorusImageEquiv Γ ((out (g j)).1, 0) + (δ j).val, !(out (g j)).2) at hv
    apply hg
    apply hout
    apply Prod.ext
    · have hq := congrArg (fun x : HexVertex => (x.1 : HexCoord ⧸ Γ)) hv
      simpa only [← infraredTorusImageEquiv_add, infraredTorusImageEquiv_quotient] using hq
    · exact Bool.not_injective (congrArg Prod.snd hv)
  have hphys (δ : Fin k → Γ) : FirstTreePhysicalSupport (Finset.univ.image (word δ)) := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    cases h : (out (g j)).2 <;>
      simp [word, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence, h]
  choose label hinj hloc _ using fun δ =>
    firstTreeWindowLabels_exist sites (word δ) (hinj δ) (hphys δ)
  exact ⟨label, hinj, hloc⟩

end TiltedIsing.Impl.Transfer
