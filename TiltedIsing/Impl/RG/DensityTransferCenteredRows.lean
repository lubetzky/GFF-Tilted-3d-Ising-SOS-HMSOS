-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUnitWord
public import TiltedIsing.Impl.Reference.NativeColumnCenteredRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWordConservation
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
import Mathlib.Tactic

/-! # Zero-transfer probe subtraction on moving marked rows -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem transferCoord_dirac_sub (window : Window) {f m : ℕ} (hf : Even f)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)) (q : Fin m → ℤ × ℤ)
    (α γ : ℂ) (u : Finset (Fin (4*irDim (packet7InitialRadius window.D) window.L))) :
    let word η := (basis _).coord u (finiteWindowTransferWord window β dirs q
      (VectorMeasure.dirac 0 η))
    word (α - γ) = word α - word γ := by
  intro word
  let c := packet7InitialRadius window.D
  let T := c/2*window.L
  by_cases h : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c window.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)
  · dsimp only [word]
    simp_rw [finiteWindowTransferWord_coord_dirac_zero window β dirs q _ u h]
    ring
  · have hz η : word η = 0 :=
      finiteWindowTransferWord_coord_eq_zero_of_nonconserving window hf β dirs q
        (VectorMeasure.dirac 0 η) u (not_forall.mp h)
    rw [hz, hz, hz, sub_zero]

/-- Subtract the zero-transfer probe from the active contact and test
the resulting measures at the requested transfer. The measures are
exactly the centered rows of the native column mass estimate. -/
theorem nativePositionColumnRowsT_hasSum_transferWord_of_raw
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (window : Window)
    (g : ℂ) (w : ℤˣ) (j : ℕ)
    [Fact (0 < (packet7InitialRadius window.D / 2) * window.L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius window.D / 2) * window.L))]
    (U : NativePositionWords labels)
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L))
    (n : ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius window.D) window.L))) :
    let D := window.D
    let L := window.L
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let Q := nativeReceivingLowModeProjection (packet7InitialRadius D) L (j+1)
    let coord := ((basis _).coord u).comp Q.toLinearMap
    let word (rows : NativePositionWords new)
        (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      coord (finiteWindowTransferWord window (new.colors 1 l) (new.directions 1 l)
        (fun _ => n) (rows 1 l))
    let transfer := nativeReceivingTransfer D g L j
    let probe := nativeOutgoingProbe D g w L (j+1) (transfer (X 0))
    HasSum (word (nativePositionShellRowsT_withContacts labels D g j L U))
      (coord (transfer (X n))) →
    HasSum (word (nativePositionColumnRowsT labels D g w j L U (X 0)))
      (coord (transfer (X n) - probe • nativeSourceUnitAtTransfer D g w L (j+1) n)) := by
  classical
  intro D L new Q coord word transfer probe hRaw
  let β : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
  let l₀ : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 := .contact β
  let T := packet7InitialRadius D / 2 * L
  let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
    (nativePositionTrimGeometryT T ((2 : ℝ)^j)⁻¹ (inv_pos.mpr (pow_pos zero_lt_two _)))
    (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 β
  let γ := probe * nativeSourceUnitAtomAmplitude D g (j+1)
  let atomWord η := finiteWindowTransferWord window β (fun _ => [])
    (fun _ : Fin 1 => n) (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) η)
  let atom η := coord (atomWord η)
  have hRawAtom : word (nativePositionShellRowsT_withContacts labels D g j L U) l₀ = atom α := by
    change atom (α - 0) = _
    rw [sub_zero]
  have hAtom : word (nativePositionColumnRowsT labels D g w j L U (X 0)) l₀ =
      atom (α - γ) := by
    have hγ : nativePositionColumnContactSubtraction D g w j L (X 0) 1 β = γ := ite_eq_left rfl
    dsimp only [word, l₀]
    rw [nativePositionColumnRowsT_contact labels D g w j L U (X 0) β, hγ]
    rfl
  have hUnit : atom γ = coord (probe • nativeSourceUnitAtTransfer D g w L (j+1) n) :=
    congrArg coord (finiteWindowTransferWord_nativeSourceUnitAtom window g w (j+1) n probe)
  have hDiff : atomWord (α - γ) = atomWord α - atomWord γ := by
    apply (basis _).ext_elem
    intro v
    rw [map_sub]
    exact transferCoord_dirac_sub window (by decide : Even 2) β (fun _ => [])
      (fun _ : Fin 1 => n) α γ v
  have hDiffCoord : atom (α - γ) = atom α - atom γ := by
    dsimp only [atom]
    rw [hDiff, map_sub]
  have hUpdate := hRaw.update l₀ (atom (α - γ))
  have hValue :
      atom (α - γ) - word (nativePositionShellRowsT_withContacts labels D g j L U) l₀ +
        coord (transfer (X n)) =
      coord (transfer (X n) - probe • nativeSourceUnitAtTransfer D g w L (j+1) n) := by
    rw [hDiffCoord, hRawAtom, hUnit, map_sub]
    ring
  rw [hValue] at hUpdate
  refine hUpdate.congr_fun fun l => ?_
  by_cases hl : l = l₀
  · subst l
    rw [Function.update_self, hAtom]
  · rw [Function.update_of_ne hl]
    exact congrArg (fun V => coord (finiteWindowTransferWord window (new.colors 1 l)
      (new.directions 1 l) (fun _ => n) V))
      (nativePositionColumnRowsT_eq_of_ne_active labels D g w j L U (X 0) l hl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
