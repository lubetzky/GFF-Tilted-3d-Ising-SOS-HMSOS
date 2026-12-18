-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledSubword
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The Taylor normalization under the list representation of a labelled word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Transport a normalized derivative along a length equality,
preserving the labels and their factorial. -/
theorem allWord_iteratedTaylor_cast
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {j k : ℕ} (h : j = k) (f : X → B) (x : X) (u : Fin k → X) :
    ((j.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ j f x (u ∘ Fin.cast h) =
      ((k.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ k f x u := by
  subst j
  rfl

/-- Converting a complete tuple to its ordered list retains exactly
the same directional readout and normalization. -/
theorem allWord_iteratedTaylor_of_listOfFn
    {X B E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {k : ℕ} (f : X → B) (x : X) (d : E → X) (u : Fin k → E) :
    let e := List.ofFn u
    ((e.length.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ e.length f x (d ∘ e.get) =
      ((k.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ k f x (d ∘ u) := by
  intro e
  have h : e.length = k := List.length_ofFn
  have hd : d ∘ e.get = (d ∘ u) ∘ Fin.cast h := by
    funext i
    exact congrArg d (List.get_ofFn u i)
  rw [hd]
  exact allWord_iteratedTaylor_cast h f x (d ∘ u)

end TiltedIsing.Impl.RG.Packet3

