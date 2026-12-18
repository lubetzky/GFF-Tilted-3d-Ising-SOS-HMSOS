-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineFibreMass

import Mathlib.Tactic

/-! # Retained and sampled masses of the actual marked sine fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The actual centered support and fixed complete label of a sine
displacement fibre. The global anchor is the specified root pivot. -/
abbrev WickSineLabelledFibre {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (α : Fin (q + q + n) → JetLeg) :=
  let P := wickSinePivot L pivot
  let Y := (i : Fin (r + 1)) →
    {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0} //
      wickSineRelativeCenter (L i) y.val}
  let X := {x : Fin (r + 1) → Pt // x root = 0}
  let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root P
  {u : Y × X // (fun i => ((e.symm ((fun j => (u.1 j).val), u.2)).val i).1) = α}

/-- Forget the support and complete-label conditions while keeping
the same relative child configurations and center positions. -/
@[expose] def WickSineLabelledFibre.centered {r q n : ℕ}
    {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    {L : (i : Fin (r + 1)) → Option (WickSineLeaf d i)}
    {root : Fin (r + 1)} {pivot : (i : Fin (r + 1)) → Fin (d.words i).length}
    {α : Fin (q + q + n) → JetLeg} :
    WickSineLabelledFibre d L root pivot α ↪
      WickCenteredCoordinates d root (wickSinePivot L pivot) where
  toFun u := ((fun i => (u.val.1 i).val), u.val.2)
  inj' := by
    intro u v eq
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Subtype.ext
      exact congrFun (congrArg Prod.fst eq) i
    · exact congrArg (fun z : WickCenteredCoordinates d root (wickSinePivot L pivot) => z.2) eq

/-- Sum over the real marked fibres using a weight on the centered
configuration. Both retained weights and fixed sampler weights have
this form because restored sine displacements preserve every retained
site. The sum includes each line and residual entry once. -/
theorem wickSineJetMarkedFibre_weighted_le_centered
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} {s : ℝ} (hs : 0 < s)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (α : Fin (q + q + (n + 1)) → JetLeg) (N : ℕ)
    (hK : ∀ i leaf, L i = some leaf →
      K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient)
    (htags : ∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero)
    (W : WickCenteredCoordinates d root (wickSinePivot L pivot) → ENNReal) :
    let e := (WickSineLabelledFibre.centered :
      WickSineLabelledFibre d L root pivot α ↪ WickCenteredCoordinates d root (wickSinePivot L pivot))
    (∑' u : WickSineLabelledFibre d L root pivot α, W (e u) *
      ∑ o, ENNReal.ofReal ((4 / 5 : ℝ) ^ N) *
        ‖wickSineJetMarkedFibre s d h g dg mask K L root pivot u.val.1 u.val.2 o‖ₑ) ≤
      ∑' u, W u * wickSineLabelledCenteredMarkMass s d h g dg mask K L root pivot α N u := by
  intro e
  calc
    _ ≤ ∑' u : WickSineLabelledFibre d L root pivot α, W (e u) *
        wickSineLabelledCenteredMarkMass s d h g dg mask K L root pivot α N (e u) := by
      apply ENNReal.tsum_le_tsum
      intro u
      exact mul_le_mul_right (wickSineJetMarkedFibre_mass_le_centered hs d h g dg mask K L root pivot
        u.val.1 u.val.2 α N hK htags u.property) _
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective e.injective
      (fun u => W u * wickSineLabelledCenteredMarkMass s d h g dg mask K L root pivot α N u)

end TiltedIsing.Impl.RG.Packet3
