-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReadout

import Mathlib.Tactic.Abel

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- Use the running planar chart as the representative of the projected
zero-image polynomial. Adding the original winding discrepancy preserves
the initial projected data and its distance to the planar representative. -/
theorem sourcedStopped_seed_replacement_of_projected_readout
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m d : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ)
    (wave : JetLeg → (ℤ × ℤ) ⧸ Γ → GeneratorSpace d)
    (proj : Algebra d →ₗ[ℂ] Algebra d)
    (seed zeroImage initial : SourcedJetChart Γ) :
    let decode := sourcedJetChartDecode Γ e 2 κ ρ s
    let read := proj.comp (sourcedJetChartPolynomial Γ e κ ρ s (2 * d) wave)
    let EvenChart (u : SourcedJetChart Γ) :=
      ∀ n a x, ¬ Even (n + 2) → decode u n a x = 0
    read zeroImage = read initial →
    EvenChart seed → EvenChart zeroImage → EvenChart initial →
      read (initial + (seed - zeroImage)) = read seed ∧
      EvenChart (initial + (seed - zeroImage)) ∧
      (initial + (seed - zeroImage)) - initial = seed - zeroImage := by
  intro decode read EvenChart hRead hSeed hZero hInitial
  refine ⟨?_, ?_, add_sub_cancel_left _ _⟩
  · rw [map_add, map_sub, hRead]
    abel
  · intro n a x hn
    have hd (u v w : SourcedJetChart Γ) : decode (u + (v - w)) n a x =
        decode u n a x + (decode v n a x - decode w n a x) := by
      simp only [decode, sourcedJetChartDecode, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply,
        Pi.sub_apply, add_div, sub_div]
    rw [hd, hSeed n a x hn, hZero n a x hn, hInitial n a x hn, sub_self, add_zero]

end TiltedIsing.Impl.RG.Packet3
