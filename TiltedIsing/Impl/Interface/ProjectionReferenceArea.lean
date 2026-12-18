-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ProjectionQuotientArea
public import TiltedIsing.Impl.Tetris.ImageLaw
import TiltedIsing.Impl.Models.Basic

/-! # Common monotone area without a prescribed height cutoff

The `N₀` in eq. (3.32) [`eq:interface-perturbed-projection-excess`]; the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`] is the common area of all monotone
references in the sector. The image-law area theorem is stated
at its fixed cutoff. The actual physical-orbit flux identity transfers
that value to every finite tilted band, without restricting the height
or adding a flux hypothesis.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos

/-- Every monotone periodic surface, at any finite tilted-band cutoff,
has exactly the source reference area `N₀`. -/
theorem interfaceMonotoneReference_area {n Θ₁ Θ₂ : ℕ+}
    (reference : PeriodicTorusSurface n Θ₁ Θ₂) (href : IsMonotoneSurface reference.1) :
    TiltedIsing.isingEnergy n reference.1 = torusArea n Θ₁ Θ₂ := by
  let M : ℕ := ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
  obtain ⟨σ, hσ, _⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ M
  have hs := successive_images_periodic_without_energy n Θ₁ Θ₂ M σ hσ
  let τ := tetris 0 (tetris 1 (tetris 2 σ))
  have ht : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := hs.2.2.1.1
  have hτ : IsMonotoneSurface τ := hs.2.2.2.2.2
  let fixed : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨τ, M, ht⟩
  have he := interfaceQuotientAreaDifference_eq_twice_negative reference fixed
    (periodicReference_monotone3 fixed hτ)
  have hn : directedNegativeFaces interfaceQuotientSteps (interfaceQuotientSpin reference) = ∅ := by
    ext b
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hb
    have h := interfaceQuotientSpin_monotone reference
      (periodicReference_monotone3 reference href) b.1 b.2 hb.2
    rw [hb.1] at h
    cases h
  rw [hn] at he
  simp only [Set.ncard_empty, Nat.cast_zero, mul_zero, sub_eq_zero] at he
  have he' : TiltedIsing.isingEnergy n reference.1 = TiltedIsing.isingEnergy n τ := by
    exact_mod_cast he
  rw [he', imageLaw_sectorArea n Θ₁ Θ₂ ⟨τ, ht⟩ hτ]
  simp only [sectorArea, torusArea]
  ring

end TiltedIsing.Impl.Interface
