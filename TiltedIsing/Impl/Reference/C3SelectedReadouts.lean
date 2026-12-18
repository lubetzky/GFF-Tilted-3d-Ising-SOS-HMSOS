-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SelectedFamily
import Mathlib.Tactic

/-! # The readouts at the selected quartic -/

@[expose] public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The history takes the actual local inverse and the readouts
of the same Appendix C.3 run. The interval and coupling bound are uniform
over the selected family. The input `ell` is the limiting quartic of the
selected flow, when applying the result at that flow. -/
theorem packet7C3SelectedReadouts_of_couplingSelection_and_oneSourceHalfRate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) {r : ℝ}
    {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℝ → ℝ}
    (h₀ : Packet7C3NativeCouplingSelection (packet7C3SelectedChart P))
    (h₁ : Packet7C3NativeOneSourceHalfRate (packet7C3SelectedChart P) r rho) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧
      ∀ i : W.weights × DressedSourceParameter s.val b,
        let G := packet7C3SelectedChart P i
        ∃ R : Packet8ReferenceDensityHistory G, ∀ ell, |ell| < σ →
          |R.coupling ell| ≤ C * |ell| ∧ |R.coupling ell| < r ∧
          Tendsto (R.quartic (R.coupling ell)) atTop (𝓝 ell) ∧
          ∀ ω, R.rawDensity (R.coupling ell) 0 ω ≠ 0 ∧
            ∀ j, R.density (R.coupling ell) j ω =
              packet7C3Density G (R.coupling ell) j
                (packet7C3Chirality (referenceLatticeOrientedFlavor G ω)) := by
  obtain ⟨r₀, σ₀, C, _, hσ₀, hC, hlimits⟩ := h₀
  obtain ⟨hr, C₁, hC₁, hsource⟩ := h₁
  let σ := min σ₀ (r/C)
  refine ⟨σ, C, lt_min hσ₀ (div_pos hr hC), hC, ?_⟩
  intro i G
  obtain ⟨F, inv, _, _, _, _, hinv⟩ := hlimits i
  have hfields (g : ℝ) (hg : |g| < r) :
      ∀ j, 0 < (packet7C3Field G g j).re ∧ (packet7C3Field G g j).im = 0 :=
    ((hsource i 1).2 g hg).1
  let hp (g : ℝ) (hg : |g| < r) (j : ℕ) := (hfields g hg j).1
  let R := packet7C3ReferenceDensityHistory G inv r hr hp
  refine ⟨R, ?_⟩
  intro ell hell
  obtain ⟨_, hsmall, _, hlim⟩ := hinv ell (hell.trans_le (min_le_left _ _))
  have hmul : C * |ell| < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (hell.trans_le (min_le_right _ _))
  have hg : |inv ell| < r := hsmall.trans_lt hmul
  refine ⟨hsmall, hg, ?_, ?_⟩
  · have hre := (Complex.continuous_re.tendsto (ell : ℂ)).comp hlim
    simpa [R, packet7C3ReferenceDensityHistory, hg, Function.comp_def] using hre
  · intro ω
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor G ω)
    have hne : packet7C3RawDensity G (inv ell) 0 w ≠ 0 := by
      intro hz
      have hout := ((hsource i w).2 (inv ell) hg).2.1
      apply hout
      change packet7C3RawDensity G (inv ell) 0 w / packet7C3Field G (inv ell) 1 = 0
      rw [hz, zero_div]
    refine ⟨?_, fun j => packet7C3ReferenceDensityHistory_density G inv hr hp hg
      (fun k => (hfields (inv ell) hg k).2) j ω⟩
    simpa [R, packet7C3ReferenceDensityHistory, hg, w] using hne

end TiltedIsing.Impl.Reference
