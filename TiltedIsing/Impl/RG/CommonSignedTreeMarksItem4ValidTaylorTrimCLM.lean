-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
public import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidTaylorTrimSeries
import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorTrimDerivative
import Mathlib.Tactic

/-! # Taylor remainder as a bounded linear map -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The actual Taylor remainder is continuous and complex linear between
the two output norm charts at the same shell. The input chart has the
spatial reserve needed by the sampled trim. -/
theorem KernelChart.taylorRem_exists_clm_of_valid
    (D : KernelChart) (hD : D.loc = .taylor) (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1)) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ cap →
      ∀ (j : ℕ) {b : ℝ} (hb : 0 < b),
        let s := infraredScale D.shell (j + 1)
        let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        let Q : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ, b, s, hb, hs⟩
        let P : JetKernelTreeNormParameters := ⟨κ, b, s, hb, hs⟩
        ∃ L : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p P,
          ∀ V, (L V).val = D.rem (j + 1) V.val := by
  let sampler : JetSamplingKernel := D.sampler
  obtain ⟨cap, hcap, hrem⟩ := D.taylorRem_sum_of_mass_of_valid hD hValid
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap j b hb s hs Q P
  obtain ⟨C, hC, hrem⟩ := hrem κ hκ hκcap
  have hC' : 0 ≤ C := zero_le_one.trans hC
  let empty : KernelRoots D.p := ⟨Empty, Empty.elim, Empty.elim⟩
  have hempty : (∑' i, (empty.term i).normAt (Real.sqrt 2 * κ) b s) < ⊤ := by
    simp [empty]
  have hBound := (hrem j b hb empty hempty).2.1
  have hv : @JetSamplingKernel.Valid D.sampler D.shell (j + 1) := hValid j
  have htrim (V : JetKernel D.p) : D.rem (j + 1) V = V.trim D.shell (j + 1) := by
    unfold KernelChart.rem
    rw [hD]
  have hbnd (V : JetKernel D.p) : (V.trim D.shell (j + 1)).normAt P.κ P.ρ P.s ≤
      ENNReal.ofReal C * V.normAt Q.κ Q.ρ Q.s := by
    rw [← htrim]
    exact hBound V
  obtain ⟨L, hL⟩ := jetFixedTrim_exists_clm_of_normBound P Q (mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ)
    D.shell (j + 1) hv C hC' hbnd
  exact ⟨L, fun V => (hL V).trans (htrim V.val).symm⟩

end TiltedIsing.Impl.RG.Packet3
