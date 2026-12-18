-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import Mathlib.Tactic

/-! # Degree grouping of the signed canonical colour series -/

public section

namespace TiltedIsing.Impl.RG

/-- An absolutely convergent colour series can be grouped into the
complete input degrees and their finite selection and colour fibres. -/
theorem jetKernelOneStepColor_tsum_grouped_of_summable
    {M : Type*} [NormedAddCommGroup M] [CompleteSpace M] {r : ℕ} (hr : 0 < r)
    (f : JetKernelOneStepColorDatum r → M) (hf : Summable (fun d => ‖f d‖)) :
    (∑' d, f d) = ∑' dg : Fin r → ℕ,
      ∑ b : {b // b ∈ jetKernelOneStepRetainedBox dg}, ∑ S, ∑ c,
        f (jetKernelOneStepDatumOfFiber hr dg b.val S c) := by
  classical
  let e := (jetKernelOneStepCanonicalEquiv hr).symm
  let g := f ∘ e
  have hg : Summable g := (e.summable_iff.mpr hf.of_norm)
  rw [← e.tsum_eq f]
  change (∑' z, g z) = _
  refine hg.tsum_sigma.trans ?_
  apply tsum_congr
  intro dg
  have h₁ := hg.sigma_factor dg
  refine h₁.tsum_sigma.trans ?_
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro b _
  have h₂ := h₁.sigma_factor b
  refine h₂.tsum_sigma.trans ?_
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro S _
  rw [tsum_fintype]
  rfl

end TiltedIsing.Impl.RG

end
