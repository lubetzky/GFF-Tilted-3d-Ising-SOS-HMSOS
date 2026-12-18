-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticLowFormSubtraction
public import TiltedIsing.Impl.RG.JetKernelQuarticLowFormSubtraction
public import TiltedIsing.Impl.RG.JetKernelGeneralTrimSectors
public import TiltedIsing.Impl.RG.JetKernelClassOperations
public import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-! # Full subtraction on the physical low-function carrier

§5.4.1 [`sec:infrared-scales`].
The actual Taylor trimming of every finite kernel is its original low
form minus the actual local readout. Null quadratic sectors are removed
by the proved physical momentum separation; quartic repeated labels
cancel by the exterior projection before absolute values.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Full general-output subtraction, with no assumption that the input
is a canonical flow value. The field radius is on the actual sampling
plateau and the physical carrier supplies its momentum separation. -/
theorem JetKernel.FiniteAt.trim_subtraction_lowEquivalent
    (W : RenormalizedQuasiparticleInteraction) {K : JetKernel W.fermiPoint}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : W.radius ≤ JetSamplingKernel.plateau D k) (hRπ : W.radius < Real.pi) :
    (K.trim D k).LowEquivalent W.radius
      (K.add ((JetKernel.localize W.fermiPoint (infraredScale D k)
        (K.localReadout (infraredScale D k))).smul (-1))) := by
  apply (K.trim_subtraction_lowEquivalent_iff D k W.radius).mpr
  constructor
  · intro φ hφ
    have hredK : K.reduce.FiniteAt κ ρ s := (K.reduce_normAt_le κ ρ s).trans_lt hK
    have hh := hredK.trim_quadratic_lowForm_subtraction_of_reduce_eq hκ hρ hs
      K.reduce_idempotent D k hd W.radius_pos hR hRπ φ hφ
    rw [K.trim_reduce_eq,K.localReadout_reduce] at hh
    let L := JetKernel.localize W.fermiPoint (infraredScale D k) (K.localReadout (infraredScale D k))
    have hLF : L.FiniteAt κ ρ s :=
      (JetKernel.localize_isOnsite W.fermiPoint (infraredScale D k) _).finiteAt_of_degree_bound 4
        (JetKernel.localize_value_eq_zero_of_four_lt W.fermiPoint (infraredScale D k) _) κ ρ s
    have he := (hK.reduce_lowEquivalent W hκ.le hρ hs hRπ).add_of_finiteAt
      (JetKernel.LowEquivalent.refl W.radius (L.smul (-1))) hredK hK
        (hLF.smul (-1)) (hLF.smul (-1)) hκ.le hρ hs
    exact hh.trans (he 0 φ hφ)
  · intro φ hφ
    exact hK.trim_quartic_lowForm_subtraction hκ hρ hs D k hd hR hRπ.le φ hφ

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.FiniteAt.trim_subtraction_lowEquivalent`

```lean
theorem JetKernel.FiniteAt.trim_subtraction_lowEquivalent
 (W: RenormalizedQuasiparticleInteraction) {K: JetKernel W.fermiPoint}
 {κ ρ s: ℝ} (hK: K.FiniteAt κ ρ s)
 (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: W.radius ≤ JetSamplingKernel.plateau D k) (hRπ : W.radius < Real.pi):
 (K.trim D k).LowEquivalent W.radius
 (K.add ((JetKernel.localize W.fermiPoint (infraredScale D k)
 (K.localReadout (infraredScale D k))).smul (-1)))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
