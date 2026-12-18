-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedEstimate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedOrderBridge
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorGaussianNormalOrders

/-! # Scalar readout of the prepared inputs at the receiving shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

noncomputable section

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The true vacuum order is the scalar coordinate of the sampled logarithm.
The outgoing projection preserves the scalar, including at zero cutoff. -/
theorem physicalT3PreparedVacuumOrder_eq_sampledLogScalar
    (j r : ℕ) (P : Algebra G.modes) :
    physicalT3PreparedVacuumOrder G A u P j r =
      grassmannScalarPart G.modes ((physicalT3HybridSampledShells G A u).logOrder j P r) := by
  rw [physicalT3HybridSampledShells_logOrder_eq_prepared, finiteVolumeBBFGridLogCoefficient,
    PhysicalT3Successor.scalarPart_gaussianLogOrder, physicalT3PreparedVacuumOrder]

/-- The common torus suffix reads the vacuum order on its actual incoming
prepared polynomial at the receiving shell. -/
theorem physicalT3HybridOrderFrom_eq_preparedLogScalar
    (o j r : ℕ) (P : Algebra G.modes) :
    let Q := if o = j then P else
      physicalT3HybridPreparedOf G A u j (physicalT3HybridMomentFrom G A u (o + 1)
        (physicalT3PreparedStep G A u o P) (j - (o + 1)))
    physicalT3HybridOrderFrom G A u o P j r =
      grassmannScalarPart G.modes ((physicalT3HybridSampledShells G A u).logOrder j Q r) := by
  intro Q
  by_cases h : o = j
  · simpa only [physicalT3HybridOrderFrom, Q, if_pos h] using
      physicalT3PreparedVacuumOrder_eq_sampledLogScalar G A u j r P
  · simp only [physicalT3HybridOrderFrom, Q, if_neg h, physicalT3HybridVacuumOrder_eq_prepared,
      physicalT3PreparedVacuumOrder_eq_sampledLogScalar]

/-- The based difference of two torus suffixes is the cross-input scalar
response at the source amplitude minus that at zero. Absolute summability of
these responses suffices, together with the centered series of one suffix. -/
theorem physicalT3CenteredReadoutFrom_sub_eq_vacuumResponses_of_summable
    {E : Finset CoefficientRgEdge} (P₀ P₁ : CoefficientRgFiniteSource E → Algebra G.modes)
    (o j : ℕ) (X : CoefficientRgFiniteSource E) :
    let L (P : CoefficientRgFiniteSource E → Algebra G.modes) Y :=
      physicalT3HybridOrderFrom G A u o (P Y) j
    let δ Y r := L P₁ Y (r + 1) - L P₀ Y (r + 1)
    Summable (fun r => L P₀ X r - L P₀ 0 r) →
    Summable (δ X) → Summable (δ 0) →
    physicalT3CenteredReadoutFrom G A u o P₁ j X -
      physicalT3CenteredReadoutFrom G A u o P₀ j X = (∑' r, δ X r) - ∑' r, δ 0 r := by
  intro L δ hBase hX h₀
  let D Y r := L P₁ Y r - L P₀ Y r
  have hZero (P : CoefficientRgFiniteSource E → Algebra G.modes) (Y : CoefficientRgFiniteSource E) :
      L P Y 0 = 0 := by
    simp only [L, physicalT3HybridOrderFrom_eq_preparedLogScalar,
      physicalT3HybridSampledShells_logOrder_eq_prepared]
    simp [finiteVolumeBBFGridLogCoefficient, firstSourceOrdinaryLogCoefficient]
  have hDZero Y : D Y 0 = 0 := by simp only [D, hZero, sub_self]
  have hDX : Summable (D X) := (summable_nat_add_iff 1).mp hX
  have hD₀ : Summable (D 0) := (summable_nat_add_iff 1).mp h₀
  have hSplit (r : ℕ) :
      L P₁ X r - L P₁ 0 r = (L P₀ X r - L P₀ 0 r) + (D X r - D 0 r) := by
    dsimp only [D]
    ring
  change (∑' r, (L P₁ X r - L P₁ 0 r)) - (∑' r, (L P₀ X r - L P₀ 0 r)) = _
  simp_rw [hSplit]
  rw [hBase.tsum_add (hDX.sub hD₀), add_sub_cancel_left, hDX.tsum_sub hD₀,
    hDX.tsum_eq_zero_add, hD₀.tsum_eq_zero_add, hDZero, hDZero, zero_add, zero_add]

end

end TiltedIsing.Impl.RG.Packet3
