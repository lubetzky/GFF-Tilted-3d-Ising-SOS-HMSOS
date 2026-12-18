-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteSourceCertificate
public import TiltedIsing.Impl.Transfer.HmsosMilestoneBLeaves

/-! # Height at the single certified representative -/

public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing RG Lozenge
open TiltedIsing.Impl.Height
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The scalar spectrum with compact-uniform punctured error and the
finite-test limit for all compatible spectral and inverse-transpose data
(Theorem 5.54 [`thm:height-spectral-density`]; Theorem 5.58 [`thm:dimer-height-gff`]). -/
@[expose] def HeightAt (ν : StationaryErgodicLozengeLaw)
    (A : Plane ≃ₗ[ℝ] Plane) (e r C : ℝ) : Prop :=
  (∃ a, ∃ d : Plane → ℝ, Measurable d ∧
    CenteredHeightScalarSpectralDensity (hmsosDiagonalHeightLaw ν) d a A ∧
    ∀ p ∈ heightSpectralSquare, 0 < ‖p‖ → ‖p‖ < r →
      |d p - a / ‖A p‖ ^ 2| ≤ C * ‖p‖ ^ (-2 + e)) ∧
  ∀ a (d : Plane → ℝ) (L : Plane ≃ₗ[ℝ] Plane),
    CenteredHeightScalarSpectralDensity (hmsosDiagonalHeightLaw ν) d a A →
    HmsosInverseTranspose A L →
    HasGFFScalingLimit (hmsosDiagonalHeightLaw ν) (Real.sqrt (a / |LinearMap.det A.toLinearMap|)) L

/-- Uniform height data on the bulk members of the specified physical
family. The temperature threshold and error constants precede the
active slice, slope and weight. -/
@[expose] def SelectedHeightOn {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K}
    {W : CoefficientRgCompactLiquidWeightSet} (B : HmsosCanonicalPhysicalBulkFamily K hK W) : Prop :=
  ∃ e r C t : ℝ, 0 < e ∧ 0 < r ∧ 0 ≤ C ∧ 0 < t ∧
    ∀ β (ht : max B.β₀ t ≤ β) (hb : β ∈ ((FH K hK).slice β).betaRange)
      x y (hθ : (x, y) ∈ K) w (hw : w ∈ W.weights),
      let Q := B.bulk β ((le_max_left _ _).trans ht) hb (x, y) (rangeH K hK hθ) w hw
      ∀ ν, HmsosCanonicalMatchedSectorAt K hK hb hθ B.MP ν w Q.cutoff Q.matched →
        HeightAt ν Q.matched.dispersion.AD e r C

/-- The height leaf. The selected family supplies both finite-source
inputs and the height conclusions at its own members. -/
@[expose] def HmsosJointSelectedHeightLeaf : Prop :=
  ∀ K (hK : CompactPositiveSlopes K) W,
    ∃ B : HmsosCanonicalPhysicalBulkFamily K hK W,
      HmsosFiniteSourceCertificate B ∧ HmsosCanonicalTwistedComparisonInput B ∧ SelectedHeightOn B

end TiltedIsing.Impl.Transfer

end
