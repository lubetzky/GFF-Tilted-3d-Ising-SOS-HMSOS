-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedReceiverProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedRate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusReceive
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusWhite
import Mathlib.Tactic

/-! # The actual weighted receiver profile from selected-member bounds

The torus receive identities reduce the black columns to the weighted resolvent and the white
columns to an identity term plus the weighted resolvent-line convolution. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Reindex the actual receiver profile by the quotient site and its black/white flag. -/
theorem uvPinnedReceiverProfile_eq_sum_siteColor
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ)
    (root : HexCoord) (a sc c₀ : ℝ) (α : JetLeg) :
    uvPinnedReceiverProfile G ix C J root a sc c₀ α =
      ∑ x : X[T], ∑ b : Bool,
        uvSectionOwnerProfileWeight T root a sc c₀ x *
          ∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
            ((if b then jetWhiteLabel w else jetBlackLabel w,
              JetMultiIndex.zero), torusFirstStepModeQuotientEquiv T x) (α, 0)‖ := by
  classical
  let term : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ := fun site =>
    uvSectionOwnerProfileWeight T root a sc c₀ site.1 *
      ∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
        ((if site.2 then jetWhiteLabel w else jetBlackLabel w,
          JetMultiIndex.zero), torusFirstStepModeQuotientEquiv T site.1) (α, 0)‖
  calc
    _ = ∑ site : QuotientHexVertex (rgPeriodLattice T.basis), term site := by
      change (∑ j : Fin (2 * G.sitePairs), term (G.sites j)) = _
      exact Equiv.sum_comp G.sites term
    _ = ∑ x : X[T], ∑ b : Bool, term (x, b) := by
      change (∑ site : X[T] × Bool, term site) = _
      have hu : @Finset.univ (QuotientHexVertex (rgPeriodLattice T.basis))
          (rgBerezinVertexFintype T) =
        @Finset.univ (X[T] × Bool) (instFintypeProd X[T] Bool) := by
        ext site
        simp
      rw [hu, Fintype.sum_prod_type]
    _ = _ := rfl

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

