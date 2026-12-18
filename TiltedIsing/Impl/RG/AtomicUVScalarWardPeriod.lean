-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicUVScalarWardReadout
import TiltedIsing.Impl.Reference.C3WardUVScalarVolume
import TiltedIsing.Impl.Reference.C3WardUVDiscGuard

/-! # Transfer of the Ward two-label plane limit -/

public section

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

open Filter Set TiltedIsing.Impl.Reference
open GMT20Parameters TwoBlock
open scoped Topology

/-- The signed Ward scalar limit transfers to the actual derivative-first
scalar, with the natural UV cutoff cofinal in the integer cutoff. -/
theorem derivativeFirstPeriod_of_wardLimit (D : AdaptedInfraredCutoffData)
    (g : ℝ) (a b : Bool) (J₁ J₂ : Profile) (v : ℂ)
    (hCut : ∀ᶠ L : ℝ in atTop,
      Tendsto (packet9UVScalarDFAt D g (labels a b J₁ J₂) L) atTop
        (𝓝 (packet9UVScalarDFLim D g (labels a b J₁ J₂) L)))
    (hVac : ∀ᶠ L : ℝ in atTop, ∀ᶠ N : ℤ in atTop,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (g : ℂ) L N) ≠ 0)
    (hPlane : Tendsto (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
      scalarPart (packet7C3WardZeroStopWeights D (g : ℂ) L.val N
        (packet8ChiralitySign a) (packet8ChiralitySign b)
        (packet8ProfileFourier J₁) (packet8ProfileFourier J₂)).1.mixedLog) atTop (𝓝 v)) :
    Tendsto (packet9UVScalarDFLim D g (labels a b J₁ J₂)) atTop (𝓝 v) := by
  apply tendsto_comp_val_Ici_atTop.mp
  refine hPlane.congr' ?_
  have hSide : Tendsto (fun L : Ici (1 : ℝ) => L.val) atTop atTop :=
    tendsto_comp_val_Ici_atTop.mpr tendsto_id
  filter_upwards [hSide.eventually hCut, hSide.eventually hVac] with L hUV hV
  have hNat : Tendsto (fun N : ℕ => (N : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRead := (hUV.comp hNat).congr' (hNat.eventually hV |>.mono fun N hN => by
    simpa only [packet7C3WardZeroStopWeights, Function.comp_apply] using
      derivativeFirstFinite_eq_wardMixedLog D g (zero_lt_one.trans_le L.property)
        (N : ℤ) a b J₁ J₂ hN)
  exact hRead.limUnder_eq

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
