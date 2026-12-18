-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUVWeightTransport
public import TiltedIsing.Impl.RG.DressedReferenceParity
import all TiltedIsing.Impl.RG.WardUVNormalizedTransport
import all TiltedIsing.Impl.RG.DressedReferenceParity
import all TiltedIsing.Impl.Reference.C3WardEven

/-! # Evenness along the signed Ward test recursion -/

public section

open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- The signed recursion with the two labelled Ward profiles stays even
at every scale and at every complex value of the two source amplitudes.
The property holds at cutoff before passing to the retained UV limit. -/
theorem packet8Ward_signedPotential_even (D : AdaptedInfraredCutoffData)
    (g : ℝ) {L : ℝ} (hL : 0 < L)
    (a b : Bool) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (t : Fin 2 → ℂ) (j : ℕ) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let z := gmt20NativeScalarRatios P packet7C3UVProfile c packet7Gaussian (g : ℂ)
    let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
    Packet9ReferenceEven (gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian
      (g : ℂ) z (packet9BareProfileFourier J (packet9InitialDensity D g)) j L t) := by
  intro P c z J
  let F := packet9BareProfileFourier J (packet9InitialDensity D g)
  induction j with
  | zero =>
    change Packet9ReferenceEven (packet7C3UVMarkLimit
      (fun N => logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
        (g : ℂ) F L N t)))
    apply seriesLimit_even
    intro N
    apply normalizedLog_even
    let R := gmt20NativeUVRadius N
    let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N
    let X := packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign a)
      (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁))
    let Y := packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign b)
      (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂))
    have hV : wardSign _ V = V := wardSign_uvVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N
    have hX : wardSign _ X = X := wardSign_density D (g : ℂ) L N _ _
    have hY : wardSign _ Y = Y := wardSign_density D (g : ℂ) L N _ _
    let Z := t 0 • X + t 1 • Y
    have hZ : wardSign _ Z = Z := by simp only [Z, map_add, map_smul, hX, hY]
    change Packet9ReferenceEven (gmt20SignedUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian (g : ℂ)
      (packet9BareProfileFourier (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂)
        (packet9InitialDensity D g)) L N t)
    rw [packet8WardSignedUVWeight_eq D g L hL N a b J₁ J₂ t]
    change Packet9ReferenceEven (gmt20NativeRestrictModes R c L
      (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
        (expTrunc (substitute V) * expTrunc (t 0 • substitute X + t 1 • substitute Y))))
    rw [← map_smul, ← map_smul, ← map_add]
    exact ward_even_restricted_weight R c L _ V Z hV hZ
  | succ j ih =>
    change Packet9ReferenceEven (logNormalized (partialWick (P.shellCovariance c L j (z j))
      (expTrunc (substitute (gmt20NativeShellInput P c L (z j)
        (gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) z F j L t))))))
    exact normalizedLog_even (packet9ReferenceWick_even _
      (packet9ReferenceExpTrunc_even (packet9ReferenceSubstitute_even
        (packet9ReferenceShellInput_even D L (z j) ih))))

end TiltedIsing.Impl.RG.Weak51
