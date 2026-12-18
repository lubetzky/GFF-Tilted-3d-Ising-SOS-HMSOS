-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYStep1CouplingSeries
public import TiltedIsing.Impl.RG.GaussianUVYStep1FormalLogIdentity
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open GMT20Parameters
open scoped BigOperators

/-- The normalized coupling derivative of an unlogged marked readout is its
corresponding finite Gaussian moment coefficient. -/
theorem packet8UVMarkedMomentReadout_iteratedDeriv
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) (S : Finset (Fin 2)) (r : ℕ) :
    (r.factorial : ℂ)⁻¹ * iteratedDeriv r
      (fun u : ℂ => packet8UVMarkedMomentReadout D L N J S u) 0 =
      let d := irDim (gmt20NativeUVRadius N) L
      let B := gmt20NativeUVBareColourMap d
      let V := gmt20NativeUVVertex (packet7C3Parameters D) packet7C3UVProfile
        packet7Gaussian 1 L N
      let C := Matrix.diagonal (gmt20NativeUVCovariance (packet7C3Parameters D)
        packet7C3UVProfile (packet7InitialRadius D) L N)
      let marked := ((S.sort (fun i j : Fin 2 => i ≤ j)).map (fun i =>
        B (gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile
          L N (J i)))).prod
      if r < 4 * d + 1 then
        (r.factorial : ℂ)⁻¹ * gaussianCovarianceFunctional C ((B V) ^ r * marked)
      else 0 := by
  classical
  let d := irDim (gmt20NativeUVRadius N) L
  let B := gmt20NativeUVBareColourMap d
  let V := gmt20NativeUVVertex (packet7C3Parameters D) packet7C3UVProfile
    packet7Gaussian 1 L N
  let C := Matrix.diagonal (gmt20NativeUVCovariance (packet7C3Parameters D)
    packet7C3UVProfile (packet7InitialRadius D) L N)
  let marked := ((S.sort (fun i j : Fin 2 => i ≤ j)).map (fun i =>
    B (gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N (J i)))).prod
  let b : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ *
    gaussianCovarianceFunctional C ((B V) ^ k * marked)
  have hpoly : packet8UVMarkedMomentReadout D L N J S = fun u : ℂ =>
      ∑ k ∈ Finset.range (4 * d + 1), u ^ k * b k := by
    funext u
    change (∑ k ∈ Finset.range (4 * d + 1), (k.factorial : ℂ)⁻¹ * u ^ k *
        gaussianCovarianceFunctional C ((B V) ^ k * marked)) = _
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [b]
    ring
  rw [hpoly]
  have h := packet8UV_finitePolynomial_taylorCoeff b (4 * d + 1) r
  simpa only [b, d, C, B, V, marked] using h

end TiltedIsing.Impl.RG.Weak51

end
