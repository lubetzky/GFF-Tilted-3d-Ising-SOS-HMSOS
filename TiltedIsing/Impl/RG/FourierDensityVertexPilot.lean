-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailAdapted
import Mathlib.Tactic

/-! # Open-leg Fourier pilot

The first finite-volume bridge for route (c), at the concrete GMT20 density insertion. The profile
is periodized over the adapted lattice `x + (Mᵀ)⁻¹(n₁L,n₂L)` and integrated over its fundamental
domain. The proved coefficient identity rewrites the actual `(2,1)` list's source term in the
finite-torus UV step `gmt20SignedUVPotential` as a sum of these spatial density insertions. This is only the vertex
representation: the second-order contraction with the `(0,2)` scalar shell, its weighted spatial
representatives, and the UV-then-volume limit are not treated here.

Source: the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; adapted periodization and Fourier data are in
`ReferenceTerminalTailAdapted.lean`.
-/

@[expose] public section

open MeasureTheory
open scoped Topology FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Transfer Grassmann
open TiltedIsing.Impl.Reference.TwoBlock
open GMT20Parameters

/-- Fourier coefficient at one actual finite-torus momentum transfer, obtained by integrating the
adapted-periodized spatial profile over its fundamental domain. Restricting the definition to mode
differences keeps the integral on the dual lattice where the adapted Fourier theorem supplies its
integrability. -/
noncomputable def packet9AdaptedSpatialFourierAt (D : AdaptedInfraredCutoffData) (L : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (i : Fin m) (w : ℤˣ)
    (a d : ℤ × ℤ) : ℂ :=
  ∫ x in packet9AdaptedTorus (packet7C3Parameters D) L,
    packet9AdaptedPeriodize (packet7C3Parameters D) L (J i (decide (w = 1))) x *
      Complex.exp (-(Complex.I * (GMT20Parameters.dot
        ((packet7C3Parameters D).modeMomentum L d - (packet7C3Parameters D).modeMomentum L a)
        (x 0, x 1) : ℝ) : ℂ))

/-- At every finite-torus momentum transfer, the adapted spatial coefficient is exactly the bare
Fourier datum consumed by GMT20's density vertex. This is the Fourier-coefficient theorem from
the adapted-periodization module, specialized to the native chart. -/
theorem packet9AdaptedSpatialFourierAt_eq_bare (D : AdaptedInfraredCutoffData)
    {L : ℝ} (hL : 0 < L) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (i : Fin m) (w : ℤˣ) (a d : ℤ × ℤ) :
    packet9AdaptedSpatialFourierAt D L J i w a d =
        packet9BareProfileFourier J (fun _ => 1) i w
          ((packet7C3Parameters D).modeMomentum L d - (packet7C3Parameters D).modeMomentum L a) := by
  exact packet9AdaptedPeriodize_insertionData D hL J i w a d

/-- The `(2,1)` pilot's individual marked density vertex, written with the spatial Fourier data on
the adapted torus. The argument `i` selects one of the three marked sources. -/
noncomputable def packet9AdaptedSpatialDensityVertex (D : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (i : Fin m) : Alg (irDim (gmt20NativeUVRadius N) L) :=
  let P := packet7C3Parameters D
  let b := gmt20NativeUVRadius N
  let field := fun p n w => if packet7C3UVProfile.cutoff P L N n = 0 then 0 else phiMode b L p n w
  (((P.Z : ℂ) * (L : ℂ) ^ 4)⁻¹) •
    ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ w : ℤˣ,
      packet9AdaptedSpatialFourierAt D L J i w a d • (field true a w * field false d w)

/-- The spatially periodized vertex is the actual Fourier density vertex used by the finite-torus
potential. The equality is coefficientwise at `k_d-k_a`; the complete `gmt20SignedUVPotential`
therefore keeps its existing interaction and scalar terms unchanged while this marked source is
rewritten. -/
theorem packet9AdaptedSpatialDensityVertex_eq_native (D : AdaptedInfraredCutoffData)
    {L : ℝ} (hL : 0 < L) (N : ℤ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (i : Fin m) :
    packet9AdaptedSpatialDensityVertex D L N J i =
      gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
        (packet9BareProfileFourier J (fun _ => 1) i) := by
  classical
  unfold packet9AdaptedSpatialDensityVertex gmt20NativeProfileInsertion
  simp_rw [packet9AdaptedSpatialFourierAt_eq_bare D hL J i]

/-- For three marked tests, the source term used by `gmt20SignedUVPotential` is the sum of the
actual finite-torus density vertices, each with its adapted spatial representative. This establishes
the finite-volume vertex leg of route (c), before any Wick contraction or limit. -/
theorem packet9ThreeMarkedSourceTerm_eq_spatialVertices (D : AdaptedInfraredCutoffData)
    {L : ℝ} (hL : 0 < L) (N : ℤ)
    (J : Fin 3 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (t : Fin 3 → ℂ) :
    gmt20SignedUVSourceTerm (packet7C3Parameters D) packet7C3UVProfile L N
        (fun i => packet9BareProfileFourier J (fun _ => 1) i) t =
      ∑ i : Fin 3, t i • packet9AdaptedSpatialDensityVertex D L N J i := by
  classical
  unfold gmt20SignedUVSourceTerm
  simp_rw [← packet9AdaptedSpatialDensityVertex_eq_native D hL N J]

end TiltedIsing.Impl.RG.Weak51
