-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FourierOpenLegWeightedEstimate
import Mathlib.Tactic

/-! # Finite `(2,1)` Wick-to-pilot coefficient list

For a finite UV cutoff, one marked density insertion has two fermion modes and one source
coefficient. This module exposes its actual finite mode list, applies the actual finite
`substitute`/`partialWick` contraction term by term, and replaces the adapted-periodic coefficient
by its bare Fourier datum. The scalar `(0,2)` shell multiplier is still an argument to the pilot
pairing; identifying the complete shell contraction with that multiplier is a separate 
obligation (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.TwoBlock
open GMT20Parameters
open scoped Topology FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

local notation "P" => ReferenceSamplingPlane
local notation "Mode" => ℤ × ℤ

/-- The finite mode carrier of one actual `(2,1)` density insertion, with the same UV radius as
`gmt20NativeProfileInsertion`. The two mode sums remain nested so all finite multiplicities are
preserved explicitly. -/
noncomputable def packet9Actual21ModeIndices (L : ℝ) (N : ℤ) : Finset Mode :=
  irModes (gmt20NativeUVRadius N) L

/-- The transfer of one actual finite `(2,1)` density mode term, in native momentum coordinates. -/
noncomputable def packet9Actual21ModeTransfer (D : AdaptedInfraredCutoffData) (L : ℝ)
    (a d : Mode) : P :=
  let v := (packet7C3Parameters D).modeMomentum L d -
    (packet7C3Parameters D).modeMomentum L a
  WithLp.toLp 2 ![v.1, v.2]

/-- The scalar coefficient of an actual `(2,1)` finite density term, including the GMT20
`(Z L^4)⁻¹` normalization and the adapted-periodized Fourier coefficient. -/
noncomputable def packet9Actual21ModeCoefficient (D : AdaptedInfraredCutoffData) (L : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(P, ℂ)) (i : Fin m) (a d : Mode) (w : ℤˣ) : ℂ :=
  (((packet7C3Parameters D).Z : ℂ) * (L : ℂ) ^ 4)⁻¹ *
    packet9AdaptedSpatialFourierAt D L J i w a d

/-- One actual finite `(2,1)` density mode monomial before Wick integration. The two fields, UV
cutoffs, normalization, and source coefficient are those of `gmt20NativeProfileInsertion`. -/
noncomputable def packet9Actual21ModeTerm (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(P, ℂ)) (i : Fin m) (a d : Mode) (w : ℤˣ) :
    Alg (irDim (gmt20NativeUVRadius N) L) :=
  let b := gmt20NativeUVRadius N
  let P0 := packet7C3Parameters D
  let field := fun p n χ =>
    if packet7C3UVProfile.cutoff P0 L N n = 0 then 0 else phiMode b L p n χ
  packet9Actual21ModeCoefficient D L J i a d w • (field true a w * field false d w)

/-- The same actual finite density mode term with the bare Fourier datum in place of the adapted
periodization coefficient. -/
noncomputable def packet9Actual21BareModeTerm (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(P, ℂ)) (i : Fin m) (a d : Mode) (w : ℤˣ) :
    Alg (irDim (gmt20NativeUVRadius N) L) :=
  let b := gmt20NativeUVRadius N
  let P0 := packet7C3Parameters D
  let field := fun p n χ =>
    if packet7C3UVProfile.cutoff P0 L N n = 0 then 0 else phiMode b L p n χ
  ((((P0.Z : ℂ) * (L : ℂ) ^ 4)⁻¹) *
    packet9BareProfileFourier J (fun _ => 1) i w
      (P0.modeMomentum L d - P0.modeMomentum L a)) •
        (field true a w * field false d w)

/-- The actual finite Wick-contracted coefficient at one `(a,d,w)` entry of the `(2,1)` list. -/
noncomputable def packet9Actual21WickCoefficientList (D : AdaptedInfraredCutoffData) (L : ℝ)
    (N : ℤ) (cov : Fin (irDim (gmt20NativeUVRadius N) L) → ℂ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(P, ℂ)) (i : Fin m) (a d : Mode) (w : ℤˣ) :
    Alg (irDim (gmt20NativeUVRadius N) L) :=
  partialWick cov (substitute (packet9Actual21ModeTerm D L N J i a d w))

/-- Summing the exposed finite coefficient list gives the actual `partialWick ∘ substitute` of
the adapted-periodized density vertex. -/
theorem packet9Actual21WickCoefficientList_sum (D : AdaptedInfraredCutoffData)
    {L : ℝ} (hL : 0 < L) (N : ℤ) (cov : Fin (irDim (gmt20NativeUVRadius N) L) → ℂ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(P, ℂ)) (i : Fin m) :
    ∑ a ∈ packet9Actual21ModeIndices L N, ∑ d ∈ packet9Actual21ModeIndices L N,
      ∑ w : ℤˣ, packet9Actual21WickCoefficientList D L N cov J i a d w =
    partialWick cov (substitute (packet9AdaptedSpatialDensityVertex D L N J i)) := by
  classical
  have hmode :
      ∑ a ∈ packet9Actual21ModeIndices L N, ∑ d ∈ packet9Actual21ModeIndices L N,
        ∑ w : ℤˣ, packet9Actual21ModeTerm D L N J i a d w =
      packet9AdaptedSpatialDensityVertex D L N J i := by
    unfold packet9Actual21ModeIndices packet9AdaptedSpatialDensityVertex
      packet9Actual21ModeTerm packet9Actual21ModeCoefficient
    simp [Finset.smul_sum, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  calc
    _ = partialWick cov (substitute
        (∑ a ∈ packet9Actual21ModeIndices L N, ∑ d ∈ packet9Actual21ModeIndices L N,
          ∑ w : ℤˣ, packet9Actual21ModeTerm D L N J i a d w)) := by
          simp [packet9Actual21WickCoefficientList, map_sum]
    _ = _ := congrArg (fun X => partialWick cov (substitute X)) hmode

/-- After the actual finite Wick contraction, each entry of the mode list uses the bare profile
Fourier datum at the same native transfer. This is the finite Wick-to-pilot identity for the open
density leg; the sums preserve all mode and chirality multiplicities. -/
theorem packet9Actual21WickCoefficientList_eq_bare (D : AdaptedInfraredCutoffData)
    {L : ℝ} (hL : 0 < L) (N : ℤ) (cov : Fin (irDim (gmt20NativeUVRadius N) L) → ℂ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(P, ℂ)) (i : Fin m) :
    ∑ a ∈ packet9Actual21ModeIndices L N, ∑ d ∈ packet9Actual21ModeIndices L N,
      ∑ w : ℤˣ, partialWick cov (substitute (packet9Actual21ModeTerm D L N J i a d w)) =
    ∑ a ∈ packet9Actual21ModeIndices L N, ∑ d ∈ packet9Actual21ModeIndices L N,
      ∑ w : ℤˣ, partialWick cov (substitute (packet9Actual21BareModeTerm D L N J i a d w)) := by
  classical
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro w hw
  unfold packet9Actual21ModeTerm packet9Actual21ModeCoefficient
    packet9Actual21BareModeTerm
  rw [packet9AdaptedSpatialFourierAt_eq_bare D hL J i w a d]

/-- The three-source finite UV source after Wick integration is the sum of the three actual
`(2,1)` coefficient lists. This is the finite mode-list identity used by the pilot pairing. -/
theorem packet9ThreeMarkedFiniteWick_eq_actual21Lists (D : AdaptedInfraredCutoffData)
    {L : ℝ} (hL : 0 < L) (N : ℤ)
    (J : Fin 3 → Bool → 𝓢(P, ℂ)) (t : Fin 3 → ℂ) :
    partialWick (gmt20NativeUVCovariance (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) L N)
      (substitute (gmt20SignedUVSourceTerm (packet7C3Parameters D) packet7C3UVProfile L N
        (fun i => packet9BareProfileFourier J (fun _ => 1) i) t)) =
    ∑ i : Fin 3, t i •
      ∑ a ∈ packet9Actual21ModeIndices L N, ∑ d ∈ packet9Actual21ModeIndices L N,
        ∑ w : ℤˣ, partialWick (gmt20NativeUVCovariance (packet7C3Parameters D)
          packet7C3UVProfile (packet7InitialRadius D) L N)
          (substitute (packet9Actual21ModeTerm D L N J i a d w)) := by
  classical
  rw [packet9ThreeMarkedSourceTerm_eq_spatialVertices D hL N J t]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact (packet9Actual21WickCoefficientList_sum D hL N _ J i).symm

end TiltedIsing.Impl.RG.Weak51
