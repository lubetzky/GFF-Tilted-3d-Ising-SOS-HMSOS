-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRetainedCoordinates
import all TiltedIsing.Impl.Reference.ReceivingParity
import Mathlib.Tactic

/-! # Parity of the physical sourced UV logarithm -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

private theorem packet9UVSourceInsertion_parity (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) (J : ℤˣ → ℝ × ℝ → ℂ) :
    parityMap _ (gmt20NativeProfileInsertion P χ L N J) =
      gmt20NativeProfileInsertion P χ L N J := by
  classical
  have hp (q : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      parityMap _ (if χ.cutoff P L N n = 0 then 0 else phiMode (gmt20NativeUVRadius N) L q n w) =
        -(if χ.cutoff P L N n = 0 then 0 else phiMode (gmt20NativeUVRadius N) L q n w) := by
    split_ifs <;> simp [Packet7R1.parityMap_phiMode]
  simp only [gmt20NativeProfileInsertion, map_smul, map_sum, map_mul, hp, neg_mul_neg]

private theorem packet9UVSignedWeight_parity (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (g : ℂ) {m : ℕ}
    (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (L : ℝ) (N : ℤ) (t : Fin m → ℂ) :
    parityMap _ (gmt20SignedUVWeight P χ c v g J L N t) =
      gmt20SignedUVWeight P χ c v g J L N t := by
  let X := substitute (gmt20NativeUVVertex P χ v g L N + gmt20SignedUVSourceTerm P χ L N J t)
  have hX : parityMap _ X = X := by
    unfold X substitute gmt20SignedUVSourceTerm
    simp only [Packet7R1.parityMap_exteriorMap, map_add, map_sum, map_smul,
      Packet7R1.parityMap_nativeUVVertex, packet9UVSourceInsertion_parity]
  unfold gmt20SignedUVWeight gmt20NativeRestrictModes
  rw [Packet7R1.parityMap_exteriorMap, Packet7R1.parityMap_partialWick,
    Packet7R1.parityMap_expTrunc hX]

private theorem packet9UV_coord_eq_zero_of_parity {d : ℕ} (S : Finset (Fin (4*d)))
    (hS : Odd S.card) (V : Alg d) (hV : parityMap _ V = V) :
    (basis d).coord S V = 0 := by
  classical
  let Q := (basis d).coord S
  have hQ : Q.comp (parityMap _).toLinearMap = -Q := by
    apply (basis d).ext
    intro U
    change Q (parityMap _ (basis d U)) = -Q (basis d U)
    rw [Packet7R1.parityMap_basis, map_smul, smul_eq_mul]
    by_cases hUS : U = S
    · subst U
      simp [hS.neg_one_pow]
    · have hzero : Q (basis d U) = 0 := by
        dsimp only [Q]
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hUS)]
      rw [hzero, mul_zero, neg_zero]
  have hz := DFunLike.congr_fun hQ V
  change Q (parityMap _ V) = -Q V at hz
  rw [hV] at hz
  have hzero : (2 : ℂ) * Q V = 0 := by
    rw [two_mul]
    exact (congrArg (Q V + ·) hz).trans (add_neg_cancel (Q V))
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

/-- The retained finite-cutoff sourced logarithm has zero odd field
coordinates at every coupling and every choice of source amplitudes. -/
theorem packet9UV_projectedCoord_eq_zero_of_odd
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) {m : ℕ}
    (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (g : ℂ) (t : Fin m → ℂ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) (hS : Odd S.card) :
    let c := packet7InitialRadius D
    coordV2 S (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
        c packet7Gaussian g J L N t)) = 0 := by
  intro c
  have hS' : S ≠ ∅ := by
    intro h
    subst S
    simp at hS
  rw [packet9UVPositiveField_projectedCoord_eq D g J L N t hS']
  exact packet9UV_coord_eq_zero_of_parity S hS _
    (Packet7R1.parityMap_logNormalized (packet9UVSignedWeight_parity _ _ _ _ _ J L N t))

end TiltedIsing.Impl.RG.Weak51
