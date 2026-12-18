-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeInsertion
public import TiltedIsing.Impl.Reference.NativeComplexDisc
import Mathlib.Tactic

/-! # Signed receiving columns before the continuum readout -/

public section

open Filter Finset
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

section Projection

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Propagate through the remainder transfers from the birth scale to the
receiving scale. At or below the birth scale this is the identity. -/
@[expose] def sourceRemainderEvolution (R : ℕ → E →ₗ[ℂ] E)
    (birth : ℕ) : ℕ → E →ₗ[ℂ] E
  | 0 => LinearMap.id
  | j + 1 => if birth ≤ j then (R j).comp (sourceRemainderEvolution R birth j)
    else LinearMap.id

theorem sourceRemainderEvolution_self (R : ℕ → E →ₗ[ℂ] E) (j : ℕ) :
    sourceRemainderEvolution R j j = LinearMap.id := by
  cases j with
  | zero => rfl
  | succ j => simp [sourceRemainderEvolution]

/-- The signed expansion of a remainder with a scalar-driven local forcing,
indexed by the birth scale of each forcing. -/
theorem source_remainder_eq_signed_birth_sum (R : ℕ → E →ₗ[ℂ] E) (u X : ℕ → E)
    (q : ℕ → ℂ) (hstep : ∀ j, X (j + 1) = R j (X j) + q j • u j) (j : ℕ) :
    X j = sourceRemainderEvolution R 0 j (X 0) +
      ∑ t ∈ range j, q t • sourceRemainderEvolution R (t + 1) j (u t) := by
  induction j with
  | zero => simp [sourceRemainderEvolution]
  | succ j ih =>
    have h0 : sourceRemainderEvolution R 0 (j + 1) (X 0) =
        R j (sourceRemainderEvolution R 0 j (X 0)) := by
      simp [sourceRemainderEvolution]
    have hsum :
        (∑ t ∈ range j, R j (q t • sourceRemainderEvolution R (t + 1) j (u t))) =
        ∑ t ∈ range j, q t • sourceRemainderEvolution R (t + 1) (j + 1) (u t) := by
      apply sum_congr rfl
      intro t ht
      rw [sourceRemainderEvolution, ite_eq_left (show t + 1 ≤ j from mem_range.mp ht), LinearMap.comp_apply, map_smul]
    rw [hstep, ih, map_add, map_sum, sum_range_succ, h0, hsum, sourceRemainderEvolution_self,
      LinearMap.id_apply, add_assoc]

/-- The normalized logarithm transfer followed by removal of its outgoing
local source part. The projection can vary with the receiving depth. -/
@[expose] def trimSourceTransfer (T : ℕ → E →ₗ[ℂ] E) (read : ℕ → E →ₗ[ℂ] ℂ)
    (unit : ℕ → E) (j : ℕ) : E →ₗ[ℂ] E :=
  T j - ((read (j + 1)).smulRight (unit (j + 1))).comp (T j)

/-- Split the whole source at a receiving scale into its local part and the
propagated initial and earlier local remainders. -/
theorem source_eq_signed_birth_rows
    (T : ℕ → E →ₗ[ℂ] E) (read : ℕ → E →ₗ[ℂ] ℂ) (unit X : ℕ → E)
    (hstep : ∀ j, X (j + 1) = T j (X j)) (j : ℕ) :
    let q := fun j => read j (X j)
    let R := trimSourceTransfer T read unit
    X j = (sourceRemainderEvolution R 0 j (X 0 - q 0 • unit 0) +
      ∑ t ∈ range j, q t • sourceRemainderEvolution R (t + 1) j (R t (unit t))) +
      q j • unit j := by
  let q : ℕ → ℂ := fun j => read j (X j)
  let R := trimSourceTransfer T read unit
  let Y : ℕ → E := fun j => X j - q j • unit j
  have hsplit (k : ℕ) : X k = Y k + q k • unit k := (sub_add_cancel ..).symm
  have htrim (k : ℕ) : Y (k + 1) = R k (X k) := by
    change X (k + 1) - read (k + 1) (X (k + 1)) • unit (k + 1) = _
    rw [hstep]
    rfl
  have hY (k : ℕ) : Y (k + 1) = R k (Y k) + q k • R k (unit k) := by
    rw [htrim, hsplit k, map_add, map_smul]
  exact (hsplit j).trans
    (congrArg (fun z => z + q j • unit j)
      (source_remainder_eq_signed_birth_sum R (fun t => R t (unit t)) Y q hY j))

/-- The finite-volume recursion for the actual receiving coefficient. It
separates its immediately preceding local insertion, each earlier projected
remainder, and the independently supplied initial source remainder. -/
theorem source_probe_eq_signed_receiving_rows
    (T : ℕ → E →ₗ[ℂ] E) (read : ℕ → E →ₗ[ℂ] ℂ) (unit X : ℕ → E)
    (hstep : ∀ j, X (j + 1) = T j (X j)) (j : ℕ) :
    let q := fun j => read j (X j)
    let R := trimSourceTransfer T read unit
    q (j + 1) = q j * read (j + 1) (T j (unit j)) +
      (∑ t ∈ range j, q t * read (j + 1)
        (T j (sourceRemainderEvolution R (t + 1) j (R t (unit t))))) +
      read (j + 1) (T j (sourceRemainderEvolution R 0 j (X 0 - q 0 • unit 0))) := by
  intro q R
  change read (j + 1) (X (j + 1)) = _
  rw [hstep]
  have hj := congrArg (fun z => read (j + 1) (T j z))
    (source_eq_signed_birth_rows T read unit X hstep j)
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at hj
  exact hj.trans (by dsimp only [q, R]; abel)

end Projection

open GMT20Parameters TwoBlock

/-- The actual finite-volume source trajectory has the same signed split
as the projected linear recurrence. The observation map may incorporate the
native field divisor before taking limits. -/
theorem nativeSourcePotential_eq_signed_receiving_rows
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ) (v : GMT20NativePotential)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (read : ℕ → Alg (irDim c L) →ₗ[ℂ] ℂ)
    (unit : ℕ → Alg (irDim c L)) (j : ℕ) :
    let T := fun t => nativeSourceTransfer P χ c v g t L
    let X := fun t => gmt20NativeSourcePotential P χ c v g w w t L
    let q := fun t => read t (X t)
    let R := trimSourceTransfer T read unit
    q (j + 1) = q j * read (j + 1) (T j (unit j)) +
      (∑ t ∈ range j, q t * read (j + 1)
        (T j (sourceRemainderEvolution R (t + 1) j (R t (unit t))))) +
      read (j + 1) (T j (sourceRemainderEvolution R 0 j (X 0 - q 0 • unit 0))) :=
  source_probe_eq_signed_receiving_rows (E := Alg (irDim c L))
    (fun t => nativeSourceTransfer P χ c v g t L) read unit
    (fun t => gmt20NativeSourcePotential P χ c v g w w t L)
    (fun t => nativeSourcePotential_succ_eq_transfer P χ c v g w w t L) j

/-- Doubling the adapted antiperiodic period halves the momentum at the very
same mesh index. -/
theorem adaptedMode_double_period (L : ℝ) (n : ℤ × ℤ) :
    adaptedMode (2 * L) n = ((adaptedMode L n).1 / 2, (adaptedMode L n).2 / 2) := by
  unfold adaptedMode
  exact Prod.ext (by rw [div_mul_eq_div_div]; ring) (by rw [div_mul_eq_div_div]; ring)

/-- In Fourier integration units the covariance has the additional factor
four from the squared period, on top of the factor two for the line. -/
theorem shellCovariance_double_period (P : GMT20Parameters) (c L : ℝ)
    (j : ℕ) (z : ℂ) (w : ℤˣ) (n : ℤ × ℤ)
    (hn : n ∈ irModes c L) (hn' : n ∈ irModes c (2 * L)) :
    P.shellCovariance c (2 * L) (j + 1) z (irEquiv c (2 * L) (⟨n, hn'⟩, w)) =
      8 * P.shellCovariance c L j z (irEquiv c L (⟨n, hn⟩, w)) := by
  simp only [shellCovariance, Equiv.symm_apply_apply, modeMomentum, mul_div_assoc]
  rw [adaptedMode_double_period, shellLine_halve]
  push_cast
  ring

/-- For a diagonal source the exterior-order probe is exactly the native
local quadratic readout, including its exterior sign and area factor. -/
theorem nativeSourceProbe_eq_twoPointKernel (c L : ℝ) (n : ℤ × ℤ) (w : ℤˣ)
    (V : Alg (irDim c L)) :
    nativeSourceProbe c L n w w V = twoPointKernel c L V n w := by
  classical
  unfold nativeSourceProbe twoPointKernel
  split
  · simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, pairCoeff]
    rw [ite_eq_right (not_lt_of_ge (phiIdx_false_lt_true _).le), Finset.pair_comm]
    ring
  · rfl

open TiltedIsing.Impl.RG

/-- The finite-volume receiving observation in outgoing field units.
The native readout uses the zero-momentum limit of this probe. -/
@[expose] noncomputable def nativeOutgoingProbe (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ :=
  (nativeDivisor D g j)⁻¹ • nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w

/-- A unit local density in outgoing fields has its incoming monomial
multiplied by the native divisor. It is constant over the retained momenta. -/
@[expose] noncomputable def nativeSourceUnit (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) : Alg (irDim (packet7InitialRadius D) L) :=
  nativeDivisor D g j • localQuadratic (packet7InitialRadius D) L (fun v =>
    if v = w then 1 else 0) (fun _ => (0, 0))

/-- Projection of the unit local density at any available diagonal mode is
one after the field division. -/
theorem nativeOutgoingProbe_unit {D : AdaptedInfraredCutoffData} {g : ℂ}
    (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (j : ℕ) (hdiv : nativeDivisor D g j ≠ 0) :
    nativeOutgoingProbe D g w L j (nativeSourceUnit D g w L j) = 1 := by
  simp only [nativeOutgoingProbe, nativeSourceUnit, LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [nativeSourceProbe_eq_twoPointKernel,
    twoPointKernel_localQuadratic (packet7InitialRadius D) hL _ _ hn w]
  simp [hdiv]

/-- The complex outgoing readout is the large-volume probe divided once by
the divisor. The incoming field product is cancelled before the limit. -/
theorem complexOutgoingDensity_eq_probe_divisor (D : AdaptedInfraredCutoffData) (g : ℂ)
    (j : ℕ) (w : ℤˣ)
    (hfield : gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j ≠ 0) :
    packet7C3ComplexOutgoingDensity D g j w =
      (Filter.limUnder Filter.atTop (fun L : ℝ =>
        nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w
          (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
            (packet7InitialRadius D) packet7Gaussian g w w j L))) / nativeDivisor D g j := by
  have hsucc : gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g (j + 1) =
      gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g j * nativeDivisor D g j := by
    simp [gmt20NativeField, nativeDivisor, prod_range_succ, mul_assoc]
  rw [packet7C3ComplexOutgoingDensity, nativeRawSource_eq_field_mul_probe_limit, hsucc]
  exact mul_div_mul_left _ _ hfield

/-- Once the projected finite-volume coefficient has a limit, its value in
outgoing units is the calibrated readout of the actual native run. -/
theorem nativeDensity_tendsto_of_probe
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hfield : gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j ≠ 0)
    {p : ℂ}
    (hprobe : Tendsto (fun L : ℝ => nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w
      (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g w w j L)) atTop (𝓝 p)) :
    Tendsto (fun L : ℝ => nativeOutgoingProbe D g w L j
      (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g w w j L) /
      packet7C3ComplexOutgoingDensity D g 0 w) atTop
      (𝓝 (packet7C3ComplexDensity D g j w)) := by
  rw [packet7C3ComplexDensity, complexOutgoingDensity_eq_probe_divisor D g j w hfield,
    hprobe.limUnder_eq]
  simpa only [nativeOutgoingProbe, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    using (hprobe.div_const (nativeDivisor D g j)).div_const
      (packet7C3ComplexOutgoingDensity D g 0 w)

end TiltedIsing.Impl.Reference.Packet7R1
