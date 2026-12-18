-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingRows
import Mathlib.Tactic

/-! # The birth columns and initial remainder of the native lag recursion -/

public section

open Filter Finset
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

section FiniteVolume

variable (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)

/-- The signed shell transfer on the selected native run. -/
@[expose] noncomputable def nativeReceivingTransfer (j : ℕ) :
    Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] Alg (irDim (packet7InitialRadius D) L) :=
  nativeSourceTransfer (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius D) packet7Gaussian g j L

/-- Use the initial projected density to calibrate every finite-volume insertion. -/
@[expose] noncomputable def nativeCalibratedInsertion (j : ℕ) : Alg (irDim (packet7InitialRadius D) L) :=
  (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ •
    gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g w w j L

/-- Subtract the outgoing local source before propagating its remainder. -/
@[expose] noncomputable def nativeReceivingRemainder (j : ℕ) :
    Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] Alg (irDim (packet7InitialRadius D) L) :=
  trimSourceTransfer (nativeReceivingTransfer D g L) (nativeOutgoingProbe D g w L)
    (nativeSourceUnit D g w L) j

/-- The finite-volume probe calibrated by the initial native outgoing
density, in the same units as the infinite-period readout. -/
@[expose] noncomputable def nativeFiniteDensity (j : ℕ) : ℂ :=
  nativeOutgoingProbe D g w L j (nativeCalibratedInsertion D g w L j)

/-- The contribution of a unit local birth after propagation of its signed
projected remainder. The zero-lag column subtracts the direct field carry. -/
@[expose] noncomputable def nativeBirthColumn (j t : ℕ) : ℂ :=
  let T := nativeReceivingTransfer D g L
  let R := nativeReceivingRemainder D g w L
  let unit := nativeSourceUnit D g w L
  let read := nativeOutgoingProbe D g w L
  if t = j then read (j + 1) (T j (unit j)) - nativeCarry D j g
  else read (j + 1) (T j (sourceRemainderEvolution R (t + 1) j (R t (unit t))))

/-- The propagated initial remainder, with its initial local source
subtracted at the finite-volume probe before taking a limit. -/
@[expose] noncomputable def nativeInitialColumn (j : ℕ) : ℂ :=
  nativeOutgoingProbe D g w L (j + 1) (nativeReceivingTransfer D g L j
    (sourceRemainderEvolution (nativeReceivingRemainder D g w L) 0 j
      (nativeCalibratedInsertion D g w L 0 - nativeFiniteDensity D g w L 0 • nativeSourceUnit D g w L 0)))

/-- Exact finite-volume receiving rows, in the calibrated outgoing fields. -/
theorem nativeFiniteDensity_succ_eq_receiving_rows (j : ℕ) :
    nativeFiniteDensity D g w L (j + 1) =
      nativeCarry D j g * nativeFiniteDensity D g w L j +
      (∑ t ∈ range (j + 1), nativeBirthColumn D g w L j t * nativeFiniteDensity D g w L t) +
      nativeInitialColumn D g w L j := by
  let T := nativeReceivingTransfer D g L
  let X := nativeCalibratedInsertion D g w L
  let q := nativeFiniteDensity D g w L
  let R := nativeReceivingRemainder D g w L
  let unit := nativeSourceUnit D g w L
  let read := nativeOutgoingProbe D g w L
  have hstep (t : ℕ) : X (t + 1) = T t (X t) := by
    dsimp only [X, T, nativeCalibratedInsertion, nativeReceivingTransfer]
    rw [nativeSourcePotential_succ_eq_transfer, map_smul]
  have h := source_probe_eq_signed_receiving_rows (E := Alg (irDim (packet7InitialRadius D) L))
    T read unit X hstep j
  change q (j + 1) = q j * read (j + 1) (T j (unit j)) +
      (∑ t ∈ range j, q t * read (j + 1)
        (T j (sourceRemainderEvolution R (t + 1) j (R t (unit t))))) +
      nativeInitialColumn D g w L j at h
  have heq : (∑ t ∈ range j, nativeBirthColumn D g w L j t * q t) =
      ∑ t ∈ range j, q t * read (j + 1)
        (T j (sourceRemainderEvolution R (t + 1) j (R t (unit t)))) := by
    apply sum_congr rfl
    intro t ht
    rw [nativeBirthColumn, ite_eq_right (Nat.ne_of_lt (mem_range.mp ht)), mul_comm]
  rw [show nativeFiniteDensity D g w L = q from rfl, h, sum_range_succ, heq]
  rw [show nativeBirthColumn D g w L j j =
    read (j + 1) (T j (unit j)) - nativeCarry D j g by simp [nativeBirthColumn, read, T, unit]]
  ring

end FiniteVolume

/-- Taking the limit of the diagonal probe gives the calibrated finite-volume
density limit that appears in the receiving recursion. -/
theorem nativeFiniteDensity_tendsto_of_probe (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hfield : gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j ≠ 0)
    {p : ℂ}
    (hprobe : Tendsto (fun L : ℝ => nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w
      (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g w w j L)) atTop (𝓝 p)) :
    Tendsto (fun L : ℝ => nativeFiniteDensity D g w L j) atTop
      (𝓝 (packet7C3ComplexDensity D g j w)) := by
  unfold nativeFiniteDensity nativeCalibratedInsertion
  simpa only [map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    nativeDensity_tendsto_of_probe D g w j hfield hprobe

/-- The signed finite-volume identity passes through the large-period limit
if the same signed receiving columns converge. The initial remainder is
folded into the maximal lag using the calibrated zero-shell density. -/
theorem nativeComplexDensity_succ_of_receiving_limits
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {k : ℕ → ℕ → ℂ} {u : ℕ → ℂ}
    (hcal : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (hq : ∀ j, Tendsto (fun L : ℝ => nativeFiniteDensity D g w L j) atTop
      (𝓝 (packet7C3ComplexDensity D g j w)))
    (hk : ∀ j t, t ≤ j → Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t) atTop
      (𝓝 (k j t)))
    (hu : ∀ j, Tendsto (fun L : ℝ => nativeInitialColumn D g w L j) atTop (𝓝 (u j)))
    (j : ℕ) :
    let q := fun t => packet7C3ComplexDensity D g t w
    let K := fun l => k j (j - l) + if l = j then u j else 0
    q (j + 1) = nativeCarry D j g * q j +
      ∑ l ∈ range (j + 1), K l * q (j - l) := by
  let q := fun t => packet7C3ComplexDensity D g t w
  have hs : Tendsto (fun L : ℝ => ∑ t ∈ range (j + 1),
      nativeBirthColumn D g w L j t * nativeFiniteDensity D g w L t) atTop
      (𝓝 (∑ t ∈ range (j + 1), k j t * q t)) :=
    tendsto_finsetSum _ (fun t ht => (hk j t (Nat.lt_succ_iff.mp (mem_range.mp ht))).mul (hq t))
  have h := ((tendsto_const_nhds (x := nativeCarry D j g)).mul (hq j)).add hs |>.add (hu j)
  have he := tendsto_nhds_unique (hq (j + 1)) (h.congr' (Eventually.of_forall
    (fun L => (nativeFiniteDensity_succ_eq_receiving_rows D g w L j).symm)))
  change q (j + 1) = nativeCarry D j g * q j +
    ∑ l ∈ range (j + 1), (k j (j - l) + if l = j then u j else 0) * q (j - l)
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
  have hzero : q 0 = 1 := by
    change packet7C3ComplexDensity D g 0 w = 1
    rw [packet7C3ComplexDensity, div_self hcal]
  have hreflect : (∑ l ∈ range (j + 1), k j (j - l) * q (j - l)) =
      ∑ t ∈ range (j + 1), k j t * q t := by
    simpa using sum_range_reflect (fun t => k j t * q t) (j + 1)
  rw [sum_ite_eq' _ _ (fun l => u j * q (j - l)),
    ite_eq_left (mem_range.mpr (Nat.lt_succ_self j)), Nat.sub_self, hzero, mul_one,
    hreflect, ← add_assoc]
  exact he

end TiltedIsing.Impl.Reference.Packet7R1
