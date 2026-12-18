-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeCutoffMatching
import Mathlib.Tactic

/-!
# Fourier action of the full covariant convolution

§5.4.1 [`sec:infrared-scales`]; Step 1 of the proof of Proposition 5.12 [`st:first-external`]. Reanchoring occurs only in the
Fourier/norm proof. Conservation is the reciprocal total character of
the full kernel and external Fourier test, not a pinned-child assertion.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Fourier characters have modulus one on every lattice tuple. -/
theorem infraredLatticeFourierPhase_norm {n : ℕ}
    (q : Fin n → ℝ × ℝ) (x : Fin n → ℤ × ℤ) :
    ‖infraredLatticeFourierPhase q x‖ = 1 := by
  simp [infraredLatticeFourierPhase, Complex.norm_exp]

/-- Independent occurrence displacements multiply the Fourier characters. -/
theorem infraredLatticeFourierPhase_add {n : ℕ}
    (q : Fin n → ℝ × ℝ) (x y : Fin n → ℤ × ℤ) :
    infraredLatticeFourierPhase q (fun i => x i + y i) =
      infraredLatticeFourierPhase q x * infraredLatticeFourierPhase q y := by
  have hd (i : Fin n) : sourceMomentumDot (q i) (rgIntegerDisplacement (x i + y i)) =
      sourceMomentumDot (q i) (rgIntegerDisplacement (x i)) +
        sourceMomentumDot (q i) (rgIntegerDisplacement (y i)) := by
    simp [sourceMomentumDot, rgIntegerDisplacement, mul_add]
    ring
  simp only [infraredLatticeFourierPhase, hd, Finset.sum_add_distrib,
    Complex.ofReal_add, mul_add, Complex.exp_add]

/-- A reciprocal momentum has trivial character at every lattice point. -/
theorem renormalizedLatticeCharacter_eq_one_of_reciprocal {k : ℝ × ℝ}
    (hk : InfraredReciprocalMomentum k) (a : ℤ × ℤ) :
    renormalizedLatticeCharacter k a = 1 := by
  obtain ⟨m,n,rfl⟩ := hk
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨m * a.1 + n * a.2, ?_⟩
  simp only [sourceMomentumDot, rgIntegerDisplacement]
  push_cast
  ring

/-- The product of the actual kernel and its full Fourier test is
translation invariant on the conserving set. -/
theorem RenormalizedCovariantKernel.fourierIntegrand_translate
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel n k)
    (q : Fin n → ℝ × ℝ) (hc : InfraredReciprocalMomentum (k + ∑ i, q i))
    (x : Fin n → ℤ × ℤ) (a : ℤ × ℤ) :
    K.value (fun i => x i + a) * infraredLatticeFourierPhase q (fun i => x i + a) =
      K.value x * infraredLatticeFourierPhase q x := by
  rw [K.translate, infraredLatticeFourierPhase_translate]
  change K.value x * renormalizedLatticeCharacter k a *
      (infraredLatticeFourierPhase q x * renormalizedLatticeCharacter (∑ i, q i) a) = _
  calc
    _ = (K.value x * infraredLatticeFourierPhase q x) *
        (renormalizedLatticeCharacter k a * renormalizedLatticeCharacter (∑ i, q i) a) := by ring
    _ = _ := by
      rw [← renormalizedLatticeCharacter_add_momentum,
        renormalizedLatticeCharacter_eq_one_of_reciprocal hc, mul_one]

/-- Reduced Fourier coefficient of a full covariant kernel. Its center
character is retained in K; reciprocal conservation is used when this
coefficient is interpreted as the per-volume physical action. -/
@[expose] noncomputable def RenormalizedCovariantKernel.relativeFourier
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k)
    (q : Fin (n + 1) → ℝ × ℝ) : ℂ :=
  ∑' z : RGAnchoredPositionTuple n, K.value z.1 * infraredLatticeFourierPhase q z.1

/-- Exact displacement identity, including the displaced anchor leg.
The conservation character, rather than a norm estimate, removes the
extra center phase. -/
theorem RenormalizedCovariantKernel.shift_relativeFourier
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k)
    (b : Fin (n + 1) → ℤ × ℤ) (q : Fin (n + 1) → ℝ × ℝ)
    (hc : InfraredReciprocalMomentum (k + ∑ i, q i)) :
    (K.shift b).relativeFourier q = infraredLatticeFourierPhase q b * K.relativeFourier q := by
  let e := renormalizedRelativeShiftEquiv b
  have he (z : RGAnchoredPositionTuple n) :
      K.value (fun i => z.1 i - b i) * infraredLatticeFourierPhase q z.1 =
        infraredLatticeFourierPhase q b *
          (K.value (e z).1 * infraredLatticeFourierPhase q (e z).1) := by
    have ht := K.fourierIntegrand_translate q hc (fun i => z.1 i - b i) (b 0)
    have hp := infraredLatticeFourierPhase_add q (fun i => z.1 i - b i) b
    have hv : (fun i => z.1 i - b i + b i) = z.1 := by funext i; abel
    rw [hv] at hp
    rw [hp]
    change _ = infraredLatticeFourierPhase q b *
      (K.value (fun i => z.1 i - b i + b 0) *
        infraredLatticeFourierPhase q (fun i => z.1 i - b i + b 0))
    rw [ht]
    ring
  simp only [RenormalizedCovariantKernel.relativeFourier, RenormalizedCovariantKernel.shift]
  simp_rw [he]
  rw [tsum_mul_left]
  exact congrArg (fun m => infraredLatticeFourierPhase q b * m)
    (e.tsum_eq (fun z => K.value z.1 * infraredLatticeFourierPhase q z.1))

/-- The absolute relative Fourier mass is the unweighted pinned norm. -/
theorem RenormalizedCovariantKernel.tsum_enorm_value
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k) :
    (∑' z : RGAnchoredPositionTuple n, ‖K.value z.1‖ₑ) = K.pinnedNorm (fun _ => 1) := by
  rw [K.pinnedNorm_eq_anchorMass _ 0]
  simp only [RenormalizedCovariantKernel.anchorMass, add_zero, mul_one, ofReal_norm]

/-- Joint absolute convergence justifying the Fourier/convolution
interchange. This is proved from finite masses before Fubini is applied. -/
theorem RenormalizedCovariantKernel.externalFourier_joint_summable
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k)
    (c : (Fin (n + 1) → ℤ × ℤ) → ℂ) (q : Fin (n + 1) → ℝ × ℝ)
    (hK : K.pinnedNorm (fun _ => 1) ≠ ⊤) (hc : (∑' b, ‖c b‖ₑ) ≠ ⊤) :
    Summable (fun p : (Fin (n + 1) → ℤ × ℤ) × RGAnchoredPositionTuple n =>
      c p.1 * (K.shift p.1).value p.2.1 * infraredLatticeFourierPhase q p.2.1) := by
  apply Summable.of_norm
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  apply ne_of_lt
  have hp (z : RGAnchoredPositionTuple n) : ‖infraredLatticeFourierPhase q z.1‖ₑ = 1 := by
    rw [← ofReal_norm, infraredLatticeFourierPhase_norm, ENNReal.ofReal_one]
  calc
    _ = ∑' b, ∑' z : RGAnchoredPositionTuple n,
        ‖c b‖ₑ * ‖(K.shift b).value z.1‖ₑ := by
      rw [ENNReal.tsum_prod']
      simp only [enorm_mul, hp, mul_one]
    _ = (∑' b, ‖c b‖ₑ) * K.pinnedNorm (fun _ => 1) := by
      simp_rw [ENNReal.tsum_mul_left, RenormalizedCovariantKernel.tsum_enorm_value,
        RenormalizedCovariantKernel.shift_pinnedNorm]
      exact ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top hc.lt_top hK.lt_top

/-- Full position convolution has exactly its expected Fourier multiplier
on the conserving carrier. This is an identity about the position kernel,
not an independently declared Fourier representative. -/
theorem RenormalizedCovariantKernel.convolveExternal_relativeFourier
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k)
    (c : (Fin (n + 1) → ℤ × ℤ) → ℂ) (q : Fin (n + 1) → ℝ × ℝ)
    (hK : K.pinnedNorm (fun _ => 1) ≠ ⊤) (hc : (∑' b, ‖c b‖ₑ) ≠ ⊤)
    (hq : InfraredReciprocalMomentum (k + ∑ i, q i)) :
    (K.convolveExternal c).relativeFourier q =
      (∑' b, c b * infraredLatticeFourierPhase q b) * K.relativeFourier q := by
  have hj := K.externalFourier_joint_summable c q hK hc
  change (∑' z : RGAnchoredPositionTuple n,
    (∑' b, c b * (K.shift b).value z.1) * infraredLatticeFourierPhase q z.1) = _
  simp_rw [← tsum_mul_right]
  rw [hj.tsum_comm]
  simp_rw [mul_assoc, tsum_mul_left]
  change (∑' b, c b * (K.shift b).relativeFourier q) = _
  simp_rw [K.shift_relativeFourier _ q hq]

end TiltedIsing.Impl.RG
