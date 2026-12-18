-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLatticeConvolution
public import TiltedIsing.Impl.RG.RenormalizedTreeCutoffFourier
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic

/-!
# Central momentum representatives for lattice Fourier series

 A momentum is reduced modulo the reciprocal
lattice only inside the spectral pairing. Kernel coefficients and
the recursion are not projected.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- The angular lattice character is multiplicative in momentum. -/
theorem jetLatticeCharacter_momentum_add (q r : ℝ × ℝ) (x : ℤ × ℤ) :
    renormalizedLatticeCharacter (q + r) x =
      renormalizedLatticeCharacter q x * renormalizedLatticeCharacter r x := by
  simp only [renormalizedLatticeCharacter, sourceMomentumDot, Prod.fst_add,
    Prod.snd_add, add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- Reciprocal momenta remain reciprocal under negation. -/
theorem jetReciprocalMomentum_neg {q : ℝ × ℝ} (hq : InfraredReciprocalMomentum q) :
    InfraredReciprocalMomentum (-q) := by
  obtain ⟨m, n, rfl⟩ := hq
  refine ⟨-m, -n, ?_⟩
  ext <;> simp

/-- Lattice Fourier series agree at momenta differing by a reciprocal
vector, term by term, even before a convergence premise is supplied. -/
theorem jetLatticeFourier_eq_of_reciprocal_sub (A : ℤ × ℤ → ℂ)
    (q r : ℝ × ℝ) (hqr : InfraredReciprocalMomentum (q - r)) :
    jetLatticeFourier A q = jetLatticeFourier A r := by
  unfold jetLatticeFourier
  apply tsum_congr
  intro x
  have hh := jetLatticeCharacter_momentum_add (-r) (-(q - r)) x
  have hs : -r + -(q - r) = -q := by abel
  rw [hs, renormalizedLatticeCharacter_eq_one_of_reciprocal (jetReciprocalMomentum_neg hqr),
    mul_one] at hh
  rw [hh]

/-- An angular momentum has a central-chart representative with
exactly the same lattice Fourier series. The chart includes its
boundary, and reciprocal conservation is retained explicitly. -/
theorem jetMomentum_centralRepresentative (q : ℝ × ℝ) :
    ∃ r : ℝ × ℝ, ‖r‖ ≤ Real.pi ∧ InfraredReciprocalMomentum (q - r) ∧
      ∀ A : ℤ × ℤ → ℂ, jetLatticeFourier A q = jetLatticeFourier A r := by
  let r : ℝ × ℝ := (toIcoMod Real.two_pi_pos (-Real.pi) q.1,
    toIcoMod Real.two_pi_pos (-Real.pi) q.2)
  have hr : ‖r‖ ≤ Real.pi := by
    rw [Prod.norm_def]
    apply max_le
    · have hh := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) q.1
      change |toIcoMod Real.two_pi_pos (-Real.pi) q.1| ≤ Real.pi
      rw [abs_le]
      constructor <;> linarith [hh.1, hh.2]
    · have hh := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) q.2
      change |toIcoMod Real.two_pi_pos (-Real.pi) q.2| ≤ Real.pi
      rw [abs_le]
      constructor <;> linarith [hh.1, hh.2]
  have hqr : InfraredReciprocalMomentum (q - r) := by
    refine ⟨toIcoDiv Real.two_pi_pos (-Real.pi) q.1,
      toIcoDiv Real.two_pi_pos (-Real.pi) q.2, ?_⟩
    ext
    · change q.1 - toIcoMod Real.two_pi_pos (-Real.pi) q.1 = _
      rw [self_sub_toIcoMod]
      simp [zsmul_eq_mul, mul_comm]
    · change q.2 - toIcoMod Real.two_pi_pos (-Real.pi) q.2 = _
      rw [self_sub_toIcoMod]
      simp [zsmul_eq_mul, mul_comm]
  exact ⟨r, hr, hqr, fun A => jetLatticeFourier_eq_of_reciprocal_sub A q r hqr⟩

end TiltedIsing.Impl.RG
