-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeTest
public import TiltedIsing.Impl.Reference.GMT17NativeChartSampler
public import TiltedIsing.Impl.RG.JetKernelSmoothLowProbe
import all TiltedIsing.Impl.Reference.GMT17NativeChartFourier
import all TiltedIsing.Impl.Reference.GMT17NativeChartSampler
import Mathlib.Tactic

/-! # Native and cell evaluations of the same slow packets -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory
open scoped ContDiff

/-- Transport the density with the cell Jacobian applied once per packet.
The Fourier coordinate is the signed relative cell momentum. -/
noncomputable def preparedParentCellDensity {j : ℕ} (b : Packet j) (k : Momentum) : ℂ :=
  (1 / 2 : ℂ) * b.density (-chartCellMomentum k)

/-- The change of Fourier coordinates preserves smoothness. -/
theorem preparedParentCellDensity_smooth {j : ℕ} (b : Packet j) :
    ContDiff ℝ ∞ (preparedParentCellDensity b) := by
  exact contDiff_const.mul (b.smooth.comp (by unfold chartCellMomentum; fun_prop))

private theorem preparedParentCellDensity_zero (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (b : Packet j) (k : Momentum)
    (hk : chartCellSamplingRadius D j < momentumNorm k) :
    preparedParentCellDensity b k = 0 := by
  have hb : b.density (-chartCellMomentum k) = 0 := by
    by_contra hn
    have hactive : cutoffLift j (-chartCellMomentum k) ≠ 0 := b.supported hn
    have hphys : (2 : ℝ) ^ j * momentumNorm (-chartCellMomentum k) < 2 * Real.pi / 3 := by
      apply lt_of_not_ge
      intro h
      cases j with
      | zero => omega
      | succ j =>
        exact hactive (GMT17NativeShell.theta_zero GMT17NativeShell.width_pos
          GMT17NativeShell.width_le_half_pi (by unfold GMT17NativeShell.width; linarith))
    have hr : momentumNorm (-chartCellMomentum k) < (2 * Real.pi / 3) / (2 : ℝ) ^ j :=
      (lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    apply (not_lt_of_ge hk.le)
    calc
      _ = Real.sqrt 2 * momentumNorm (-chartCellMomentum k) := chartCellMomentum_norm k
      _ < Real.sqrt 2 * ((2 * Real.pi / 3) / (2 : ℝ) ^ j) :=
        mul_lt_mul_of_pos_left hr (by positivity)
      _ ≤ chartCellSamplingRadius D j := by
        unfold chartCellSamplingRadius
        rw [max_eq_left hj, ← mul_div_assoc]
        exact le_max_right _ _
  rw [preparedParentCellDensity, hb, mul_zero]

/-- The chart low function of one printed packet, at a specified charge.
Its spectral measure lies on the native sampler's plateau. -/
noncomputable def preparedParentCellPacket (D : InfraredShellData) {j : ℕ}
    (b : Packet j) (α : Fin 4) : JetLowFunction (chartCellSamplingRadius D j) α :=
  JetLowFunction.ofSmoothDensity _ α (preparedParentCellDensity b)
    (preparedParentCellDensity_smooth b)

private theorem preparedParentCellDensity_boundary_zero (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (b : Packet j) (x : Fin 2 → ℝ)
    (hx : ∃ i, 1 / 2 ≤ |x i|) :
    infraredUnitChart (preparedParentCellDensity b) x = 0 := by
  let k : Momentum := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
  apply preparedParentCellDensity_zero D hj b k
  apply (chartCellSamplingRadius_lt D j).trans
  obtain ⟨i, hi⟩ := hx
  have hπ (t : ℝ) (ht : 1 / 2 ≤ |t|) : Real.pi / 2 < |2 * Real.pi * t| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  fin_cases i
  · exact (hπ _ hi).trans_le (coord_le_momentumNorm k).1
  · exact (hπ _ hi).trans_le (coord_le_momentumNorm k).2

/-- The chart test family selects the same charge at each occurrence as
the printed charge test. Every other charge has zero density there. -/
noncomputable def preparedParentCellProbe (D : InfraredShellData) {j n : ℕ}
    (q : Probe j n) : JetLowFamily (chartCellSamplingRadius D j) n :=
  fun i α => preparedParentCellPacket D
    (if q.color i = α then q.packet i else ⟨0, contDiff_const, by simp⟩) α

/-- All derivative labels of the first occurrence of the common packet
are summable in the chart low form. -/
theorem preparedParentCellProbe_summableFirst (D : InfraredShellData) {j n : ℕ}
    (hj : 1 ≤ j) (q : Probe j (n + 1)) :
    (preparedParentCellProbe D q).SummableFirst := by
  intro a
  let b : Packet j := if q.color 0 = a.1 then q.packet 0 else ⟨0, contDiff_const, by simp⟩
  exact JetLowFunction.ofSmoothDensity_jet_summable _ a.1 _ (preparedParentCellDensity_smooth b)
    (preparedParentCellDensity_zero D hj b) (preparedParentCellDensity_boundary_zero D hj b) a.2

/-- On any physical occurrence, the common packet is the chart low
function at the real inverse cell coordinate, times the inverse
Majorana coefficient. Keeping the real coordinate also covers words
whose prepared displacement stencil is off the charge's sublattice. -/
theorem preparedParentChargePacket_at_real_cell (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (b : Packet j) (γ α : Fin 4) (x : Position) :
    let y := x - chartCellSite α 0
    let z : ℂ := ⟨((y.1 : ℝ) + y.2) / 2, ((y.1 : ℝ) - y.2) / 2⟩
    packetAt (preparedParentChargePacket b γ α) x =
      chartMajoranaInverseEntry γ α * (preparedParentCellPacket D b α).value z := by
  intro y z
  rw [preparedParentChargePacket_at]
  congr 1
  have hjet := JetLowFunction.ofSmoothDensity_jet_value (chartCellSamplingRadius D j) α
    (preparedParentCellDensity b) (preparedParentCellDensity_smooth b)
    (preparedParentCellDensity_zero D hj b) JetMultiIndex.zero z
  simp only [JetLowFunction.jet_zero, jetDerivativePolynomial_zero, mul_one] at hjet
  change _ = (JetLowFunction.ofSmoothDensity _ α _ _).value z
  rw [hjet]
  let f (k : Momentum) := Complex.exp (Complex.I * (momentumPairing k (z.re, z.im) : ℂ)) *
    b.density (-chartCellMomentum k)
  have hf (p : Momentum) :
      f (-(p.1 + p.2, p.1 - p.2)) = positionCharacter (-p) y * b.density p := by
    have hp : -chartCellMomentum (-(p.1 + p.2, p.1 - p.2)) = p := by
      apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
    simp only [f, hp]
    congr 1
    unfold positionCharacter
    congr 1
    dsimp only [momentumPairing, z, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  have hvol := chartCellFourier_integral f
  simp_rw [hf] at hvol
  rw [packetAt, hvol, shellInverseFourierInterpolation]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hfun (k : Momentum) :
      preparedParentCellDensity b k * Complex.exp (Complex.I * (momentumPairing k (z.re, z.im) : ℂ)) =
        (1 / 2 : ℂ) * f k := by
    dsimp only [f, preparedParentCellDensity]
    ring
  simp_rw [hfun, integral_const_mul]
  rfl

/-- On the canonical lattice the real coordinate gives precisely the
zeroth jet used in the signed chart row. -/
theorem preparedParentChargePacket_at_lowValue (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (b : Packet j) (γ α : Fin 4) (x : Position) :
    packetAt (preparedParentChargePacket b γ α) (chartCellSite α x) =
      chartMajoranaInverseEntry γ α *
        (preparedParentCellPacket D b α).value (jetShellSite x) := by
  have h := preparedParentChargePacket_at_real_cell D hj b γ α (chartCellSite α x)
  have hy : chartCellSite α x - chartCellSite α 0 = chartCellDisplacement x := by
    have he := chartCellSite_add α 0 x
    rw [zero_add] at he
    rw [he]
    abel
  dsimp only at h
  rw [hy] at h
  convert h using 3
  apply Complex.ext <;> simp [chartCellDisplacement, jetShellSite]

end TiltedIsing.Impl.Reference.GMT17Printed
