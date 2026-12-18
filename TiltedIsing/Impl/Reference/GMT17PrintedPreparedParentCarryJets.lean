-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCarryTransport
public import TiltedIsing.Impl.Reference.GMT17NativeShellProfile
import all TiltedIsing.Impl.Reference.GMT17NativeChartQuarticReinsertion
import TiltedIsing.Impl.RG.JetKernelLocalSymbols
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # The prescribed quartic carry in cell momenta -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped Topology Asymptotics

/-- The offset of the two white occurrences in the conserving cell symbol. -/
noncomputable def preparedParentCarryPhase (q : Fin 4 → Momentum) : ℝ :=
  (chartCellMomentum (q 1)).1 + (chartCellMomentum (q 3)).1

/-- The ordered folded coefficient of one printed onsite endpoint with
prescribed weight, including the inverse Majorana determinant. -/
noncomputable def preparedParentPrintedCarryStart (w : ℂ) (x : Position)
    (q : Fin 4 → Momentum) : ℂ :=
  w * (Matrix.of fun γ α : Fin 4 => chartNativeSlowWave q x γ α).det

theorem preparedParentPrintedCarryStart_eq (w : ℂ) (x : Position) (q : Fin 4 → Momentum)
    (hq : ∑ α, chartSignedPhysicalMomentum q α = 0) :
    preparedParentPrintedCarryStart w x q =
      (w / 4) * Complex.exp ((preparedParentCarryPhase q : ℂ) * Complex.I) := by
  let A := Matrix.of fun γ α : Fin 4 => chartMajoranaInverseEntry γ α
  let v (α : Fin 4) := positionCharacter (chartSignedPhysicalMomentum q α) (x - chartCellSite α 0)
  have hm : (Matrix.of fun γ α => chartNativeSlowWave q x γ α) =
      A * Matrix.diagonal v := by
    ext γ α
    rw [Matrix.mul_diagonal]
    rfl
  rw [preparedParentPrintedCarryStart, hm, Matrix.det_mul, Matrix.det_diagonal,
    show A.det = 1 / 4 from chartMajoranaInverseEntry_det, chartNativeSlowWave_phase q x hq]
  unfold preparedParentCarryPhase
  ring

/-- The defect at the inserted quartic, as a function of the relative phase. -/
noncomputable def preparedParentCarryTransport (w : ℂ) (θ : ℝ) : ℂ :=
  (w / 2) * (Complex.exp ((θ : ℂ) * Complex.I) - 1)

/-- At each positive shell use the prescribed quartic of that shell.
The cell coefficient is half the fine-lattice coefficient. -/
theorem preparedParentCanonicalCarry_sub_eq (D : InfraredShellData) (j : ℕ)
    (V : JetKernel chartCellFermi) (h : ℕ → JetFlowLocalVector × ℂ) :
    let w := 2 * (h (j + 1)).1.2.2
    let out := (chartTwoStartUnitCandidate D).rootOut V h (j + 1)
    ∃ i : out.Ix, ∀ q : Fin 4 → Momentum, (∑ α, chartSignedPhysicalMomentum q α = 0) →
      preparedParentPrintedCarryStart w 0 q + preparedParentPrintedCarryStart w e₁ q -
        (out.term i).symbol 3 id q = preparedParentCarryTransport w (preparedParentCarryPhase q) := by
  intro w out
  obtain ⟨i, hi⟩ := preparedParentCanonicalCarry_address (chartTwoStartUnitCandidate D) V h j
  refine ⟨i, fun q hq => ?_⟩
  have hK : out.term i = jetLocalQuartic chartCellFermi (h (j + 1)).1.2.2 := hi
  have hs : (out.term i).symbol 3 id q = (h (j + 1)).1.2.2 :=
    (congrArg (fun K : JetKernel chartCellFermi => K.symbol 3 id q) hK).trans
      (jetLocalQuartic_symbol chartCellFermi (h (j + 1)).1.2.2 q)
  rw [preparedParentPrintedCarryStart_eq w 0 q hq, preparedParentPrintedCarryStart_eq w e₁ q hq,
    hs, preparedParentCarryTransport]
  dsimp only [w]
  ring

@[simp] theorem preparedParentCarryTransport_zero (w : ℂ) :
    preparedParentCarryTransport w 0 = 0 := by
  simp [preparedParentCarryTransport]

/-- Along a cell momentum ray whose offset phase is t·θ, the linear
coefficient is (w/2)·iθ. In the diagonal ray θ = 2 this is i·w. -/
theorem preparedParentCarryTransport_hasDerivAt (w : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => preparedParentCarryTransport w (t * θ))
      ((w / 2) * ((θ : ℂ) * Complex.I)) 0 := by
  let c := (θ : ℂ) * Complex.I
  have hd := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const c).cexp.sub_const 1).const_mul
    (w / 2)
  simpa [preparedParentCarryTransport, c, Complex.ofReal_mul, mul_assoc] using hd

/-- After the quadratic Taylor coefficient the remainder is cubic in the phase. -/
theorem preparedParentCarryTransport_sub_quadratic_le (w : ℂ) (θ : ℝ) (hθ : |θ| ≤ 1) :
    ‖preparedParentCarryTransport w θ - (w / 2) *
      (((θ : ℂ) * Complex.I) - (θ : ℂ)^2 / 2)‖ ≤ ‖w / 2‖ * |θ| ^ 3 := by
  let x := (θ : ℂ) * Complex.I
  have hx : ‖x‖ = |θ| := by simp [x, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpow : x ^ 2 = -(θ : ℂ)^2 := by
    rw [mul_pow, Complex.I_sq, mul_neg, mul_one]
  have h := Complex.exp_bound (x := x) (hx ▸ hθ) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, hpow] at h
  rw [preparedParentCarryTransport]
  change ‖w / 2 * (Complex.exp x - 1) - _‖ ≤ _
  rw [← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← hx]
  calc
    _ = ‖Complex.exp x - (1 + x + -(θ : ℂ)^2 / 2)‖ := by congr 1; ring
    _ ≤ ‖x‖ ^ 3 * (2 / 9) := h
    _ ≤ ‖x‖ ^ 3 := by nlinarith [show 0 ≤ ‖x‖ ^ 3 by positivity]

/-- The alternative convention assigns opposite half-phases to the two
starts. A common translation of the existing whole words keeps the phase
of each start, as `preparedParentPrintedCarryStart_eq` shows. -/
noncomputable def preparedParentSymmetricCarryTransport (w : ℂ) (θ : ℝ) : ℂ :=
  (w / 4) * (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) +
    Complex.exp (((-θ / 2 : ℝ) : ℂ) * Complex.I) - 2)

theorem preparedParentSymmetricCarryTransport_hasDerivAt (w : ℂ) :
    HasDerivAt (preparedParentSymmetricCarryTransport w) 0 0 := by
  let c : ℂ := Complex.I / 2
  have hd := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const c).cexp
  have hn := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (-c)).cexp
  convert ((hd.add hn).sub_const 2).const_mul (w / 4) using 1
  · funext t
    simp only [preparedParentSymmetricCarryTransport, c, id_eq, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_ofNat, Pi.add_apply]
    congr 2 <;> ring
  · simp

/-- Opposite half-phases cancel the linear terms. -/
theorem preparedParentSymmetricCarryTransport_norm_le (w : ℂ) (θ : ℝ) (hθ : |θ| ≤ 2) :
    ‖preparedParentSymmetricCarryTransport w θ‖ ≤ 2 * ‖w / 4‖ * (|θ| / 2) ^ 2 := by
  let x : ℂ := ((θ / 2 : ℝ) : ℂ) * Complex.I
  have hx : ‖x‖ = |θ| / 2 := by
    simp [x, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
  have hxn : ‖x‖ ≤ 1 := by rw [hx]; linarith
  have hneg : (((-θ / 2 : ℝ) : ℂ) * Complex.I) = -x := by
    dsimp only [x]
    push_cast
    ring
  rw [preparedParentSymmetricCarryTransport, hneg, norm_mul]
  change ‖w / 4‖ * ‖Complex.exp x + Complex.exp (-x) - 2‖ ≤ _
  rw [show Complex.exp x + Complex.exp (-x) - 2 =
    (Complex.exp x - 1 - x) + (Complex.exp (-x) - 1 - (-x)) by ring]
  have h₁ := Complex.norm_exp_sub_one_sub_id_le hxn
  have h₂ := Complex.norm_exp_sub_one_sub_id_le (x := -x) (by simpa only [norm_neg] using hxn)
  rw [norm_neg] at h₂
  calc
    _ ≤ ‖w / 4‖ * (‖x‖ ^ 2 + ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (norm_nonneg _)
    _ = _ := by rw [hx]; ring

/-- The relative first-order momentum gain holds for all real phases. -/
theorem preparedParentCarryTransport_norm_le (w : ℂ) (θ : ℝ) :
    ‖preparedParentCarryTransport w θ‖ ≤ ‖w / 2‖ * |θ| := by
  rw [preparedParentCarryTransport, norm_mul, mul_comm _ Complex.I]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ))
    (norm_nonneg _)

end TiltedIsing.Impl.Reference.GMT17Printed
