-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartQuarticReinsertion
import all TiltedIsing.Impl.Reference.GMT17NativeChartFourier
import Mathlib.Tactic

/-! # Folded evaluation of all fields in the native signed packets

Before localization, bare site vectors only require the charge of their
physical site. After the remainder and the onsite reinsertion of
(6.55) and (6.58), a Majorana may be evaluated at a physical site of
either parity. Its two charges can be evaluated at the corresponding
possibly half-integer cell coordinates using the same Fourier integral.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG MeasureTheory
open scoped BigOperators

/-- The real cell coordinate of a physical site for the given charge. -/
noncomputable def chartChargeCoordinate (α : Fin 4) (x : Position) : ℝ × ℝ :=
  chartCellMomentum ((x.1 : ℝ) - (α.val % 2 : ℕ), (x.2 : ℝ))

/-- The oriented folded line evaluated at real cell coordinates. -/
noncomputable def chartOrientedFourierLine (j : ℕ) (z : ℂ) (ω : Fin 2)
    (r : ℝ × ℝ) : ℂ :=
  ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
    ∫ q : ℝ × ℝ, Complex.exp (((q.1 * r.1 + q.2 * r.2 : ℝ) : ℂ) * Complex.I) *
      chartCellMultiplier j z ω q

private theorem chartOrientedFourierLine_eq_plane (j : ℕ) (z : ℂ)
    (ω : Fin 2) (x y : Position) :
    chartOrientedFourierLine j z ω
      (chartChargeCoordinate (jetBlackLabel ω) x - chartChargeCoordinate (jetWhiteLabel ω) y) =
      2 * planeCovariance j z (x, chartFirstMajorana ω) (y, chartFirstMajorana ω) := by
  let r := chartChargeCoordinate (jetBlackLabel ω) x - chartChargeCoordinate (jetWhiteLabel ω) y
  let f (q : ℝ × ℝ) :=
    Complex.exp (((q.1 * r.1 + q.2 * r.2 : ℝ) : ℂ) * Complex.I) * chartCellMultiplier j z ω q
  have hf := chartCellFourier_integral f
  change (∫ p : ℝ × ℝ, f (-(p.1 + p.2, p.1 - p.2))) =
    (1 / 2 : ℂ) * ∫ q, f q at hf
  have hi (p : ℝ × ℝ) :
      f (-(p.1 + p.2, p.1 - p.2)) =
        positionCharacter (-p) (x - y) * covarianceLift j z (chartFirstMajorana ω) p := by
    have hp : -chartCellMomentum (-(p.1 + p.2, p.1 - p.2)) = p := by
      apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
    simp only [f, chartCellMultiplier, hp]
    change Complex.exp _ * (Complex.exp _ * covarianceLift j z (chartFirstMajorana ω) p) =
      positionCharacter (-p) (x - y) * covarianceLift j z (chartFirstMajorana ω) p
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    fin_cases ω <;> simp [r, chartChargeCoordinate, chartCellMomentum, jetBlackLabel,
      jetWhiteLabel] <;> ring
  simp_rw [hi] at hf
  unfold chartOrientedFourierLine planeCovariance
  simp only [ite_true]
  change _ * (∫ q, f q) = _
  rw [hf]
  ring

/-- Both orientations of the folded real-coordinate line, with the
full alternating convention and the chirality and charge mask. -/
noncomputable def chartChargeFourierLine (j : ℕ) (z : ℂ)
    (α β : Fin 4) (x y : Position) : ℂ :=
  if infraredLabelFlavor α = infraredLabelFlavor β then
    if α.val % 2 = 0 ∧ β.val % 2 = 1 then
      chartOrientedFourierLine j z (infraredLabelFlavor α)
        (chartChargeCoordinate α x - chartChargeCoordinate β y)
    else if β.val % 2 = 0 ∧ α.val % 2 = 1 then
      -chartOrientedFourierLine j z (infraredLabelFlavor β)
        (chartChargeCoordinate β y - chartChargeCoordinate α x)
    else 0
  else 0

/-- The real-coordinate evaluation gives the native charge pairing at
every physical site, including the coincident sites in local packets. -/
theorem chartChargeFourierLine_eq_plane_of_norm_lt_one (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1)
    (α β : Fin 4) (x y : Position) :
    chartChargeFourierLine j z α β x y = chartChargeCovariance j z α β x y := by
  have hBW (ω : Fin 2) :
      chartChargeFourierLine j z (jetBlackLabel ω) (jetWhiteLabel ω) x y =
        chartChargeCovariance j z (jetBlackLabel ω) (jetWhiteLabel ω) x y := by
    fin_cases ω <;>
      simpa [chartChargeFourierLine, chartChargeCovariance_eq, jetBlackLabel, jetWhiteLabel,
        infraredLabelFlavor, chartChargeCoordinate] using chartOrientedFourierLine_eq_plane j z _ x y
  have hWB (ω : Fin 2) :
      chartChargeFourierLine j z (jetWhiteLabel ω) (jetBlackLabel ω) x y =
        chartChargeCovariance j z (jetWhiteLabel ω) (jetBlackLabel ω) x y := by
    have h := congrArg Neg.neg (chartOrientedFourierLine_eq_plane j z ω y x)
    rw [planeCovariance_skew_of_norm_lt_one j hz (y, chartFirstMajorana ω)
      (x, chartFirstMajorana ω)] at h
    fin_cases ω <;>
      simpa [chartChargeFourierLine, chartChargeCovariance_eq, jetBlackLabel, jetWhiteLabel,
        infraredLabelFlavor, chartChargeCoordinate] using h
  fin_cases α <;> fin_cases β <;>
    first | exact hBW 0 | exact hBW 1 | exact hWB 0 | exact hWB 1 |
      norm_num [chartChargeFourierLine, chartChargeCovariance_eq, infraredLabelFlavor]

/-- Evaluate a native Majorana line in the folded Fourier coordinates
by expressing each Majorana in the two charge fields of its chirality. -/
noncomputable def chartNativeFourierLine (j : ℕ) (z : ℂ) (v w : Leg) : ℂ :=
  ∑ α : Fin 4, ∑ β : Fin 4, chartMajoranaInverseEntry v.2 α *
    chartMajoranaInverseEntry w.2 β * chartChargeFourierLine j z α β v.1 w.1

/-- Exact inverse transport of the full native line. The half in the
native covariance is included in the folded Fourier multiplier. -/
theorem chartNativeFourierLine_eq_of_norm_lt_one (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    chartNativeFourierLine j z = planeCovariance j z := by
  funext v w
  let A := Matrix.of fun α γ : Fin 4 => chartMajoranaEntry α γ
  let B := Matrix.of fun γ α : Fin 4 => chartMajoranaInverseEntry γ α
  let C := Matrix.of fun γ δ : Fin 4 => planeCovariance j z (v.1, γ) (w.1, δ)
  have hBA : B * A = 1 := chartMajoranaInverseEntry_mul.2
  have hAC : (Matrix.of fun α β => chartChargeCovariance j z α β v.1 w.1) =
      A * C * A.transpose := by
    ext α β
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, chartChargeCovariance,
      A, C, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    ring
  have hBCD : B * (A * C * A.transpose) * B.transpose = C := by
    rw [← Matrix.mul_assoc B (A * C) A.transpose, ← Matrix.mul_assoc B A C, hBA,
      Matrix.one_mul, Matrix.mul_assoc C A.transpose B.transpose, ← Matrix.transpose_mul, hBA,
      Matrix.transpose_one, Matrix.mul_one]
  unfold chartNativeFourierLine
  simp_rw [chartChargeFourierLine_eq_plane_of_norm_lt_one j hz]
  calc
    _ = (B * (Matrix.of fun α β => chartChargeCovariance j z α β v.1 w.1) * B.transpose) v.2 w.2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, B,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro β _
      apply Finset.sum_congr rfl
      intro α _
      ring
    _ = C v.2 w.2 := by rw [hAC, hBCD]
    _ = _ := by cases v; cases w; rfl

/-- Fold the first two signed contractions at fixed packet data. The
local child of the second shell is the actual native onsite endpoint,
and its carry and contracted children retain the signed remainder
operations and their normalization. -/
theorem chartNativeSecondRootTerm_eq_of_norm_lt_one (K : ℕ → PlaneKernel)
    {s m : ℕ} (w : Fin (2 * (m + 1)) → Leg)
    (D : PlaneGroupedBranchDatum (PlaneGroupedInputDatum 1) (s + 1) m)
    (h₀ : ‖planeRatio (K 0)‖ < 1) (h₁ : ‖planeRatio (K 1)‖ < 1) :
    planeGroupedRootTerm K 1 w D =
      (D.contract (chartNativeFourierLine 1 (planeRatio (K 1))) fun i =>
        match D.child i with
        | .inl endpoint => planeGroupedLocalEndpoint (K 1) endpoint.1 endpoint.2.down
        | .inr (.inl carry) =>
          ((planeGroupedInputPacket K 0 (D.degree i) carry).remainder).rescale (planeRatio (K 1))
        | .inr (.inr ⟨_, child⟩) =>
          ((child.contract (chartNativeFourierLine 0 (planeRatio (K 0))) fun k =>
            planeGroupedInputPacket K 0 (child.degree k) (child.child k)).remainder).rescale
              (planeRatio (K 1))).coefficient w := by
  rw [planeGroupedRootTerm, chartNativeFourierLine_eq_of_norm_lt_one 1 h₁]
  congr 2
  funext i
  generalize D.child i = a
  rcases a with e | a
  · rfl
  · rcases a with c | ⟨r, c⟩
    · rfl
    · rw [chartNativeFourierLine_eq_of_norm_lt_one 0 h₀]
      rfl

/-- The folded positive-degree top series, with the root factorial
retained, sums to the actual native top successor minus its bare carry. -/
theorem chartNativeTop_hasSum_fourier_of_steps {K : ℕ → PlaneKernel} {a : ℝ} {w : ℕ → ℝ}
    (hK : K 0 = planeBare a) (hstep : ∀ j, PlaneTrajectoryStep j K (K (j + 1)) (w j))
    (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) :
    (∀ s : ℕ, Summable (fun D : PlaneWickDatum (s + 1) m =>
      planeWickTerm (chartNativeFourierLine 0 0) (planeBare a) v D)) ∧
      HasSum (fun s : ℕ => ((s + 1).factorial : ℂ)⁻¹ *
        ∑' D : PlaneWickDatum (s + 1) m,
          planeWickTerm (chartNativeFourierLine 0 0) (planeBare a) v D)
        (K 1 m v - planeBare a m v) := by
  have h := (planeGroupedConnectedUpdate_top.mp (hstep 0).connected) m v
  rw [hK, planeRatio_bare, planePrepared_bare] at h
  rw [chartNativeFourierLine_eq_of_norm_lt_one 0 (show ‖(0 : ℂ)‖ < 1 by simp)]
  exact ⟨h.1, by simpa only [planeRawConnectedOrder, planeRatio_bare, planePrepared_bare] using h.2⟩

/-- Native shell two's actual fast coefficient has its exact folded
order sum with the same inner convergence and signed output.
The packet at each root still uses the finite physical remainder probes. -/
theorem chartNativeSecond_hasSum_fourier_of_steps {K : ℕ → PlaneKernel} {w : ℕ → ℝ}
    (hstep : ∀ j, PlaneTrajectoryStep j K (K (j + 1)) (w j))
    (h₁ : ‖planeRatio (K 1)‖ < 1) (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) :
    (∀ s : ℕ, Summable
      (fun D : PlaneGroupedBranchDatum (PlaneGroupedInputDatum 1) (s + 1) m =>
        (D.contract (chartNativeFourierLine 1 (planeRatio (K 1))) fun i =>
          planeGroupedInputPacket K 1 (D.degree i) (D.child i)).coefficient v)) ∧
      HasSum (fun s : ℕ =>
        ∑' D : PlaneGroupedBranchDatum (PlaneGroupedInputDatum 1) (s + 1) m,
          (D.contract (chartNativeFourierLine 1 (planeRatio (K 1))) fun i =>
            planeGroupedInputPacket K 1 (D.degree i) (D.child i)).coefficient v)
        (K 2 m v - planePrepared (K 1) m v) := by
  rw [chartNativeFourierLine_eq_of_norm_lt_one 1 h₁]
  exact (hstep 1).connected m v

end TiltedIsing.Impl.Reference.GMT17Native
