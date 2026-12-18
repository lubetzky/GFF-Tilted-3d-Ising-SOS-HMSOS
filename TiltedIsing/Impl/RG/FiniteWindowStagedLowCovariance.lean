-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedCovariance
import TiltedIsing.Impl.RG.FiniteWindowJointCovarianceMass
import Mathlib.Tactic

/-! # The covariance mass at the terminal root -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The spectral mass at the joint stop in the staged jet units, with the
same dyadic scale as the terminal seminorm. -/
theorem stagedLowCov_weight_le (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0) :
    (∑ i, ‖low w (jointStop w) i‖) * stagedJetUnit w ^ 2 ≤
      (169 / (4 * Real.pi)) * stagedScale (jointStop w) := by
  classical
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  let N := jointStop w
  have hc : 0 < c := packet7InitialRadius_pos w.D
  have hL := w.pos
  have hDisc := P.sqrtDisc_pos
  let x := packet9TorusSize w.D w.L 0 / 8
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hN : 2 ^ N ≤ ⌊x⌋₊ := (Nat.le_log2 (by omega)).mp le_rfl
  have hNX : (2 : ℝ) ^ N ≤ x :=
    (by exact_mod_cast hN : (2 : ℝ) ^ N ≤ (⌊x⌋₊ : ℝ)).trans
      (Nat.floor_le (zero_le_one.trans hx))
  have hLength : 16 * (2 : ℝ) ^ N ≤ c * w.L := by
    have hSizeEq : packet9TorusSize w.D w.L 0 = c / 2 * w.L := by
      rw [packet9TorusSize_zero_eq_uvTorusSize]
      unfold packet8UVTorusSize packet8UVLengthUnit c packet7InitialRadius
      ring
    dsimp [x] at hNX
    rw [hSizeEq] at hNX
    linarith
  have hChirality (ω : ℤˣ) :
      (∑ a ∈ irModes c w.L, ‖(w.L : ℂ)^2 * (P.irCutoff c N (adaptedMode w.L a) : ℂ) /
        P.dispersion ω (P.modeMomentum w.L a)‖) ≤
        w.L ^ 4 * (169 / (P.sqrtDisc * Real.pi * w.L)) := by
    simp_rw [mul_div_assoc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    rw [← Finset.mul_sum]
    have h := packet9_jointLastCovariance_spectralMass_le w ω
    dsimp only at h
    rw [inv_mul_le_iff₀ (by positivity)] at h
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg w.L)).trans_eq ?_
    ring
  have hCov : (∑ i, ‖low w N i‖) ≤ 2 * w.L ^ 4 * (169 / (P.sqrtDisc * Real.pi * w.L)) := by
    rw [← (irEquiv c w.L).sum_comp]
    simp only [low, c, P, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type_right]
    calc
      _ ≤ ∑ _ω : ℤˣ, w.L ^ 4 * (169 / (P.sqrtDisc * Real.pi * w.L)) :=
        Finset.sum_le_sum fun ω _ => by
          let f (a : ℤ × ℤ) :=
            ‖(w.L : ℂ)^2 * (P.irCutoff c N (adaptedMode w.L a) : ℂ) /
              P.dispersion ω (P.modeMomentum w.L a)‖
          change (∑ a : {a // a ∈ irModes c w.L}, f a.1) ≤ _
          rw [Finset.sum_coe_sort (irModes c w.L) f]
          exact hChirality ω
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_units_int, nsmul_eq_mul]
        push_cast
        ring
  rw [stagedJetUnit_sq]
  calc
    _ ≤ (2 * w.L ^ 4 * (169 / (P.sqrtDisc * Real.pi * w.L))) *
        (2 * P.sqrtDisc / (c * w.L ^ 4)) :=
      mul_le_mul_of_nonneg_right hCov (by positivity)
    _ = 676 / (Real.pi * (c * w.L)) := by field_simp <;> norm_num
    _ ≤ _ := by
      change 676 / (Real.pi * (c * w.L)) ≤ (169 / (4 * Real.pi)) * ((2 : ℝ)^N)⁻¹
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have hCancel : 169 / (4 * Real.pi) * (Real.pi * (c * w.L)) =
          (169 / 4 : ℝ) * (c * w.L) := by field_simp
      rw [hCancel]
      linarith only [hLength]

/-- The terminal covariance Gram factors have the differentiated jet
weights at the scale of the joint stop. -/
theorem stagedLowCov_jet_normSq_le (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0)
    (β : Bool × Bool) (dirs : List (ℝ × ℝ))
    (hd : ∀ v ∈ dirs, v = (1, 0) ∨ v = (0, 1)) (x : ℝ × ℝ) (p : Bool) :
    let j := jointStop w
    ∑ i, ‖low w j i‖ * ‖stagedJet w β dirs x (phiIdx i p)‖ ^ 2 ≤
      (169 / (4 * Real.pi)) * stagedScale j * (2 * stagedScale j) ^ (2 * dirs.length) := by
  intro j
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  have hc : 0 < c := packet7InitialRadius_pos w.D
  have hTerm (i : Fin (irDim c w.L)) :
      ‖low w j i‖ * ‖stagedJet w β dirs x (phiIdx i p)‖ ^ 2 ≤
        ‖low w j i‖ * (stagedJetUnit w * (2 * stagedScale j) ^ dirs.length) ^ 2 := by
    by_cases hi : low w j i = 0
    · simp [hi]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    let k := ((irEquiv c w.L).symm i).1.val
    have hcut : P.irCutoff c j (adaptedMode w.L k) ≠ 0 := by
      intro hz
      apply hi
      unfold low
      change (w.L : ℂ)^2 * (P.irCutoff c j (adaptedMode w.L k) : ℂ) / _ = 0
      rw [hz, Complex.ofReal_zero, mul_zero, zero_div]
    have hSupp := P.chi.lt_two_of_ne_zero hcut
    change 2 * ((2 : ℝ)^j * planeNorm (adaptedMode w.L k)) / c < 2 at hSupp
    rw [div_lt_iff₀ hc] at hSupp
    have hMode : planeNorm (adaptedMode w.L k) ≤ c / (2 : ℝ)^j := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hPhase : ∀ v ∈ dirs,
        ‖referenceDensityTorusRawFourierPhase (stagedTorus w) k (if β.2 then v else -v)‖ ≤
          2 * stagedScale j := by
      intro v hv
      refine (norm_rawPhase_unit_le hc w.pos k v (hd v hv) β.2).trans ?_
      calc
        _ ≤ (2 / c) * (c / (2 : ℝ)^j) := mul_le_mul_of_nonneg_left hMode (by positivity)
        _ = _ := by unfold stagedScale; field_simp
    have hJet := norm_jet_phiIdx_le c w.L (stagedTorus w) (stagedFieldUnit w) β dirs x i p _ hPhase
    rw [norm_stagedJetUnit] at hJet
    exact pow_le_pow_left₀ (norm_nonneg _) hJet 2
  calc
    _ ≤ ∑ i, ‖low w j i‖ * (stagedJetUnit w * (2 * stagedScale j) ^ dirs.length) ^ 2 :=
      Finset.sum_le_sum fun i _ => hTerm i
    _ = ((∑ i, ‖low w j i‖) * stagedJetUnit w ^ 2) * (2 * stagedScale j) ^ (2 * dirs.length) := by
      rw [← Finset.sum_mul, mul_pow, ← pow_mul, Nat.mul_comm dirs.length, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (stagedLowCov_weight_le w hSize)
      (pow_nonneg (mul_nonneg (by norm_num) (stagedScale_pos j).le) _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
