-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshError
public import TiltedIsing.Impl.Reference.PositionUndividedQuartic
public import TiltedIsing.Impl.Reference.PositionUndividedRowBudget
import TiltedIsing.Impl.Reference.PositionKineticContactSharp
import all TiltedIsing.Impl.Reference.PositionQuarticSeries
import Mathlib.Tactic

/-! # Summing the diagonal quadratic mesh errors on ordinary Wick rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- Each diagonal quadratic mesh series differs from the sum of the raw Taylor
contacts by a mesh error controlled by the undivided engineering sum.
The order factors are kept on the signed series through the comparison. -/
theorem nativePositionUndividedQuadratic_meshError_of_engineeringMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L) (κ ρ : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * (packet7InitialRadius D / 2 * L))]
    (hFine : Real.pi / (packet7InitialRadius D / 2 * L) ≤ ((2 : ℝ)^j)⁻¹/2/2)
    (hPeriod : Real.pi ≤ L) (w : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n, hn⟩, w) ∈ lowShellModes (packet7InitialRadius D) L j)
    (U : NativePositionWords labels) :
    let c := packet7InitialRadius D
    let T := c / 2 * L
    let R := ((2 : ℝ)^j)⁻¹
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
    let lab : NativePositionLocalLabel 0 :=
      .inl (nativePositionLocalPairColors (decide (w = 1)), axis.map fun i => (1, i))
    let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
      else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
    let X := Σ r, Σ p : NativePositionShellTuple I 0 r,
      {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
        0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}
    let K (x : X) := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (x.2.1 l))
      (fun l => labels.colors _ (x.2.1 l)) x.2.2
    let dirs (x : X) := fun l => labels.directions _ (x.2.1 l)
    let row (x : X) := nativePositionUndividedTupleRow labels D g j L U x.2.1 x.2.2
    let read (x : X) := nativePositionQuadraticMeshRead c L w axis
      (nativeSuccessorPairedJetWord c L T a (K x).colors ((K x).directions (dirs x)) (row x))
    let contact (x : X) := nativePositionContactAmplitude (m := 0) ((K x).trim (dirs x) (by decide))
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (K x).colors 1 (row x) lab
    let fac (x : X) : ℂ := ((x.1+1 : ℕ) : ℂ)⁻¹
    let B := ∑' r, ∑' p : NativePositionShellTuple I 0 r,
      nativePositionUndividedTupleEngineeringMass labels D g j L κ (ρ * Real.sqrt (1/2)) U p
    (∀ x, IsFiniteMeasure (row x).variation) → B < ⊤ →
    ∀ q : ℂ,
    HasSum (fun r => ∑' p : NativePositionShellTuple I 0 r, ((r+1 : ℕ) : ℂ)⁻¹ *
      ∑ k, read ⟨r, p, k⟩) q →
    Summable (fun x => ‖fac x * contact x‖) ∧
      ‖q - J * (∑' x, fac x * contact x)‖ₑ ≤
        ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T*(R/2)*ρ^2))) *
          (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * ENNReal.ofReal (4/R^2) * B := by
  classical
  intro c T R Q a lab J X K dirs row read contact fac B hFin hB q hq
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let ρ' := ρ * Real.sqrt (1/2)
  have hρ' : 0 < ρ' := mul_pos hρ (Real.sqrt_pos.mpr (by norm_num))
  let M (x : X) :=
    ENNReal.ofReal ((ρ' * Real.sqrt R)^(K x).degree *
      R^(ordinaryJetOrder ((K x).directions (dirs x)))) *
    ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(row x).variation
  have hM : (∑' x, M x) = B := by
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro r
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro p
    rw [tsum_fintype]
    rfl
  let pre (x : X) := ordinaryJetMass T κ ρ (R/2) R ((K x).directions (dirs x)) (row x)
  have hpre : (∑' x, pre x) ≤ ENNReal.ofReal (4/R^2) * B := by
    rw [← hM, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    rw [show pre x = nativeJetMass T κ ρ (R/2) R ((K x).directions (dirs x)) (row x)
      from (nativeJetMass_zeroSources _ _ _ _ _ _ _).symm]
    exact nativeJetMass_pretrim_le_engineering (K x).degree_even _ T κ ρ R hρ.le hR (row x)
  have hpreFin := hpre.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)
  let C := ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T*(R/2)*ρ^2))) *
    (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ))
  let err (x : X) := read x - J * contact x
  have hfac (x : X) : ‖fac x‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    simp only [fac, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos x.1)
  have hErr (x : X) : ‖err x‖ₑ ≤ C * pre x := by
    have := hFin x
    exact nativePositionQuadraticContact_meshError_le D hL j κ ρ R hR hκ hρ
      hFine hPeriod w axis hMode (K x).colors ((K x).directions (dirs x))
      ((K x).trim (dirs x) (by decide)) (row x) ((ENNReal.le_tsum x).trans_lt hpreFin)
  have hErrSum : (∑' x, ‖fac x * err x‖ₑ) ≤ C * ENNReal.ofReal (4/R^2) * B := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul' le_rfl hpre)
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun x => by
      rw [enorm_mul]
      exact (mul_le_of_le_one_left' (hfac x)).trans (hErr x)
  let C₀ : ℝ≥0∞ := 24 * (1 + 2 * ENNReal.ofReal (1/R)) *
    ENNReal.ofReal (min ((ρ' * Real.sqrt R)^2) ((ρ' * Real.sqrt R)^4) * min 1 R)⁻¹
  have hContactSum : (∑' x, ‖fac x * contact x‖ₑ) ≤ C₀ * B := by
    rw [← hM, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    rw [enorm_mul]
    refine (mul_le_of_le_one_left' (hfac x)).trans ?_
    have h := nativePositionContactAmplitudeT_enorm_le_engineeringMass (m := 0)
      ((K x).trim (dirs x) (by decide)) T κ R ρ' hR hκ hρ' (K x).colors 1 (row x)
      lab
    simp only [inv_one, one_pow, enorm_one, max_self, one_mul] at h
    exact h
  have hContact : Summable (fun x => ‖fac x * contact x‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp (hContactSum.trans_lt
      (ENNReal.mul_lt_top (by dsimp [C₀]; finiteness) hB)).ne
  have hErrNorm : Summable (fun x => ‖fac x * err x‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp (hErrSum.trans_lt
      (ENNReal.mul_lt_top (by dsimp [C]; finiteness) hB)).ne
  have hRead : Summable (fun x => fac x * read x) := by
    refine (hErrNorm.of_norm.add (hContact.of_norm.mul_left (J))).congr fun x => ?_
    dsimp only [err]
    ring
  have hSumRead : (∑' x, fac x * read x) = q :=
    tsum_weighted_rows_eq_of_hasSum (fun r => ((r+1 : ℕ) : ℂ)⁻¹) read q hRead hq
  refine ⟨hContact, ?_⟩
  have heq : (∑' x, fac x * err x) = q - J * ∑' x, fac x * contact x := by
    simp_rw [show ∀ x, fac x * err x =
      fac x * read x - J * (fac x * contact x) by intro x; dsimp [err]; ring]
    rw [hRead.tsum_sub (hContact.of_norm.mul_left _), hSumRead, tsum_mul_left]
  rw [← heq]
  exact enorm_tsum_le_tsum_enorm.trans hErrSum

end TiltedIsing.Impl.Reference.Packet7R1
