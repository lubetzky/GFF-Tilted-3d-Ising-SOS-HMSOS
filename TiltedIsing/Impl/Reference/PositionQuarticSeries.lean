-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticMeshFamily
public import TiltedIsing.Impl.Reference.PositionUndividedQuartic
public import TiltedIsing.Impl.Reference.PositionUndividedRowBudget
import TiltedIsing.Impl.Reference.PositionKineticBranchSum
import Mathlib.Tactic

/-! # Summing the quartic mesh error on ordinary Wick rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

private theorem tsum_weighted_rows_eq_of_hasSum
    {I : ℕ → Type*} {J : ∀ r, I r → Type*} [∀ r i, Fintype (J r i)]
    (w : ℕ → ℂ) (read : (Σ r, Σ i, J r i) → ℂ) (q : ℂ)
    (hs : Summable (fun x => w x.1 * read x))
    (hq : HasSum (fun r => ∑' i : I r, w r * ∑ k, read ⟨r, i, k⟩) q) :
    (∑' x, w x.1 * read x) = q := by
  apply HasSum.unique _ hq
  refine (hs.hasSum.sigma fun r => (hs.sigma_factor r).hasSum).congr_fun fun r => ?_
  rw [(hs.sigma_factor r).tsum_sigma' (fun i => (hs.sigma_factor r).sigma_factor i)]
  apply tsum_congr
  intro i
  rw [tsum_fintype, Finset.mul_sum]

/-- The signed quartic series differs from the sum of the raw Taylor
contacts by a mesh error controlled by the undivided engineering sum.
The order factors are kept on the signed series through the comparison. -/
theorem nativePositionUndividedQuartic_meshError_of_engineeringMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L) (κ ρ : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * (packet7InitialRadius D / 2 * L))]
    (hFine : Real.pi / (packet7InitialRadius D / 2 * L) ≤ ((2 : ℝ)^j)⁻¹/2)
    (hMode : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius D) L)
    (hLow : ∀ w : ℤˣ, irEquiv _ L (⟨(0,0),hMode⟩,w) ∈
      lowShellModes (packet7InitialRadius D) L j)
    (U : NativePositionWords labels) :
    let c := packet7InitialRadius D
    let T := c / 2 * L
    let R := ((2 : ℝ)^j)⁻¹
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
    let X := Σ r, Σ p : NativePositionShellTuple I 0 r,
      {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
        0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}
    let K (x : X) := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (x.2.1 l))
      (fun l => labels.colors _ (x.2.1 l)) x.2.2
    let dirs (x : X) := fun l => labels.directions _ (x.2.1 l)
    let row (x : X) := nativePositionUndividedTupleRow labels D g j L U x.2.1 x.2.2
    let read (x : X) := packet7C3QuarticLogReadout c L
      (nativeSuccessorPairedJetWord c L T a (K x).colors ((K x).directions (dirs x)) (row x))
    let contact (x : X) := nativePositionContactAmplitude (m := 0) ((K x).trim (dirs x) (by decide))
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (K x).colors 1 (row x) (.inr nativePositionLocalQuarticColors)
    let fac (x : X) : ℂ := ((x.1+1 : ℕ) : ℂ)⁻¹
    let B := ∑' r, ∑' p : NativePositionShellTuple I 0 r,
      nativePositionUndividedTupleEngineeringMass labels D g j L κ (ρ * Real.sqrt (1/2)) U p
    (∀ x, IsFiniteMeasure (row x).variation) → B < ⊤ →
    ∀ q : ℂ,
    HasSum (fun r => ∑' p : NativePositionShellTuple I 0 r, ((r+1 : ℕ) : ℂ)⁻¹ *
      ∑ k, read ⟨r, p, k⟩) q →
    Summable (fun x => ‖fac x * contact x‖) ∧
      ‖q - (Q.sqrtDisc : ℂ)^2 * (∑' x, fac x * contact x)‖ₑ ≤
        ENNReal.ofReal (Q.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) +
          2 * Real.pi) / (T*R*ρ^4))) * ENNReal.ofReal (4/R^2) * B := by
  classical
  intro c T R Q a X K dirs row read contact fac B hFin hB q hq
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
  let C := Q.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) +
    2 * Real.pi) / (T*R*ρ^4))
  let err (x : X) := read x - (Q.sqrtDisc : ℂ)^2 * contact x
  have hMask (x : X) : packet7C3QuarticLogReadout c L
      (nativeReceivingLowModeProjection c L j
        (nativeSuccessorPairedJetWord c L T a (K x).colors ((K x).directions (dirs x)) (row x))) =
      read x :=
    selectedOrdinaryQuarticLogReadout_lowModeProjection c L j hMode hLow _
  have hfac (x : X) : ‖fac x‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    simp only [fac, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos x.1)
  have hErr (x : X) : ‖err x‖ₑ ≤ ENNReal.ofReal C * pre x := by
    have := hFin x
    have h := nativePositionQuarticContact_meshError_le D hL j κ ρ R hR hκ hρ
      hFine hMode hLow (K x).colors ((K x).directions (dirs x))
      ((K x).trim (dirs x) (by decide)) (row x) ((ENNReal.le_tsum x).trans_lt hpreFin)
    change ‖packet7C3QuarticLogReadout c L
      (nativeReceivingLowModeProjection c L j
        (nativeSuccessorPairedJetWord c L T a (K x).colors ((K x).directions (dirs x)) (row x))) -
      (Q.sqrtDisc : ℂ)^2 * contact x‖ₑ ≤ ENNReal.ofReal C * pre x at h
    rw [hMask x] at h
    exact h
  have hErrSum : (∑' x, ‖fac x * err x‖ₑ) ≤ ENNReal.ofReal C * ENNReal.ofReal (4/R^2) * B := by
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
      (.inr nativePositionLocalQuarticColors)
    simp only [inv_one, one_pow, enorm_one, max_self, one_mul] at h
    exact h
  have hContact : Summable (fun x => ‖fac x * contact x‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp (hContactSum.trans_lt
      (ENNReal.mul_lt_top (by dsimp [C₀]; finiteness) hB)).ne
  have hErrNorm : Summable (fun x => ‖fac x * err x‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp (hErrSum.trans_lt
      (ENNReal.mul_lt_top (by finiteness) hB)).ne
  have hRead : Summable (fun x => fac x * read x) := by
    refine (hErrNorm.of_norm.add (hContact.of_norm.mul_left ((Q.sqrtDisc : ℂ)^2))).congr fun x => ?_
    dsimp only [err]
    ring
  have hSumRead : (∑' x, fac x * read x) = q :=
    tsum_weighted_rows_eq_of_hasSum (fun r => ((r+1 : ℕ) : ℂ)⁻¹) read q hRead hq
  refine ⟨hContact, ?_⟩
  have heq : (∑' x, fac x * err x) = q - (Q.sqrtDisc : ℂ)^2 * ∑' x, fac x * contact x := by
    simp_rw [show ∀ x, fac x * err x =
      fac x * read x - (Q.sqrtDisc : ℂ)^2 * (fac x * contact x) by intro x; dsimp [err]; ring]
    rw [hRead.tsum_sub (hContact.of_norm.mul_left _), hSumRead, tsum_mul_left]
  rw [← heq]
  exact enorm_tsum_le_tsum_enorm.trans hErrSum

end TiltedIsing.Impl.Reference.Packet7R1
