-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBLowShell
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchFixedPins
public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import TiltedIsing.Impl.RG.SampledSourceMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimColumnSum
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimIdentityMass
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelDecoratedNormalization
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SpatialWord
import TiltedIsing.Impl.RG.CoefficientRgSourceMixedInitialChannel
import all TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneScalarHistoryMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthCarry
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceScaleGap
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Fully tested Route B restart at the observation scale

The field weights and source tests implement the restart in the proof of Proposition 5.56 [`prop:smooth-source-cumulants`].
-/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Mass of the positive even field sectors with all the ordered source
positions integrated against their respective profiles. The field degree
runs through (2,4,ldots). -/
@[expose] noncomputable def packet9TestedPositiveFieldMass {m : ℕ}
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ) (κ b s : ℝ) : ℝ≥0∞ :=
  ∑' q : ℕ, ∑' e : Fin m → CoefficientRgEdge,
    ∑' l : Fin (2 * (q + 1)) → JetLeg, ∑' x : Fin (2 * (q + 1)) → Pt,
    ENNReal.ofReal (‖U (List.ofFn e) (2 * (q + 1)) l x‖ *
      (b ^ (2 * (q + 1)) / (2 * (q + 1)).factorial) *
      s ^ (((2 * (q + 1) : ℕ) : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e))) *
      ∏ i, ‖A i (e i)‖)

private theorem packet9TestedPositiveFieldMass_carryWeight {n m : ℕ}
    (hn : 2 ≤ n) (he : Even n) (l : Fin n → JetLeg) (x : Fin (n + m) → Pt)
    {κ s ell : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hEll : 0 < ell) (hEll' : ell ≤ 1 / 192)
    {z : ℂ} (hz : ‖z‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ell))) :
    ‖(1 + z)⁻¹ ^ (n / 2)‖ * (s / 2) ^ ((n : ℝ) / 2) *
        (s / 2) ^ jetWordOrder l * Real.exp (κ * conditionalRGPositionTreeLength (s / 2) x) ≤
      (2 : ℝ) ^ (-(3 / 4 : ℝ)) * s ^ ((n : ℝ) / 2) *
        s ^ jetWordOrder l * Real.exp (κ * conditionalRGPositionTreeLength s x) := by
  obtain ⟨_, _, ξ, hξ, hEq⟩ :=
    decoratedNormalizationFactors_of_small Unit ell hEll (fun _ => z) (fun _ => hz)
  have hnz : ‖(1 + z)⁻¹ ^ (n / 2)‖ ≤ (2 : ℝ) ^ (ell * n) := by
    rw [← hEq () n he, norm_pow, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hξ ()) _
  have hpow : (2 : ℝ) ^ (ell * n) * (s / 2) ^ ((n : ℝ) / 2) ≤
      (2 : ℝ) ^ (-(3 / 4 : ℝ)) * s ^ ((n : ℝ) / 2) := by
    rw [Real.div_rpow hs.le (by norm_num), ← mul_div_assoc, mul_comm _ (s ^ _),
      mul_div_assoc, ← Real.rpow_sub (by norm_num), mul_comm (s ^ _)]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs.le _)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have helln := mul_le_mul_of_nonneg_right hEll' (by positivity : 0 ≤ (n : ℝ))
    linarith
  have hjet : (s / 2) ^ jetWordOrder l ≤ s ^ jetWordOrder l :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hspace : Real.exp (κ * conditionalRGPositionTreeLength (s / 2) x) ≤
      Real.exp (κ * conditionalRGPositionTreeLength s x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (conditionalRGPositionTreeLength_mono (by linarith : s / 2 ≤ s) x) hκ)
  have hhead := (mul_le_mul_of_nonneg_right hnz
    (Real.rpow_nonneg (by positivity : 0 ≤ s / 2) _)).trans hpow
  exact mul_le_mul (mul_le_mul hhead hjet (by positivity) (by positivity)) hspace
    (Real.exp_nonneg _) (by positivity)

/-- The normalized identity carry in the restart uses the same source
tests on both sides of a half-scale step. Its positive-field weight
contracts by at least (2^{-3/4}), including the bilinear sector.
This applies to the inherited signed difference when the two carries use
the same normalizer. -/
theorem packet9TestedPositiveFieldMass_normalizedCarry_le {m : ℕ}
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ)
    {κ b s ell : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    (hEll : 0 < ell) (hEll' : ell ≤ 1 / 192)
    {z : ℂ} (hz : ‖z‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ell))) :
    packet9TestedPositiveFieldMass (fun e => sourceRGRawNormalize (1 + z) (U e)) A κ b (s / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ))) * packet9TestedPositiveFieldMass U A κ b s := by
  unfold packet9TestedPositiveFieldMass
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity), sourceRGRawNormalize, norm_mul]
  apply ENNReal.ofReal_le_ofReal
  let n := 2 * (q + 1)
  let X := Fin.append x (anchor ∘ e)
  let p := ‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) * ∏ i, ‖A i (e i)‖
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hn : 2 ≤ n := by dsimp [n]; omega
  have he : Even n := ⟨q + 1, by dsimp [n]; omega⟩
  calc
    _ = p * (‖(1 + z)⁻¹ ^ (n / 2)‖ * (s / 2) ^ ((n : ℝ) / 2) *
        (s / 2) ^ jetWordOrder l * Real.exp (κ * conditionalRGPositionTreeLength (s / 2) X)) := by
      dsimp [p, X, n]
      ring
    _ ≤ p * ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
        Real.exp (κ * conditionalRGPositionTreeLength s X)) :=
      mul_le_mul_of_nonneg_left (packet9TestedPositiveFieldMass_carryWeight hn he l X
        hκ hs hEll hEll' hz) hp
    _ = _ := by dsimp [p, X, n]; ring

/-- At the restart the Item 5 difference estimate applies to every
nonempty ordered selection of source slots. Each selected slot keeps its
own test, even when two of the selected edges coincide. -/
theorem packet9RouteB_restartSubwordMass_le_of_jointMass
    {G : KernelChart} (Y P : Item5PrescribedExpansion G) (j : ℕ)
    {m q : ℕ} (a : Fin m → EdgeSourceProfiles) (slots : Fin (q + 1) ↪ Fin m)
    (k : ℕ+) {B κ b H : ℝ} {D : AdaptedInfraredCutoffData}
    (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hMass : ∀ i, (∑' e, ‖packet9LatticeProfiles a k i e‖) ≤ B * ((k : ℕ) : ℝ))
    (hPoint : ∀ i e, ‖packet9LatticeProfiles a k i e‖ ≤ B / ((k : ℕ) : ℝ))
    (hObs : 1 ≤ ((k : ℕ) : ℝ) * infraredScale D.shell (j + 1))
    (hObs' : ((k : ℕ) : ℝ) * infraredScale D.shell (j + 1) < 2)
    (hSector : (∑' n, jointSectorMass (item5Difference (Y.sourcedRemainder j)
      (P.sourcedRemainder j)) κ b (infraredScale D.shell (j + 1)) n q) ≤ ENNReal.ofReal H) :
    packet9TestedPositiveFieldMass (item5Difference (Y.sourcedRemainder j) (P.sourcedRemainder j))
      (packet9LatticeProfiles (a ∘ slots) k) κ b (infraredScale D.shell (j + 1)) ≤
        ENNReal.ofReal (2 * B ^ (q + 1)) * ENNReal.ofReal H := by
  refine le_trans ?_ (packet9RouteB_restartFieldMass_le_of_jointMass Y P j
    (a ∘ slots) k hB (hMass (slots 0)) (fun i => hPoint (slots i)) hb hObs hObs' hSector)
  unfold packet9TestedPositiveFieldMass
  let s := infraredScale D.shell (j + 1)
  let U := item5Difference (Y.sourcedRemainder j) (P.sourcedRemainder j)
  let A := packet9LatticeProfiles (a ∘ slots) k
  let f (n : ℕ) := ∑' e : Fin (q + 1) → CoefficientRgEdge,
      ∑' l : Fin n → JetLeg, ∑' x : Fin n → Pt,
      ENNReal.ofReal (‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) * s ^ ((n : ℝ) / 2) *
        s ^ jetWordOrder l * Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e))) *
        ∏ i, ‖A i (e i)‖)
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (show Function.Injective (fun d : ℕ => 2 * (d + 1)) by intro i j h; dsimp at h; omega) f

/-- A fresh local density leaf has two zero-jet fields at the tested
source position. Fully testing this leaf therefore costs one power of
the running scale times the ℓ¹ mass of its one profile. -/
theorem packet9TestedPositiveFieldMass_sourceLocal_le
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (A : Fin 1 → CoefficientRgEdge → ℂ) {κ b s C L : ℝ}
    (hs : 0 < s) (hC : 0 ≤ C) (hΓ : ∀ e v w, ‖Γ e v w‖ ≤ C)
    (hA : Summable (fun e => ‖A 0 e‖)) (hL : (∑' e, ‖A 0 e‖) ≤ L) :
    packet9TestedPositiveFieldMass (fun e => match e with
      | [f] => sourceLocal f (Γ f)
      | _ => fun _ _ _ => 0) A κ b s ≤
      ENNReal.ofReal ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * L) := by
  classical
  let M (q : ℕ) (e : Fin 1 → CoefficientRgEdge) :=
    if q = 0 then ENNReal.ofReal (b ^ 2 * s * C * ‖A 0 (e 0)‖) else 0
  unfold packet9TestedPositiveFieldMass
  refine le_trans (b := ∑' q : ℕ, ∑' e : Fin 1 → CoefficientRgEdge,
    ∑' _ : Fin (2 * (q + 1)) → JetLeg, M q e) ?_ ?_
  · refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun e =>
      ENNReal.tsum_le_tsum fun l => ?_
    cases q with
    | succ q =>
      simp [M, List.ofFn_succ, sourceLocal, liftBilinear, sourceRGRawSector]
    | zero =>
      let x₀ : Fin 2 → Pt := fun _ => anchor (e 0)
      refine le_trans (b := ∑' x : Fin 2 → Pt, if x = x₀ then M 0 e else 0) ?_
        (by simp)
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases h : (fun i => (l i).2) = (fun _ => JetMultiIndex.zero) ∧ x = x₀
      · obtain ⟨hl, rfl⟩ := h
        have hj : jetWordOrder l = 0 := by
          simp [jetWordOrder, congrFun hl, JetMultiIndex.order, JetMultiIndex.zero]
        let X := Fin.append x₀ (anchor ∘ e)
        have hX : X = fun _ => anchor (e 0) := by
          funext i
          cases i using Fin.addCases with
          | left i => simp [X, x₀]
          | right i =>
            have hi : i = 0 := Subsingleton.elim _ _
            rw [show X (Fin.natAdd 2 i) = anchor (e i) from Fin.append_right .., hi]
        have hsites : wickSpatialSites s X = {s • rgIntegerDisplacement (anchor (e 0))} := by
          rw [hX]
          exact Finset.image_const Finset.univ_nonempty _
        have htree : conditionalRGPositionTreeLength s X = 0 := by
          refine le_antisymm ?_ (conditionalRGPositionTreeLength_nonneg s X)
          have ht := item5_jointPositionTreeLength_le_cover (by decide) s hs X
          rw [hsites, wickSpatialLength_eq_sqrt_diam _ (by simp)] at ht
          simpa using ht
        simp only [Nat.zero_add, List.ofFn_succ, List.ofFn_zero,
          Fin.prod_univ_one, ite_true, M, hj, pow_zero, mul_one]
        change ENNReal.ofReal (‖sourceLocal (e 0) (Γ (e 0)) 2 l x₀‖ *
          (b ^ 2 / (2 : ℕ).factorial) * s ^ ((2 : ℝ) / 2) * Real.exp (κ *
            conditionalRGPositionTreeLength s X) * ‖A 0 (e 0)‖) ≤ _
        rw [htree]
        norm_num
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (2 * C) * (b ^ 2 / 2) * s * ‖A 0 (e 0)‖ := by
            have hbound := item5_sourceLocal_norm_le (e 0) (Γ (e 0)) C (hΓ _) l x₀
            gcongr
          _ = _ := by ring
      · simp only [Nat.zero_add, Nat.mul_one, List.ofFn_succ, List.ofFn_zero]
        rw [item5_sourceLocal_eq_zero_of_unsupported _ _ _ _ h, norm_zero]
        simp
  · rw [tsum_eq_single 0]
    · simp only [Nat.zero_add, Nat.mul_one, tsum_fintype, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, M, ite_true]
      rw [ENNReal.tsum_mul_left]
      rw [← (Equiv.funUnique (Fin 1) CoefficientRgEdge).symm.tsum_eq]
      change (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (∑' e : CoefficientRgEdge, ENNReal.ofReal (b ^ 2 * s * C * ‖A 0 e‖)) ≤ _
      have hp : 0 ≤ b ^ 2 * s * C := by positivity
      simp_rw [ENNReal.ofReal_mul hp, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hA]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (Fintype.card (Fin 2 → JetLeg) : ℝ) * (b ^ 2 * s * C * L) := by gcongr
        _ = _ := by ring
    · intro q hq
      simp [M, hq]

/-- A marked change of the normalization factor costs one divisor
difference in the fully tested positive-field mass. The half-scale
field weight pays for the number of possible marked divisor factors. -/
theorem packet9TestedPositiveFieldMass_ratioCarry_le {m : ℕ}
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    {ζ ζ' : ℂ} (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0)
    (hi : ‖ζ⁻¹‖ ≤ 4 / 3) (hi' : ‖ζ'⁻¹‖ ≤ 4 / 3) :
    packet9TestedPositiveFieldMass
      (item5Difference (fun e => sourceRGRawNormalize ζ' (U e))
        (fun e => sourceRGRawNormalize ζ (U e))) A κ b (s / 2) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * ‖ζ' - ζ‖) * packet9TestedPositiveFieldMass U A κ b s := by
  unfold packet9TestedPositiveFieldMass
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let d := q + 1
  let n := 2 * d
  let X := Fin.append x (anchor ∘ e)
  let p := ‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) * ∏ i, ‖A i (e i)‖
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hdegree : n / 2 = d := by dsimp [n]; omega
  have hexp : (n : ℝ) / 2 = d := by dsimp [n]; push_cast; ring
  have hratio := item5_norm_invPower_sub_le hζ' hζ (by norm_num : (0 : ℝ) ≤ 4 / 3) hi' hi d
  have hhead : ‖ζ'⁻¹ ^ d - ζ⁻¹ ^ d‖ * (s / 2) ^ d ≤
      ((4 / 3 : ℝ) * ‖ζ' - ζ‖) * s ^ d := by
    refine (mul_le_mul_of_nonneg_right hratio (by positivity)).trans ?_
    have hscale : (4 / 3 : ℝ) ^ d * (s / 2) ^ d = ((2 / 3 : ℝ) * s) ^ d := by
      rw [← mul_pow]
      congr 1
      ring
    calc
      _ = ((d : ℝ) * (2 / 3 : ℝ) ^ d) * (((4 / 3 : ℝ) * ‖ζ' - ζ‖) * s ^ d) := by
        rw [pow_succ]
        rw [mul_pow] at hscale
        linear_combination ((d : ℝ) * (4 / 3 : ℝ) * ‖ζ' - ζ‖) * hscale
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (ratioCarry_count_le d)
  have hjet : (s / 2) ^ jetWordOrder l ≤ s ^ jetWordOrder l :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hspace : Real.exp (κ * conditionalRGPositionTreeLength (s / 2) X) ≤
      Real.exp (κ * conditionalRGPositionTreeLength s X) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (conditionalRGPositionTreeLength_mono (by linarith : s / 2 ≤ s) X) hκ)
  change ‖item5Difference _ _ (List.ofFn e) n l x‖ * (b ^ n / n.factorial) *
      (s / 2) ^ ((n : ℝ) / 2) * (s / 2) ^ jetWordOrder l *
      Real.exp (κ * conditionalRGPositionTreeLength (s / 2) X) * (∏ i, ‖A i (e i)‖) ≤
    (4 / 3 : ℝ) * ‖ζ' - ζ‖ * (‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) *
      s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * conditionalRGPositionTreeLength s X) * ∏ i, ‖A i (e i)‖)
  rw [show item5Difference (fun w => sourceRGRawNormalize ζ' (U w))
      (fun w => sourceRGRawNormalize ζ (U w)) (List.ofFn e) n l x =
      (ζ'⁻¹ ^ d - ζ⁻¹ ^ d) * U (List.ofFn e) n l x by
    simp only [item5Difference, sourceRGRawNormalize, hdegree, sub_mul], norm_mul]
  simp only [hexp, Real.rpow_natCast]
  calc
    _ = p * (‖ζ'⁻¹ ^ d - ζ⁻¹ ^ d‖ * (s / 2) ^ d * (s / 2) ^ jetWordOrder l *
        Real.exp (κ * conditionalRGPositionTreeLength (s / 2) X)) := by dsimp only [p, X]; ring
    _ ≤ p * (((4 / 3 : ℝ) * ‖ζ' - ζ‖) * s ^ d * s ^ jetWordOrder l *
        Real.exp (κ * conditionalRGPositionTreeLength s X)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hhead hjet (by positivity) (by positivity)) hspace
          (Real.exp_nonneg _) (by positivity)) hp
    _ = _ := by dsimp only [p, X]; ring

private theorem testedPositiveTrim_sum_le_of_columns (D : KernelChart) (j m : ℕ)
    (F : Item5Cutoff) (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (test : SourceWord → ENNReal) {κ b s t : ℝ} (hb : 0 < b) (ht : 0 < t) (K : ENNReal)
    (active : Item5RelativeSourceSlot m → Prop) :
    (∀ r : Item5RelativeSourceSlot m, active r → (∑' c : {c : Item5PositiveTrimColumn m (F.1.sourceTrim j) //
      c.input D j = r}, c.val.weight D j κ b s t) ≤ K) →
    (∀ u r i, ¬ active r → item5RelativeOccurrenceRow A (pull m) F w κ b s t u ⟨r, i⟩ = 0) →
    (∑' u : Pt, ∑' o : Item5PositiveTrimOccurrence D j m (F.1.sourceTrim j) A,
      test (o.1.1.atAnchor u).word * item5PositiveTrimRow D j F A pull w κ b t u o) ≤
      K * ∑' u : Pt, ∑' i : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix,
        test (i.1.atAnchor u).word * item5RelativeOccurrenceRow A (pull m) F w κ b s t u i := by
  classical
  intro hcolumns hzero
  let I := Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix
  let O := Item5PositiveTrimOccurrence D j m (F.1.sourceTrim j) A
  let get (o : O) : I := ⟨o.1.input D j, o.2⟩
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  let row (i : I) := test (i.1.atAnchor u).word * item5RelativeOccurrenceRow A (pull m) F w κ b s t u i
  let col (o : O) := o.1.weight D j κ b s t
  have hrow (o : O) :
      test (o.1.1.atAnchor u).word * item5PositiveTrimRow D j F A pull w κ b t u o ≤
      col o * row (get o) := by
    have hword : (o.1.1.atAnchor u).word = ((o.1.input D j).atAnchor u).word := by
      rw [o.1.1.atAnchor_eq_translate_zero, (o.1.input D j).atAnchor_eq_translate_zero,
        Item5RelativeSourceSlot.atAnchor_zero, Item5RelativeSourceSlot.atAnchor_zero]
      rfl
    unfold row item5PositiveTrimRow item5RelativeOccurrenceRow
    dsimp only [get]
    split_ifs
    · rw [enorm_mul, hword]
      let r := o.1.input D j
      let B := A (r.atAnchor u)
      let i := pull m u r o.2
      let E := ‖B.coefficient i‖ₑ * w (B.ordinaryEndpoints i) (B.wickLinks i) (B.endpointLinks i)
      let W := ‖(o.1.1.relativeTrimProbe D j o.1.2.val).weight‖ₑ
      calc
        _ = (o.1.1.weight κ b t t u * W) * (test (r.atAnchor u).word * E) := by
          dsimp only [E, W, B, i, r]
          ac_rfl
        _ ≤ _ := by
          apply le_of_eq
          rw [← o.1.weight_mul_input D j κ b s t hb ht u]
          dsimp only [col, E, B, i, r]
          ac_rfl
    · simp
  refine (ENNReal.tsum_le_tsum hrow).trans ?_
  rw [← ENNReal.tsum_fiberwise (fun o => col o * row (get o)) get, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases ha : active i.1
  swap
  · have hz : row i = 0 := by
      unfold row
      have he : item5RelativeOccurrenceRow A (pull m) F w κ b s t u i = 0 := by
        cases i with
        | mk r v => exact hzero u r v ha
      rw [he, mul_zero]
    have hf (o : {o : O // get o = i}) : row (get o.val) = 0 :=
      (congrArg row o.property).trans hz
    change (∑' o : {o : O // get o = i}, col o.val * row (get o.val)) ≤ K * row i
    rw [hz, mul_zero]
    exact le_of_eq (by
      simp only [hf, mul_zero, tsum_zero])
  have hcol : (∑' o : {o : O // get o = i}, col o.val) ≤ K := by
    let forget (o : {o : O // get o = i}) :
        {c : Item5PositiveTrimColumn m (F.1.sourceTrim j) // c.input D j = i.1} :=
      ⟨o.val.1, congrArg Sigma.fst o.property⟩
    have hi : Function.Injective forget := by
      rintro ⟨⟨c, v⟩, hv⟩ ⟨⟨d, z⟩, hz⟩ he
      have he' : c = d := congrArg Subtype.val he
      subst d
      have hpair : (⟨c.input D j, v⟩ : I) = ⟨c.input D j, z⟩ := hv.trans hz.symm
      exact Subtype.ext (congrArg (Sigma.mk c) (Sigma.mk.inj_iff.mp hpair).2.eq)
    exact (ENNReal.tsum_comp_le_tsum_of_injective hi (fun c => c.val.weight D j κ b s t)).trans
      (hcolumns i.1 ha)
  change (∑' o : {o : O // get o = i}, col o.val * row (get o.val)) ≤ K * row i
  calc
    _ = ∑' o : {o : O // get o = i}, col o.val * row i := by
      exact tsum_congr fun o => congrArg (fun p => col o.val * row p) o.property
    _ ≤ _ := ENNReal.tsum_mul_right.trans_le (mul_le_mul_left hcol _)

/-- The source trim is bounded after testing every source position.
Each probe changes only the field data so the word test is identical on
the input and output. The column bound is uniform over the cutoff. -/
theorem packet9_testedPositiveTrim_sum_le (D : KernelChart) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ j, D.sampler.Valid D.shell (j + 1) →
      ∀ b : ℝ, 0 < b → ∀ (m : ℕ) (F : Item5Cutoff)
        (A : Item5RemainderSlot → Item5AddressFamily) (pull : Item5RelativeOccurrenceTransport A)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (test : SourceWord → ENNReal),
        let s := infraredScale D.shell j
        let t := infraredScale D.shell (j + 1)
        (∑' u : Pt, ∑' o : Item5PositiveTrimOccurrence D j m (F.1.sourceTrim j) A,
          test (o.1.1.atAnchor u).word * item5PositiveTrimRow D j F A pull w κ b t u o) ≤
        K * ∑' u : Pt, ∑' i : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix,
          test (i.1.atAnchor u).word * item5RelativeOccurrenceRow A (pull m) F w κ b s t u i := by
  obtain ⟨κ₀, hκ₀, hK⟩ := Item5PositiveTrimColumn.tsum_weight_le_of_valid D
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hKfin, hKone, hcolumns⟩ := hK κ hκ hk
  refine ⟨K, hKfin, hKone, ?_⟩
  intro j hv b hb m F A pull w test s t
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hgap : t = s / 2 := infraredScale_succ _ _
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  exact testedPositiveTrim_sum_le_of_columns D j m F A pull w test hb ht K (fun _ => True)
    (fun r _ => hcolumns j hv b s hb hs hgap.le m (F.1.sourceTrim j) r)
    (fun _ _ _ hn => (hn trivial).elim)

/-- At order at least two, the full tested trim has unit column
bound at every nonnegative spatial rate. The same source test and
absolute occurrence weight are used before and after the trim. -/
theorem packet9_testedPositiveTrim_sum_le_of_two_sources (D : KernelChart) (j m : ℕ)
    (hm : m ≠ 0) (F : Item5Cutoff) (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (test : SourceWord → ENNReal) {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    (∑' u : Pt, ∑' o : Item5PositiveTrimOccurrence D j m (F.1.sourceTrim j) A,
      test (o.1.1.atAnchor u).word * item5PositiveTrimRow D j F A pull w κ b t u o) ≤
      ∑' u : Pt, ∑' i : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix,
        test (i.1.atAnchor u).word * item5RelativeOccurrenceRow A (pull m) F w κ b s t u i := by
  intro s t
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hts : t ≤ s := (infraredScale_succ _ _).le.trans (by linarith)
  simpa only [one_mul] using
    testedPositiveTrim_sum_le_of_columns D j m F A pull w test hb ht 1 (fun _ => True)
      (fun r _ => Item5PositiveTrimColumn.tsum_weight_le_of_identitySector D j r
        (Or.inl hm) hκ hb ht hts)
      (fun _ _ _ hn => (hn trivial).elim)

private theorem packet9TestedPositiveFieldMass_add_le {m : ℕ}
    (U V : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ)
    {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    packet9TestedPositiveFieldMass (fun e => sourceRGRawAdd (U e) (V e)) A κ b s ≤
      packet9TestedPositiveFieldMass U A κ b s + packet9TestedPositiveFieldMass V A κ b s := by
  unfold packet9TestedPositiveFieldMass
  simp only [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun x => ?_
  let n := 2 * (q + 1)
  let W := (b ^ n / n.factorial) * s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
    Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e))) *
    ∏ i, ‖A i (e i)‖
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let u := U (List.ofFn e) n l x
  let v := V (List.ofFn e) n l x
  calc
    _ = ENNReal.ofReal (‖u + v‖ * W) := by
      congr 1
      dsimp only [sourceRGRawAdd, u, v, W, n]
      ring
    _ ≤ ENNReal.ofReal ((‖u‖ + ‖v‖) * W) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_add_le u v) hW)
    _ = _ := by
      rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1 <;> { congr 1; dsimp only [u, v, W, n]; ring }

/-- The positive prepared input of the two actual runs splits into the
normalized inherited difference, one ratio change and a local density
insertion at a singleton. The two differences are kept signed before
forming their fully tested masses. -/
theorem packet9RouteB_preparedDifference_mass_le
    {G : KernelChart} (Y P : Item5PrescribedExpansion G) (j m : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b ell : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hEll : 0 < ell) (hEll' : ell ≤ 1 / 192)
    (hY : ‖(Y.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ell)))
    (hDivY : 1 + (Y.history (j + 1)).2 ≠ 0) (hDivP : 1 + (P.history (j + 1)).2 ≠ 0)
    (hInvY : ‖(1 + (Y.history (j + 1)).2)⁻¹‖ ≤ 4 / 3)
    (hInvP : ‖(1 + (P.history (j + 1)).2)⁻¹‖ ≤ 4 / 3) :
    let s := infraredScale G.shell (j + 1)
    let t := infraredScale G.shell (j + 2)
    let F := packet9TestedPositiveFieldMass
    let localMark := fun e : SourceWord => match e with
      | [f] => sourceLocal f (fun v w => Y.source (j + 1) f v w - P.source (j + 1) f v w)
      | _ => fun _ _ _ => 0
    F (item5Difference (Y.toPrimitive.sourcePrepared (j + 1)) (P.toPrimitive.sourcePrepared (j + 1))) A κ b t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ))) *
        F (item5Difference (Y.sourcedRemainder j) (P.sourcedRemainder j)) A κ b s +
      ENNReal.ofReal ((4 / 3 : ℝ) * ‖(Y.history (j + 1)).2 - (P.history (j + 1)).2‖) *
        F (P.sourcedRemainder j) A κ b s + F localMark A κ b t := by
  intro s t F localMark
  let ζY := 1 + (Y.history (j + 1)).2
  let ζP := 1 + (P.history (j + 1)).2
  let U e := sourceRGRawNormalize ζY (item5Difference (Y.sourcedRemainder j) (P.sourcedRemainder j) e)
  let V := item5Difference (fun e => sourceRGRawNormalize ζY (P.sourcedRemainder j e))
    (fun e => sourceRGRawNormalize ζP (P.sourcedRemainder j e))
  have hHist (Z : Item5PrescribedExpansion G) (i : ℕ) :
      Z.toPrimitive.history i = Z.history i := rfl
  have hSource (Z : Item5PrescribedExpansion G) (i : ℕ) :
      Z.toPrimitive.source i = Z.source i := rfl
  have he (e : CoefficientRgEdge) (es : SourceWord) :
      item5Difference (Y.toPrimitive.sourcePrepared (j + 1)) (P.toPrimitive.sourcePrepared (j + 1)) (e :: es) =
      sourceRGRawAdd (sourceRGRawAdd (U (e :: es)) (V (e :: es))) (localMark (e :: es)) := by
    funext n l x
    simp only [Item5PrimitivePrefix.sourcePrepared, Item5PrimitivePrefix.state, KernelChart.sourceInput,
      Nat.succ_ne_zero, ne_eq, not_false_eq_true, true_and, item5Difference, U, V, localMark,
      Item5PrescribedExpansion.sourcedRemainder, Item5Expansion.positiveWords, sourceRGRawAdd,
      sourceRGRawNormalize, KernelChart.z, Fin.val_last, ζY, ζP, hHist, hSource]
    cases es with
    | nil =>
      simp only [ite_true, item5_sourceLocal_sub]
      ring
    | cons f fs =>
      simp only [List.cons_ne_nil, ite_false, add_zero]
      ring
  have hrewrite :
      F (item5Difference (Y.toPrimitive.sourcePrepared (j + 1)) (P.toPrimitive.sourcePrepared (j + 1))) A κ b t =
      F (fun e => sourceRGRawAdd (sourceRGRawAdd (U e) (V e)) (localMark e)) A κ b t := by
    unfold F packet9TestedPositiveFieldMass
    refine tsum_congr fun q => tsum_congr fun e => tsum_congr fun l => tsum_congr fun x => ?_
    rw [List.ofFn_succ, he]
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos G.shell.dStar.property (by positivity)
  have hst : t = s / 2 := infraredScale_succ _ _
  have hη : ζY - ζP = (Y.history (j + 1)).2 - (P.history (j + 1)).2 := by
    unfold ζY ζP
    ring
  have hU := packet9TestedPositiveFieldMass_normalizedCarry_le
    (item5Difference (Y.sourcedRemainder j) (P.sourcedRemainder j)) A hκ hb hs hEll hEll' hY
  have hV := packet9TestedPositiveFieldMass_ratioCarry_le (P.sourcedRemainder j) A
    hκ hb hs hDivP hDivY hInvP hInvY
  rw [hrewrite]
  refine (packet9TestedPositiveFieldMass_add_le _ _ A hb ht.le).trans ?_
  refine add_le_add_left ((packet9TestedPositiveFieldMass_add_le U V A hb ht.le).trans ?_) _
  rw [hst, ← hη]
  exact add_le_add hU hV

/-- The local density mark below the observation scale pays its own
history difference and one dyadic scale ratio from testing the singleton
leaf in ℓ¹. This estimate uses the physical density slot of the same two
prescribed runs as the field difference. -/
theorem packet9RouteB_localMark_mass_le
    {G : KernelChart} (Y P : Item5PrescribedExpansion G) (J l : ℕ)
    (a : Fin 1 → EdgeSourceProfiles) (k : ℕ+)
    {κ b κWide bWide ρ c₁ cΓ Q B : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hObs : ((k : ℕ) : ℝ) * infraredScale G.shell J < 2)
    (hMass : (∑' e, ‖packet9LatticeProfiles a k 0 e‖) ≤ B * ((k : ℕ) : ℝ))
    (hBudget : P.DifferenceBudget Y κWide bWide ρ c₁ cΓ 1 0 Q
      (fun j => Q * decay (1/32) ^ j) (J + l)) :
    let A := packet9LatticeProfiles a k
    let Γ e v w := Y.source (J + l) e v w - P.source (J + l) e v w
    packet9TestedPositiveFieldMass (fun e => match e with
      | [f] => sourceLocal f (Γ f)
      | _ => fun _ _ _ => 0) A κ b (infraredScale G.shell (J + l)) ≤
      ENNReal.ofReal (2 * (Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * Q * B *
        (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * (1 / 2 : ℝ) ^ l) := by
  intro A Γ
  let s := infraredScale G.shell (J + l)
  let K := ((k : ℕ) : ℝ)
  let C := Q * decay (1/32) ^ (J + l)
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have hΓ : ∀ e v w, ‖Γ e v w‖ ≤ C := by
    intro e v w
    simpa [Γ, C, norm_sub_rev] using (hBudget.2.2.2 (J + l) le_rfl).2.2.1 e v w
  have hC : 0 ≤ C := mul_nonneg hQ (pow_nonneg (decay_pos _).le _)
  have htest := packet9TestedPositiveFieldMass_sourceLocal_le Γ A (κ := κ) (b := b)
    hs hC hΓ (packet9_latticeProfile_summable (a 0) k) hMass
  refine htest.trans (ENNReal.ofReal_le_ofReal ?_)
  have hscale : s * K ≤ 2 * (1 / 2 : ℝ) ^ l := by
    rw [show s = infraredScale G.shell J / (2 : ℝ) ^ l from infraredScale_add_eq _ _ _,
      div_mul_eq_mul_div, mul_comm (infraredScale G.shell J) K, div_eq_mul_inv, ← inv_pow]
    simpa only [one_div] using
      (mul_le_mul_of_nonneg_right hObs.le (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ l))
  have hrate : C ≤ Q * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) := by
    unfold C
    apply mul_le_mul_of_nonneg_left _ hQ
    rw [decay_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) J, Nat.cast_nonneg (α := ℝ) l]
  calc
    _ = ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * B) * ((s * K) * C) := by ring
    _ ≤ ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * B) *
        ((2 * (1 / 2 : ℝ) ^ l) * (Q * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hscale hrate hC (by positivity)) (by positivity)
    _ = _ := by ring

open Classical in
/-- Sum the actual BBF parent lines after testing each sourced child's
anchor. The anchors may coincide. All other vertices are integrated by
their parent-line displacements, so a sourced nonroot child pays the
pointwise parent-line bound in place of an integrated one. -/
theorem packet9_testedFixedSourceAnchors_parentRows_le
    {r : ℕ} {X : Type*} [AddCommGroup X]
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (root : Fin (r + 1)) (pins : Set (Fin (r + 1))) [Fintype pins] (hroot : root ∈ pins)
    (row : Fin S.toList.length → X → ℝ) (point total : Fin S.toList.length → ℝ)
    (hrow : ∀ k z, 0 ≤ row k z) (hpoint₀ : ∀ k, 0 ≤ point k)
    (hpoint : ∀ (v : {v : Fin (r + 1) // v ≠ root}), v.val ∈ pins → ∀ z,
      row (jetKernelOneStepParentLineIndex S hS root v) z ≤
        point (jetKernelOneStepParentLineIndex S hS root v))
    (htotal : ∀ (v : {v : Fin (r + 1) // v ≠ root}), v.val ∉ pins →
      let k := jetKernelOneStepParentLineIndex S hS root v
      Summable (row k) ∧ (∑' z, row k z) ≤ total k)
    (test : (v : ↥pins) → X → ℝ) (N : ↥pins → ℝ)
    (hTest : ∀ v z, 0 ≤ test v z) (hSummable : ∀ v, Summable (test v))
    (hN : ∀ v, ∑' z, test v z ≤ N v) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e : ForestPair (Fin (r + 1)) => e.val.2) S
    let hc := (wickSpanningTrees_isTree hS).connected
    let k := jetKernelOneStepParentLineIndex S hS root
    let f (y : ↥pins → X) := ∑' x : {x : Fin (r + 1) → X // ∀ v : ↥pins, x v.val = y v},
      ∏ v : {v : Fin (r + 1) // v ≠ root},
        row (k v) (x.val v.val - x.val (renormalizedAnchorParent G hc root v))
    let g (y : ↥pins → X) := (∏ v, test v (y v)) * f y
    Summable g ∧ (∑' y, g y) ≤ (∏ v, N v) *
      ((∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∈ pins}, point (k v.val)) *
        ∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∉ pins}, total (k v.val)) := by
  classical
  intro G hc k f g
  let K := (∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∈ pins}, point (k v.val)) *
    ∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∉ pins}, total (k v.val)
  have hK : 0 ≤ K := mul_nonneg (Finset.prod_nonneg fun v _ => hpoint₀ (k v.val))
    (Finset.prod_nonneg fun v _ =>
      (tsum_nonneg (hrow (k v.val))).trans (htotal v.val v.property).2)
  have hF (y : ↥pins → X) : f y ≤ K := by
    let fixed (v : Fin (r + 1)) := if h : v ∈ pins then y ⟨v, h⟩ else 0
    let reindex : {x : Fin (r + 1) → X // ∀ v : ↥pins, x v.val = y v} ≃
        {x : Fin (r + 1) → X // ∀ v ∈ pins, x v = fixed v} :=
      Equiv.subtypeEquivRight fun x => ⟨fun h v hv => by
        have hv' : v ∈ pins := hv
        simpa [fixed, hv'] using h ⟨v, hv'⟩,
        fun h v => by simpa [fixed, v.property] using h v.val v.property⟩
    have hbound := item5_fixedSourceAnchors_parentRows_le_of_bounds S hS root
      pins hroot fixed row point total hrow hpoint₀ hpoint htotal
    exact ((reindex.tsum_eq _).trans_le hbound.2)
  let mass (y : ↥pins → X) := ∏ v, test v (y v)
  obtain ⟨ht, htN⟩ := jetKernelOneStep_fintype_product_rows test N hTest hSummable hN
  have hg (y : ↥pins → X) : 0 ≤ g y :=
    mul_nonneg (Finset.prod_nonneg fun v _ => hTest v (y v))
      (tsum_nonneg fun _ => Finset.prod_nonneg fun v _ => hrow (k v) _)
  have hb (y : ↥pins → X) : g y ≤ mass y * K :=
    mul_le_mul_of_nonneg_left (hF y) (Finset.prod_nonneg fun v _ => hTest v (y v))
  have hgs := (ht.mul_right K).of_nonneg_of_le hg hb
  refine ⟨hgs, ?_⟩
  calc
    _ ≤ ∑' y, mass y * K := hgs.tsum_le_tsum hb (ht.mul_right K)
    _ = (∑' y, mass y) * K := tsum_mul_right
    _ ≤ _ := mul_le_mul_of_nonneg_right htN hK

/-- Item 5 supplies the tested signed restart at every nonempty subword
of a fixed list of sources, with the constants chosen before the profiles
and observation window. Both sides of the comparison use the chart. -/
theorem packet9RouteB_restartSubwords_of_f54Runs
    {D : AdaptedInfraredCutoffData} (G : KernelChart)
    (hS : G.sampler = jetF54SamplingKernel D) (hD : G.shell = D.shell)
    {c₁ cΓ κ₀ ρ Cend Cz Cs : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ : 0 < κ₀) (hρ : 0 < ρ) (hEnd : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs)
    (m : ℕ) (ε R : ℝ) (S : ℕ × ℕ → ℝ) {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ κ κWide b bWide δ₀ : ℝ, 0 < κ ∧ 0 < b ∧ 0 < δ₀ ∧
      ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (Y P : Item5PrescribedExpansion G) (δ : ℝ), 0 ≤ δ → δ ≤ δ₀ →
        ∀ j : ℕ, Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ 1 δ 0 j →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ 1 δ 0 j →
        P.DifferenceBudget Y κWide bWide ρ c₁ cΓ 1 0 Q (fun t => Q * decay (1/32) ^ t) j →
        ∀ (a : Fin m → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
        ∀ (k : ℕ+) (slots : Fin (q + 1) ↪ Fin m),
        let s := infraredScale D.shell (j + 1)
        1 ≤ ((k : ℕ) : ℝ) * s → ((k : ℕ) : ℝ) * s < 2 →
        packet9TestedPositiveFieldMass (item5Difference (Y.sourcedRemainder j) (P.sourcedRemainder j))
          (packet9LatticeProfiles (a ∘ slots) k) κ b s ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * (j + 1 : ℕ))) := by
  obtain ⟨κ, κWide, b, bWide, δ₀, η₀, τ, hκpos, _, _, _, _, hb, _, _, hδ₀, _, hη₀, H⟩ :=
    G.item5_f54 D hS hD c₁ cΓ 1 κ₀ (1/192) ρ Cend Cz Cs
      h₁ hΓ le_rfl hκ (by norm_num) le_rfl hρ hEnd hz hs
  obtain ⟨B, hB, hProf⟩ := packet9LatticeProfiles_sampledMass_and_pointwise (m := m) ε R S
  let r := decay (1/4)
  let t := decay (1/32)
  have hr := decay_pos (1/4)
  have ht := decay_pos (1/32)
  have hrt : r < t := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let M := Q * (1 + (1 - r / t)⁻¹)
  have hM : 0 ≤ M := by
    have := sub_nonneg.mpr ((div_lt_one ht).mpr hrt).le
    dsimp [M]
    positivity
  let bOut := (2 : ℝ) ^ (5/2 : ℝ) * b
  have hbOut : 0 < bOut := mul_pos (by positivity) (zero_lt_one.trans_le hb)
  refine ⟨Real.sqrt 2 * κ, κWide, bOut, bWide, δ₀, mul_pos (by positivity) hκpos, hbOut,
    hδ₀, fun q => ?_⟩
  obtain ⟨Cₘ, hCₘ, Hq⟩ := H (q + 1) (by omega)
  let C := 2 * B ^ (q+1) * (Cₘ * M) * (2 : ℝ) ^ (1/128 : ℝ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Y P δ hδ hδε j hY hP hd a ha k slots s hObs hObs'
  have hobs := (Hq P Y δ 0 j Q _ hδ hδε le_rfl hη₀.le hP hY hd).2.2.2.2.1
  simp only [Nat.add_sub_cancel, mul_zero, zero_mul, Real.rpow_zero, mul_one, hD] at hobs
  have hact : activities j (1/4) Q (fun n => Q * t ^ n) ≤ M * t ^ j := by
    unfold activities
    simp only [Packet3.memory, ← decay_pow, Nat.sub_zero]
    rw [show (∑ n ∈ Finset.range (j + 1), r ^ (j - n) * (Q * t ^ n)) =
        Q * ∑ n ∈ Finset.range (j + 1), r ^ (j - n) * t ^ n by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
    calc
      _ ≤ Q * t ^ j + Q * ((1 - r / t)⁻¹ * t ^ j) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrt.le _) hQ)
          (mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le hr.le ht hrt j) hQ)
      _ = _ := by dsimp [M]; ring
  have hrate : t ^ j ≤ (2 : ℝ) ^ (1 / 128 : ℝ) *
      (2 : ℝ) ^ (-(1 / 128 : ℝ) * (j + 1 : ℕ)) := by
    rw [show t = decay (1/32) from rfl, decay_pow, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) j]
  have hseed := packet9RouteB_restartSubwordMass_le_of_jointMass Y P j a slots k hB hbOut.le
    (fun i => (hProf a ha k i).1) (fun i => (hProf a ha k i).2) hObs hObs' hobs
  refine hseed.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2 * B ^ (q+1) * (Cₘ * (M * t ^ j)) := by gcongr
    _ ≤ 2 * B ^ (q+1) * (Cₘ * (M * ((2 : ℝ) ^ (1 / 128 : ℝ) *
        (2 : ℝ) ^ (-(1 / 128 : ℝ) * (j + 1 : ℕ))))) := by gcongr
    _ = _ := by dsimp [C]; ring

/-- A pinned marked covariance line can keep a fraction of its spatial
weight. Interpolate the actual relative pointwise and summed estimates
at the same jet labels and displacement. At fraction `θ` the scale
power is `1 - 2 * θ` instead of the unweighted pointwise power one. -/
theorem packet9_markedParentLine_weightedPointwise
    {G : KernelChart} {X Y : Item5PrescribedExpansion G} {j : ℕ}
    {κ c₁ cΓ M d θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hPair : X.RelativePairing Y j κ c₁ cΓ M d)
    (α β : Option (Fin 2)) (hBranch : G.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none)
    (l r : JetLeg) (x : Pt) :
    let s := infraredScale G.shell j
    let z := ‖sineWickCovariance (Y.oldPair j).value α β (l,x) (r,0) -
      sineWickCovariance (X.oldPair j).value α β (l,x) (r,0)‖
    let p := item5CenteredLegCost (M * s) s α l
    let q := item5CenteredLegCost (M * s) s β r
    z * jetKernelOneStepLineWeight (θ * κ) s x ≤
      ((d * cΓ * s) * p * q) ^ (1 - θ) * ((d * c₁ / s) * p * q) ^ θ := by
  intro s z p q
  obtain ⟨hL, hPoint⟩ := hPair α β hBranch
  let W := jetKernelOneStepLineWeight κ s x
  have hPoint' : z ≤ (d * cΓ * s) * p * q := hPoint (l, x) (r, 0)
  have hSum : z * W ≤ (d * c₁ / s) * p * q :=
    ((hL l r).1.le_tsum x (fun y _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).trans (hL l r).2
  have hz : 0 ≤ z := norm_nonneg _
  have hW : 0 ≤ W := Real.exp_nonneg _
  have hweight : jetKernelOneStepLineWeight (θ * κ) s x = W ^ θ := by
    dsimp only [W, jetKernelOneStepLineWeight]
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hweight]
  calc
    _ = z ^ (1 - θ) * (z * W) ^ θ := by
      rw [Real.mul_rpow hz hW, ← mul_assoc, ← Real.rpow_add_of_nonneg hz (sub_nonneg.mpr hθ') hθ,
        sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow hz hPoint' (sub_nonneg.mpr hθ'))
      (Real.rpow_le_rpow (mul_nonneg hz hW) hSum hθ)
      (Real.rpow_nonneg (mul_nonneg hz hW) _) (Real.rpow_nonneg (hz.trans hPoint') _)

/-- At a Wick allocation with several sourced children, each of those
children has strictly smaller source order. Counting the occurrence
slots keeps the induction valid for repeated edges. -/
theorem packet9_allocatedSubword_length_lt_of_other_child {r : ℕ}
    (e : SourceWord) (owner : Fin e.length → Fin r) {i j : Fin r}
    (hij : i ≠ j) (hj : subword e owner j ≠ []) :
    (subword e owner i).length < e.length := by
  classical
  let n (k : Fin r) := (subword e owner k).length
  have hpos : 0 < n j := List.length_pos_iff.mpr hj
  have hsum : n i + n j ≤ ∑ k, n k := by
    simpa [Finset.sum_pair hij] using
      (Finset.sum_le_sum_of_subset_of_nonneg
        (s := ({i, j} : Finset (Fin r))) (t := Finset.univ) (f := n)
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))
  have htotal : (∑ k, n k) = e.length := item5_sum_subword_length e owner
  rw [htotal] at hsum
  change n i < e.length
  omega

/-- A merger with `p` nonempty allocated children introduces only
`p - 1` nonroot pins. This cost plus the corresponding budgets within
the children is exactly the parent's source order minus one. -/
theorem packet9_allocatedSubword_parentPinBudget {r : ℕ}
    (e : SourceWord) (owner : Fin e.length → Fin r) :
    let n i := (subword e owner i).length
    let sourced := Finset.univ.filter fun i => 0 < n i
    (∑ i ∈ sourced, (n i - 1)) + (sourced.card - 1) = e.length - 1 := by
  classical
  intro n sourced
  have hsum : (∑ i ∈ sourced, n i) = e.length := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans (item5_sum_subword_length e owner)
    intro i _ hi
    by_contra! hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hn⟩)
  have hcount : (∑ i ∈ sourced, (n i - 1)) + sourced.card = e.length := by
    calc
      _ = (∑ i ∈ sourced, (n i - 1)) + ∑ _i ∈ sourced, 1 := by simp
      _ = ∑ i ∈ sourced, n i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_filter.mp hi).2
        omega
      _ = e.length := hsum
  by_cases he : sourced.card = 0
  · have hs : sourced = ∅ := Finset.card_eq_zero.mp he
    rw [hs, Finset.sum_empty] at hsum ⊢
    simp [← hsum]
  · omega

/-- A one-child vacuum closure spends exactly the field powers in the
tested incoming mass. The same complete child word occurs in the row,
its field factorial and the Gram bound. Source tests may be multiplied
before summing the scalar rows. -/
theorem packet9_unaryVacuumRow_norm_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {κ s Cint Cgram Cpoint b : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Cint Cgram Cpoint)
    (hgram : Cgram ≤ b ^ 2) {q : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + 0))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + 0) → JetLeg × Pt)
    (K : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → Pt) → ℂ) :
    let n := (a.words 0).length
    let l := fun i => (z ((a.words 0).get i)).1
    let x := fun i => (z ((a.words 0).get i)).2
    let C := jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd 0 i))
    ‖jetKernelOneStepDatumNormalization a * (jetKernelOneStepInputProduct a K z *
      renormalizedVertexBBFChannel a C h.1.val h.2.val)‖ ≤
      ‖K 0 l x‖ * (b ^ n / n.factorial) * s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l := by
  intro n l x C
  let R := jetKernelOneStepCovariance (sourceRGRescaledPairing g s).value (fun i => z (Fin.castAdd 0 i))
  have hn : n = 2 * q := by
    have hsum := jetKernelOneStep_sum_occurrences a (fun _ => (1 : ℕ))
    simp only [Fin.sum_univ_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.add_zero] at hsum
    change n = q + q at hsum
    omega
  have hscale := sourceRGVacuumChannel_norm_eq_rescaled g G.scale_pos a h z K
  have htree := unaryVacuum_tree_length a h
  have hprod : ‖contractionCovarianceProduct R h.2.val‖ = 1 := by
    have aux {r : ℕ} (hr : r = 0) (v : ContractionHistory q r) :
        ‖contractionCovarianceProduct R v‖ = 1 := by
      subst r
      rw [contractionCovarianceProduct, norm_one]
    exact aux htree h.2.val
  have hG := sourceMerger_bbfChannel_norm_le G a h z
  change ‖renormalizedVertexBBFChannel a R h.1.val h.2.val‖ ≤
    ‖contractionCovarianceProduct R h.2.val‖ * (Cgram * s) ^ (q - h.1.val.toList.length) at hG
  have hdegree : q - h.1.val.toList.length = q := by rw [htree, Nat.sub_zero]
  rw [hprod, one_mul, hdegree] at hG
  have hexp : (n : ℝ) / 2 = (q : ℝ) := by rw [hn]; push_cast; ring
  have hpower : (Cgram * s) ^ q ≤ b ^ n * s ^ ((n : ℝ) / 2) := by
    rw [hexp, Real.rpow_natCast, hn, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ G.gram_pos.le hgram _) (pow_nonneg G.scale_pos.le q)
  rw [norm_mul, ← hscale]
  have hin : jetKernelOneStepInputProduct a (fun i α y => (s : ℂ) ^ jetWordOrder α * K i α y) z =
      (s : ℂ) ^ jetWordOrder l * K 0 l x := Fin.prod_univ_one _
  rw [hin]
  simp only [jetKernelOneStepDatumNormalization, Nat.factorial_zero, Nat.cast_one, one_div,
    Fin.prod_univ_one, norm_mul, norm_inv, Complex.norm_natCast,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg G.scale_pos.le]
  change ((n.factorial : ℝ)⁻¹) * (s ^ jetWordOrder l * ‖K 0 l x‖ *
    ‖renormalizedVertexBBFChannel a R h.1.val h.2.val‖) ≤ _
  calc
    _ ≤ ((n.factorial : ℝ)⁻¹) * (s ^ jetWordOrder l * ‖K 0 l x‖ *
        (b ^ n * s ^ ((n : ℝ) / 2))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hG.trans hpower)
          (mul_nonneg (pow_nonneg G.scale_pos.le _) (norm_nonneg _))) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Weak51

end
