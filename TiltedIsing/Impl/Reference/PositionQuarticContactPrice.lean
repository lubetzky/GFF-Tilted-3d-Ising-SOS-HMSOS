-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticSignReadout
import all TiltedIsing.Impl.Reference.PositionContactVariation
public import TiltedIsing.Impl.Reference.PositionKineticContactDifference
public import TiltedIsing.Impl.Reference.PositionTorusConnectedMaskedRead
public import TiltedIsing.Impl.Reference.PositionUndividedKinetic
import Mathlib.Tactic

/-! # Depth-independent price of the unrescaled ordinary quartic contact -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem quarticContact_enorm_le_of_firstContact
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (tr : NativePositionTrim f 0 dirs) (G : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {M : ℝ≥0∞} (hM : ∀ pin, ‖nativePositionTrimFirstContact G pin U‖ₑ ≤ M)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ‖nativePositionContactAmplitude (m := 0) tr G β 1 U
        (.inr nativePositionLocalQuarticColors)‖ₑ ≤
      (24 * ENNReal.ofReal (a^4)⁻¹) *
        (ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs) / R^2) * M) := by
  classical
  have hdeg : nativePositionLocalWordLabels.degree 0 (.inr nativePositionLocalQuarticColors) = 4 :=
    rfl
  by_cases hf : f = 4
  · subst f
    rw [nativePositionContactAmplitude_canonical_quartic]
    by_cases hd : ordinaryJetOrder dirs = 0
    · simp only [hd, if_pos, inv_one, one_pow, one_mul, enorm_mul, pow_zero, mul_one]
      have hPrice : (a * Real.sqrt R)^4 / R^2 = a^4 := by
        rw [mul_pow, show (Real.sqrt R)^4 = R^2 by nlinarith [Real.sq_sqrt hR.le]]
        exact mul_div_cancel_right₀ _ (pow_ne_zero _ hR.ne')
      rw [hPrice, ← mul_assoc, mul_assoc 24, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), ENNReal.ofReal_one, mul_one]
      exact mul_le_mul' (nativePositionQuarticContactSign_enorm_le _ _) (hM _)
    · simp [hd]
  · have hne : f ≠ nativePositionLocalWordLabels.degree 0 (.inr nativePositionLocalQuarticColors) :=
      fun h => hf (h.trans hdeg)
    simp only [nativePositionContactAmplitude, dite_eq_right hne, enorm_zero, zero_le]

/-- With outgoing divisor one, the canonical quartic contact has a
depth-independent bound in the incoming engineering units. -/
theorem nativePositionQuarticContactT_enorm_le_engineeringMass
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (tr : NativePositionTrim f 0 dirs) (T κ R a : ℝ)
    [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (ha : 0 < a) (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    ‖nativePositionContactAmplitude (m := 0) tr (nativePositionTrimGeometryT T R hR) β 1 U
        (.inr nativePositionLocalQuarticColors)‖ₑ ≤
      (24 * ENNReal.ofReal (a^4)⁻¹) *
        (ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs) / R^2) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) :=
  quarticContact_enorm_le_of_firstContact tr _ β U
    (fun pin => nativePositionFirstContactT_enorm_le T κ R hR hκ pin U) ha hR

/-- The signed quartic contact difference of one Wick tuple has a cost
proportional to the untrimmed difference engineering mass. Its factor
`R⁻²` cancels the `R²` in the summed mesh budget. -/
theorem nativePositionUndividedTupleQuarticContact_sub_enorm_le
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * (packet7InitialRadius D / 2 * L))]
    (U V : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (hFin : ∀ k, IsFiniteMeasure (nativePositionUndividedTupleRow labels D g j L U p k).variation ∧
      IsFiniteMeasure (nativePositionUndividedTupleRow labels D g j L V p k).variation) :
    let R := ((2 : ℝ)^j)⁻¹
    let T := packet7InitialRadius D / 2 * L
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let contact (Y : NativePositionWords labels)
        (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
          0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}) :=
      let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) k
      nativePositionContactAmplitude (m := 0)
        (K.trim (fun l => labels.directions _ (p l)) (by decide))
        (nativePositionTrimGeometryT T R hR) K.colors 1
        (nativePositionUndividedTupleRow labels D g j L Y p k) (.inr nativePositionLocalQuarticColors)
    ‖((r+1 : ℕ) : ℂ)⁻¹ * ∑ k, contact U k -
        ((r+1 : ℕ) : ℂ)⁻¹ * ∑ k, contact V k‖ₑ ≤
      (24 * ENNReal.ofReal ((a^4 * R^2)⁻¹)) *
        nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V p := by
  intro R T hR contact
  have hinv : ‖((r+1 : ℕ) : ℂ)⁻¹‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
    exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos r))
  have hPoint k : ‖contact U k - contact V k‖ₑ ≤
      let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) k
      (24 * ENNReal.ofReal ((a^4 * R^2)⁻¹)) *
        (ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
          R^(ordinaryJetOrder (K.directions fun l => labels.directions _ (p l)))) *
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂
          (nativePositionUndividedTupleRow labels D g j L U p k -
            nativePositionUndividedTupleRow labels D g j L V p k).variation) := by
    obtain ⟨hU,hV⟩ := hFin k
    dsimp only [contact]
    let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l)) k
    have hDiff := nativePositionContactAmplitudeT_sub (m := 0)
      (K.trim (fun l => labels.directions _ (p l)) (by decide))
      T R hR K.colors 1
      (nativePositionUndividedTupleRow labels D g j L U p k)
      (nativePositionUndividedTupleRow labels D g j L V p k)
      (.inr nativePositionLocalQuarticColors)
    dsimp only at hDiff
    rw [← hDiff]
    refine (nativePositionQuarticContactT_enorm_le_engineeringMass _ T κ R a hR hκ ha _ _).trans_eq ?_
    let e := (a * Real.sqrt R)^K.degree *
      R^(ordinaryJetOrder (K.directions fun l => labels.directions _ (p l)))
    let S := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂
      (nativePositionUndividedTupleRow labels D g j L U p k -
        nativePositionUndividedTupleRow labels D g j L V p k).variation
    change (24 * ENNReal.ofReal (a^4)⁻¹) * (ENNReal.ofReal (e / R^2) * S) =
      (24 * ENNReal.ofReal ((a^4 * R^2)⁻¹)) * (ENNReal.ofReal e * S)
    have hPrice : ENNReal.ofReal (e / R^2) = ENNReal.ofReal (R^2)⁻¹ * ENNReal.ofReal e := by
      rw [← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, mul_comm e]
    have hScale : ENNReal.ofReal (a^4)⁻¹ * ENNReal.ofReal (R^2)⁻¹ =
        ENNReal.ofReal ((a^4 * R^2)⁻¹) := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_inv]
    rw [hPrice]
    calc
      _ = (24 * (ENNReal.ofReal (a^4)⁻¹ * ENNReal.ofReal (R^2)⁻¹)) *
          (ENNReal.ofReal e * S) := by ac_rfl
      _ = _ := by rw [hScale]
  rw [← mul_sub, ← Finset.sum_sub_distrib, enorm_mul]
  refine (mul_le_mul' hinv (enorm_sum_le _ _)).trans ?_
  rw [one_mul]
  unfold nativePositionUndividedTupleDifferenceMass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hPoint k

/-- Summing the signed quartic tuple differences retains the untrimmed
difference budget and its incoming engineering factor. -/
theorem selectedPositionUndividedRows_quarticContact_difference_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        [Fact (0 < (R/2) * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      ∀ (U V : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
        [∀ n l, IsFiniteMeasure (V n l).variation] (a A : ℝ),
        0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let T := (packet7InitialRadius D / 2) * L
      let price (n : Fin 2) (l : I n)
          (μ : VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
          R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂μ.variation
      let eU (l : I 0) := price 0 l (U 0 l)
      let eV (l : I 0) := price 0 l (V 0 l)
      let eD (l : I 0) := price 0 l (U 0 l - V 0 l)
      ENNReal.ofReal θ * ((∑' l, eU l) + ∑' l, eV l) ≤ 1/2 →
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let ct (Y : NativePositionWords labels) (x : Σ r, NativePositionShellTuple I 0 r) :=
        ((x.1+1 : ℕ) : ℂ)⁻¹ *
          ∑ k : {k : ∀ l, Finset (Fin (labels.degree _ (x.2 l))) //
            0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (x.2 l)) k},
            let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (x.2 l))
              (fun l => labels.colors _ (x.2 l)) k
            nativePositionContactAmplitude (m := 0)
              (K.trim (fun l => labels.directions _ (x.2 l)) (by decide))
              (nativePositionTrimGeometryT T R hR) K.colors 1
              (nativePositionUndividedTupleRow labels D g j L Y x.2 k)
              (.inr nativePositionLocalQuarticColors)
      (∑' x, ‖ct U x - ct V x‖ₑ) ≤ (24 * ENNReal.ofReal ((a^4 * R^2)⁻¹)) *
        (ENNReal.ofReal (R^2) * (ENNReal.ofReal N * (∑' l, eD l) +
          (32 * ENNReal.ofReal θ * ((∑' l, eU l) + ∑' l, eV l) * (∑' l, eD l) +
            8 * ENNReal.ofReal θ * ((∑' l, eU l) + ∑' l, eV l) * (∑' l, eD l)))) := by
  classical
  obtain ⟨θ, Γ, N, κ₁, hθ, hΓ, hN, hκ₁, H2⟩ := selectedPositionUndividedRows_differenceBudget P
  obtain ⟨_θ', Γ', _N', κ₂, _hθ', _hΓ', _hN', hκ₂, H1⟩ := selectedPositionUndividedTuple_differenceMass_le P
  refine ⟨θ, max Γ Γ', N, min κ₁ κ₂, hθ, hΓ.trans (le_max_left _ _), hN, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j D R hz L hL _ _ _ κ hκ hcap I labels hDirs U V _ _ a A ha hA hRes4 hRes hGram T
    price eU eV eD hsmall hR ct
  have hRes4' (Γ'' : ℝ) (h : Γ'' ≤ max Γ Γ') : a + 4 * Real.sqrt Γ'' ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))).trans hRes4
  have hB := H2 i g j hz hL κ hκ.le (hcap.trans (min_le_left _ _)) labels hDirs U V a A ha.le hA
    (hRes4' Γ (le_max_left _ _)) hRes ((le_max_left _ _).trans hGram) hsmall
  let Kc := 24 * ENNReal.ofReal ((a^4 * R^2)⁻¹)
  have hx (x : Σ r, NativePositionShellTuple I 0 r) := nativePositionUndividedTupleQuarticContact_sub_enorm_le
    labels D g j L U V x.2 κ a hκ ha (H1 i g j hz hL κ hκ.le (hcap.trans (min_le_right _ _)) labels
      hDirs U V a A ha.le hA (hRes4' Γ' (le_max_right _ _)) hRes ((le_max_right _ _).trans hGram) x.2).1
  have s1 : (∑' x, ‖ct U x - ct V x‖ₑ) ≤ ∑' x : (Σ r, NativePositionShellTuple I 0 r),
      Kc * nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V x.2 :=
    ENNReal.tsum_le_tsum hx
  have s2 : (∑' x : (Σ r, NativePositionShellTuple I 0 r),
      Kc * nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V x.2) =
      Kc * ∑' r, ∑' p : NativePositionShellTuple I 0 r,
        nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V p := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_sigma']
  exact (s1.trans_eq s2).trans (mul_le_mul' (le_refl Kc) hB)

end TiltedIsing.Impl.Reference.Packet7R1
