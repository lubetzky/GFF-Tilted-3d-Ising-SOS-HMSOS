-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactRowsSummable
import TiltedIsing.Impl.Reference.PositionShellFinite
import Mathlib.Tactic

/-! # Absolute Taylor contact amplitudes before the moving Fourier test -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The selected shell activity controls its weighted raw subsets and
the carried, unary and connected contact amplitude series. No choice
of a tested coordinate or a source transfer enters these estimates. -/
theorem selectedNativeTransferContactAmplitudes_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (a A : ℝ), 0 < a → 0 < A → a + A/4 ≤ A →
      Γ ≤ (A/4)^2 → a + 4 * Real.sqrt Γ ≤ A →
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      let spatial (n : Fin 2) (i : I n)
          (Y : VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂Y.variation
      (∀ n i, spatial n i (U n i) < ⊤) →
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let price (n : Fin 2) (i : I n)
          (Y : VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        nativeJetMass (T L) κ A R R (labels.directions n i) (d n ^ (labels.degree n i/2) • Y)
      (∀ n, (∑' i, price n i (U n i)) < ⊤) →
      ENNReal.ofReal θ * (∑' i, price 0 i (U 0 i)) ≤ 1/2 →
      ∀ m : Fin 2,
      let geometry := nativePositionShellGeometryT D g j L
      let trimGeometry := nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _))
      let ζ := if m = 0 then nativeDivisor D g (j+1) else 1
      (∀ r' (p : NativePositionShellTuple I m r') (K : NativePositionRetainedSubset
        (fun i => labels.degree _ (p i)) (fun i => labels.colors _ (p i))),
        let raw := K.coefficient geometry 0 (fun i => labels.directions _ (p i)) nativePositionTupleSource
          (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i))
          (if m = 0 then ((r'+1 : ℕ) : ℂ)⁻¹ else 1)
        IsFiniteMeasure raw.variation ∧
          (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂raw.variation) < ⊤) ∧
      (∀ l : NativePositionLocalLabel m, Summable fun i : I m =>
        nativePositionContactAmplitude (nativePositionCarryTrim labels i)
          trimGeometry (labels.colors m i) ζ (d m ^ (labels.degree m i/2) • U m i) l) ∧
      (∀ (l : NativePositionLocalLabel m) r',
        Summable fun p : NativePositionShellTuple I m r' =>
          ∑' K, nativePositionConnectedContactRowT labels D g j L l U p K) ∧
      (∀ l : NativePositionLocalLabel m,
        Summable fun r' : ℕ => ∑' p : NativePositionShellTuple I m r', ∑' K,
          nativePositionConnectedContactRowT labels D g j L l U p K) := by
  classical
  obtain ⟨Γp, κp, hΓp, hκp, hProper⟩ :=
    selectedPositionTorusProperUnaryContact_difference_enorm_le_of_inputMass P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hSeries⟩ :=
    selectedPositionTorusConnectedContactSeries_difference_enorm_le_of_activity P
  obtain ⟨κf, hκf, hFin⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  refine ⟨θ, max Γp Γc, min κp (min κc κf), hθ, hΓp.trans (le_max_left _ _),
    lt_min hκp (lt_min hκc hκf), ?_⟩
  intro chart g j D R T hz L hL _ _ _ κ hκ hcap I labels U a A ha hA hUnaryReserve hGram
    hConnectedReserve hDirs spatial hU d price hE hSmall m geometry trimGeometry ζ
  have hR : 0 < R := by dsimp [R]; positivity
  have hFinite (n : Fin 2) (i : I n) : IsFiniteMeasure (U n i).variation := by
    let _ : Nonempty (Fin (labels.degree n i) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n i⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ.le _).trans_lt
      (hU n i)
  -- the raw contracted rows are finite
  have hRaw (r' : ℕ) (p : NativePositionShellTuple I m r')
      (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))) :=
    hFin chart g j hz hL κ hκ.le ((hcap.trans (min_le_right _ _)).trans (min_le_right _ _))
      K 0 (fun i => labels.directions _ (p i)) (fun k => hDirs _ (p k))
      (fun k => labels.even _ (p k)) nativePositionTupleSource
      (fun i => d (nativePositionTupleSector m i)) (if m = 0 then ((r'+1 : ℕ) : ℂ)⁻¹ else 1)
      (fun i => U _ (p i)) (fun k => hU _ (p k))
  -- carried contacts
  have hCarry (l : NativePositionLocalLabel m) :
      Summable fun i : I m => nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        trimGeometry (labels.colors m i) ζ (d m ^ (labels.degree m i/2) • U m i) l :=
    (nativePositionCarryContacts_difference_enorm_le_of_inputMass labels m (T L) κ R A hR hκ hA
      (d m) ζ U U l (hE m) (hE m)).1.of_norm
  -- positive-order contacts
  have hSmall' : ENNReal.ofReal θ * (∑' i, max (price 0 i (U 0 i)) (price 0 i (U 0 i))) ≤ 1/2 := by
    simpa only [max_self] using hSmall
  have hE' (n : Fin 2) : (∑' i, max (price n i (U n i)) (price n i (U n i))) < ⊤ := by
    simpa only [max_self] using hE n
  have hConnectedReserve' : a + 4 * Real.sqrt Γc ≤ A :=
    (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_max_right Γp Γc)) (by norm_num : (0 : ℝ) ≤ 4))).trans hConnectedReserve
  have hAbs (l : NativePositionLocalLabel m) :
      (∑' n : ℕ, ∑' h : I m, ∑' q : Fin (n+1) → I 0, ∑' K,
        ‖nativePositionConnectedContactRowT labels D g j L l U (nativePositionRootedTuple h q) K‖ₑ)
          < ⊤ := by
    have hS := (hSeries chart g j hz hL κ hκ ((hcap.trans (min_le_right _ _)).trans (min_le_left _ _))
      labels U U hDirs m l a A ha hConnectedReserve' hU hU hSmall').1
    refine hS.trans_lt ?_
    refine ENNReal.mul_lt_top (by finiteness) (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) (hE' m)) (hE' 0))
  have hOrders (l : NativePositionLocalLabel m) :=
    (nativePositionConnectedTaylorContacts_difference_enorm_le_of_summable labels D g j L l U U
      (hAbs l) (hAbs l)).1
  -- proper unary contacts
  have hUnary (l : NativePositionLocalLabel m) :
      Summable fun i : I m => ∑' K, nativePositionUnaryContactRowT labels D g j L l U i K := by
    let cost := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
      ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
    let C := cost * ENNReal.ofReal (16*Γp/A^2) * ENNReal.ofReal (R^2/R^m.val)
    have hRow (i : I m) :
        (∑' K, ‖nativePositionUnaryContactRowT labels D g j L l U i K‖ₑ) ≤
          C * price m i (U m i) := by
      obtain ⟨hU', _, _, _⟩ := hProper chart g j hz hL κ hκ (hcap.trans (min_le_left _ _)) m
        (labels.even m i) (labels.colors m i) (labels.directions m i) (hDirs m i) (U m i) (U m i)
        (d m) ζ a A ha hA hUnaryReserve ((le_max_left _ _).trans hGram) (hU m i) (hU m i) l
      let f := labels.degree m i
      let k := ordinaryJetOrder (labels.directions m i)
      have hFactor :
          ENNReal.ofReal (R^2/R^m.val) * ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2) =
            ENNReal.ofReal ((Real.sqrt R)^f * R^k) * ENNReal.ofReal (A^f) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [pow_add]
        field_simp
      have hPrice (Y : VectorMeasure ((Fin (labels.degree m i) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :
          cost * (spatial m i Y * ‖(d m)^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^k) *
            ENNReal.ofReal ((16*Γp/A^2)*A^f)) = C * price m i Y := by
        change _ = (cost * ENNReal.ofReal (16*Γp/A^2) * ENNReal.ofReal (R^2/R^m.val)) *
          (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2) * spatial m i ((d m)^(f/2) • Y))
        have hSmul : spatial m i ((d m)^(f/2) • Y) = ‖(d m)^(f/2)‖ₑ * spatial m i Y := by
          unfold spatial
          rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
            ← enorm_eq_nnnorm]
        rw [hSmul, ENNReal.ofReal_mul (q := A^f) (show 0 ≤ 16*Γp/A^2 by positivity)]
        conv_rhs =>
          rw [show (cost * ENNReal.ofReal (16*Γp/A^2) * ENNReal.ofReal (R^2/R^m.val)) *
              (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2) *
                (‖(d m)^(f/2)‖ₑ * spatial m i Y)) =
              (cost * ENNReal.ofReal (16*Γp/A^2)) *
                ((ENNReal.ofReal (R^2/R^m.val) *
                  ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2)) *
                  (‖(d m)^(f/2)‖ₑ * spatial m i Y)) by ac_rfl, hFactor]
        ac_rfl
      exact hU'.trans_eq (hPrice _)
    have hC : C < ⊤ := by
      unfold C cost
      finiteness
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    refine ((ENNReal.tsum_le_tsum fun i => enorm_tsum_le_tsum_enorm.trans (hRow i)).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hC (hE m)
  -- summability over tuples at each order
  have hTuples (l : NativePositionLocalLabel m) (r' : ℕ) :
      Summable fun p : NativePositionShellTuple I m r' =>
        ∑' K, nativePositionConnectedContactRowT labels D g j L l U p K := by
    cases r' with
    | zero =>
      simp_rw [nativePositionConnectedContactRowT_order_zero labels D g j L l U]
      rw [← (nativePositionRootedTupleEquiv (I := I) m 0).summable_iff]
      have hProd := (Equiv.prodUnique (I m) (Fin 0 → I 0)).summable_iff.mpr (hUnary l)
      exact hProd
    | succ n =>
      apply Summable.of_norm
      apply tsum_enorm_ne_top_iff_summable_norm.mp
      refine (lt_of_le_of_lt ?_ (hAbs l)).ne
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [← (nativePositionRootedTupleEquiv (I := I) m (n+1)).tsum_eq, ENNReal.tsum_prod']
      exact ENNReal.tsum_le_tsum fun h => ENNReal.tsum_le_tsum fun q => enorm_tsum_le_tsum_enorm
  -- summability over orders
  have hOrdersAll (l : NativePositionLocalLabel m) :
      Summable fun r' : ℕ => ∑' p : NativePositionShellTuple I m r', ∑' K,
        nativePositionConnectedContactRowT labels D g j L l U p K :=
    (summable_nat_add_iff 1).mp (hOrders l)
  exact ⟨hRaw, hCarry, hTuples, hOrdersAll⟩

end TiltedIsing.Impl.Reference.Packet7R1
