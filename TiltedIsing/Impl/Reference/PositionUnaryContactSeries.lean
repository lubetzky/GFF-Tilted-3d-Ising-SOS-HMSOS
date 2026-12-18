-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUnaryContactVariation
import Mathlib.Tactic

/-! # Summing the proper unary torus contacts -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The actual proper unary subsets in the coordinates of their single input. -/
@[expose] noncomputable def nativePositionUnaryContactRowT
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    {m : Fin 2} (l : NativePositionLocalLabel m) (Y : NativePositionWords labels)
    (i : I m) (K : NativePositionProperUnarySubset (labels.colors m i)) : ℂ :=
  let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
  let dirs := fun _ => labels.directions m i
  let raw := K.val.coefficient (nativePositionShellGeometryT D g j L) 0 dirs
    (fun l => ⟨0,l⟩) (fun _ => Y m i) (fun _ => d) 1
  nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le m))
    (nativePositionTrimGeometryT ((packet7InitialRadius D / 2) * L) ((2 : ℝ)^j)⁻¹
      (inv_pos.mpr (pow_pos zero_lt_two _))) K.val.colors ζ raw l

/-- The proper unary contact sum over input words is controlled by the
corresponding incoming sector difference. -/
theorem selectedPositionTorusUnaryContacts_difference_enorm_le_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (m : Fin 2)
        (U V : NativePositionWords labels) (a A : ℝ),
      0 < a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∀ i k, (labels.directions m i k).length ≤ 2) →
      let spatial (i : I m) (Y : VectorMeasure ((Fin (labels.degree m i) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂Y.variation
      (∀ i, spatial i (U m i) < ⊤) → (∀ i, spatial i (V m i) < ⊤) →
      let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
      let scaled (Y : NativePositionWords labels) (i : I m) := d^(labels.degree m i/2) • Y m i
      let mass (Y : ∀ i : I m, VectorMeasure
          ((Fin (labels.degree m i) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
        nativeJetFamilyMass (labels.degree m) (T L) κ A R R (labels.directions m) Y
      mass (scaled U) < ⊤ → mass (scaled V) < ⊤ →
      ∀ l : NativePositionLocalLabel m,
      let row := nativePositionUnaryContactRowT labels D g j L l
      let C := (max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
        ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)) *
        ENNReal.ofReal (16*Γ/A^2) * ENNReal.ofReal (R^2/R^m.val)
      ‖(∑' i, ∑' K, row U i K) - (∑' i, ∑' K, row V i K)‖ₑ ≤
        C * mass (scaled U - scaled V) := by
  classical
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionTorusProperUnaryContact_difference_enorm_le_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro chart g j D R T hz L hL _ _ _ κ hκ hcap I labels m U V a A ha hA hReserve hGram
    hDirs spatial hU hV d ζ scaled mass hMassU hMassV l row C
  have hR : 0 < R := by dsimp [R]; positivity
  let Vec (i : I m) := VectorMeasure ((Fin (labels.degree m i) ⊕ Fin m.val) → ℝ × ℝ) ℂ
  let price (i : I m) (Y : Vec i) :=
    nativeJetMass (T L) κ A R R (labels.directions m i) (d^(labels.degree m i/2) • Y)
  have hFinite (i : I m) (Y : Vec i) (hY : spatial i Y < ⊤) : IsFiniteMeasure Y.variation := by
    let _ : Nonempty (Fin (labels.degree m i) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m i⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ.le _).trans_lt hY
  have hRow (i : I m) :
      (∑' K, ‖row U i K‖ₑ) ≤ C * price i (U m i) ∧
      (∑' K, ‖row V i K‖ₑ) ≤ C * price i (V m i) ∧
      ‖(∑' K, row U i K) - (∑' K, row V i K)‖ₑ ≤ C * price i (U m i - V m i) := by
    have := hFinite i (U m i) (hU i)
    have := hFinite i (V m i) (hV i)
    obtain ⟨hU', hV', _, hDiff⟩ := hTuple chart g j hz hL κ hκ hcap m (labels.even m i)
      (labels.colors m i) (labels.directions m i) (hDirs i) (U m i) (V m i)
      d ζ a A ha hA hReserve hGram (hU i) (hV i) l
    let f := labels.degree m i
    let k := ordinaryJetOrder (labels.directions m i)
    let cost := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
      ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
    have hFactor :
        ENNReal.ofReal (R^2/R^m.val) * ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2) =
          ENNReal.ofReal ((Real.sqrt R)^f * R^k) * ENNReal.ofReal (A^f) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_add]
      field_simp
    have hPrice (Y : Vec i) :
        cost * (spatial i Y * ‖d^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^k) *
          ENNReal.ofReal ((16*Γ/A^2)*A^f)) = C * price i Y := by
      change _ = (cost * ENNReal.ofReal (16*Γ/A^2) * ENNReal.ofReal (R^2/R^m.val)) *
        (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2) * spatial i (d^(f/2) • Y))
      have hSmul : spatial i (d^(f/2) • Y) = ‖d^(f/2)‖ₑ * spatial i Y := by
        unfold spatial
        rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
          ← enorm_eq_nnnorm]
      rw [hSmul, ENNReal.ofReal_mul (q := A^f) (show 0 ≤ 16*Γ/A^2 by positivity)]
      conv_rhs =>
        rw [show (cost * ENNReal.ofReal (16*Γ/A^2) * ENNReal.ofReal (R^2/R^m.val)) *
            (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2) * (‖d^(f/2)‖ₑ * spatial i Y)) =
            (cost * ENNReal.ofReal (16*Γ/A^2)) *
              ((ENNReal.ofReal (R^2/R^m.val) * ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2)) *
                (‖d^(f/2)‖ₑ * spatial i Y)) by ac_rfl, hFactor]
      ac_rfl
    exact ⟨hU'.trans_eq (hPrice _), hV'.trans_eq (hPrice _), hDiff.trans_eq (hPrice _)⟩
  have hC : C < ⊤ := by
    unfold C
    finiteness
  have hSum (Y : NativePositionWords labels) (hY : mass (scaled Y) < ⊤)
      (hRowY : ∀ i, (∑' K, ‖row Y i K‖ₑ) ≤ C * price i (Y m i)) :
      Summable (fun i => ∑' K, row Y i K) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    refine ((ENNReal.tsum_le_tsum fun i => enorm_tsum_le_tsum_enorm.trans (hRowY i)).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hC hY
  rw [← (hSum U hMassU (fun i => (hRow i).1)).tsum_sub (hSum V hMassV (fun i => (hRow i).2.1))]
  refine enorm_tsum_le_tsum_enorm.trans ((ENNReal.tsum_le_tsum fun i => (hRow i).2.2).trans_eq ?_)
  rw [ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun i => by
    change price i (U m i - V m i) =
      nativeJetMass (T L) κ A R R (labels.directions m i) (scaled U i - scaled V i)
    simp only [price, scaled, smul_sub]

end TiltedIsing.Impl.Reference.Packet7R1
