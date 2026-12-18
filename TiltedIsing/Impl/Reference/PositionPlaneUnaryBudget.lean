-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import TiltedIsing.Impl.Reference.PositionPlaneSubsetEngineering
import TiltedIsing.Impl.Reference.LabelledUnaryReserve
import Mathlib.Tactic

/-! # The proper unary plane budget on the shared Wick labels -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The properly contracted retained subsets of one incoming position word. -/
abbrev NativePositionProperUnarySubset {f : ℕ} (β : Fin f → Bool × Bool) :=
  {K : NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β) // 0 < K.pairs}

private theorem planeUnary_degree {f : ℕ} {β : Fin f → Bool × Bool}
    (K : NativePositionProperUnarySubset β) : K.val.degree = (K.val.slots 0).card := by
  rw [K.val.degree_eq, Fin.sum_univ_one]

private theorem planeUnary_pairs {f : ℕ} {β : Fin f → Bool × Bool}
    (K : NativePositionProperUnarySubset β) : (f - (K.val.slots 0).card)/2 = K.val.pairs := by
  let p := Classical.choice (centeredProjected_placement_exists K.val.slots)
  rw [← Fin.sum_univ_one (fun i => f - (K.val.slots i).card), ← p.property.2,
    referenceUV_torusPlaced_sum_capacity (fun _ => β) p.val K.val.balanced]
  change (2*K.val.pairs)/2 = K.val.pairs
  omega

private theorem planeUnary_slots_injective {f : ℕ} {β : Fin f → Bool × Bool} :
    Function.Injective (fun K : NativePositionProperUnarySubset β => K.val.slots 0) := by
  rintro ⟨⟨K, _, _, _⟩, _⟩ ⟨⟨K', _, _, _⟩, _⟩ h
  change K 0 = K' 0 at h
  have heq : K = K' := by
    funext i
    change Fin 1 at i
    exact Subsingleton.elim i 0 ▸ h
  subst K'
  rfl

private theorem planeUnary_reserve {f : ℕ} {β : Fin f → Bool × Bool} (hf : Even f)
    (a ρ Γ : ℝ) (hρ : 0 < ρ) (ha : 0 ≤ a) (hΓ : 0 ≤ Γ)
    (hReserve : a + ρ/4 ≤ ρ) (hGram : Γ ≤ (ρ/4)^2) :
    (∑' K : NativePositionProperUnarySubset β,
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f-(K.val.slots l).card)) : ℝ≥0∞) *
        ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs)) ≤ ENNReal.ofReal ((16*Γ/ρ^2)*ρ^f) := by
  classical
  let S := {K : Finset (Fin f) // K.card < f ∧ Even K.card}
  let keep (K : NativePositionProperUnarySubset β) : S :=
    ⟨K.val.slots 0, by
      have h := planeUnary_pairs K
      have hp := K.property
      omega, planeUnary_degree K ▸ K.val.degree_even⟩
  have hinj : Function.Injective keep := fun _ _ h =>
    planeUnary_slots_injective (congrArg Subtype.val h)
  let : Fintype (NativePositionProperUnarySubset β) := Fintype.ofInjective keep hinj
  let cost (K : S) := ENNReal.ofReal (a^K.val.card) *
    ((Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => f-K.val.card)) : ℝ≥0∞) *
      ENNReal.ofReal (Γ^((f-K.val.card)/2)))
  rw [tsum_fintype]
  calc
    _ = ∑ K : NativePositionProperUnarySubset β, cost (keep K) := by
      apply Finset.sum_congr rfl
      intro K _
      have hs : (fun l : Fin 1 => f-(K.val.slots l).card) = fun _ => f-(K.val.slots 0).card := by
        funext i
        rw [Subsingleton.elim i 0]
      dsimp only [cost, keep]
      rw [planeUnary_degree K, ← planeUnary_pairs K, hs, ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    _ ≤ ∑ K : S, cost K := Finset.sum_le_sum_of_injOn keep
      (fun _ _ _ _ h => hinj h) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => zero_le)
    _ ≤ _ := labelledUnary_contractedSubsetReserve f hf a ρ Γ hρ ha hΓ hReserve hGram

/-- The shared plane unary coefficients, in incoming engineering units,
gain the degree reserve for at least one contracted pair. Field
normalization and the Taylor trim can then be applied to the same
measures. -/
theorem selectedPositionPlaneProperUnary_engineeringMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {f m : ℕ} (hf : Even f) (hpos : 0 < f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        (inputScale : ℂ) (a ρ : ℝ), 0 ≤ a → 0 < ρ → a + ρ/4 ≤ ρ → Γ ≤ (ρ/4)^2 →
      let Win := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂U.variation
      Win < ⊤ →
      let ν (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient (nativePositionShellGeometryP D g j) 0 (fun _ => dirs)
          (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => inputScale) 1
      (∀ K, IsFiniteMeasure (ν K).variation) ∧
      (∑' K : NativePositionProperUnarySubset β,
        ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
            R^(ordinaryJetOrder (K.val.directions (fun _ => dirs)))) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν K).variation) ≤
        Win * ‖inputScale^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
          ENNReal.ofReal ((16*Γ/ρ^2)*ρ^f) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, H⟩ := selectedPositionPlaneRetainedSubset_engineeringMass_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap f m hf hpos β dirs hDirs U inputScale a ρ ha hρ hReserve hGram Win hWin ν
  let slots : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, hpos⟩⟩
  let E := Win * ‖inputScale^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))
  let cost (K : NativePositionProperUnarySubset β) :=
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f-(K.val.slots l).card)) : ℝ≥0∞) *
        ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs)
  have hK (K : NativePositionProperUnarySubset β) := H i g j hz κ hκ hcap K.val 0
    (fun _ => dirs) (fun _ => hDirs) (fun _ => slots)
    (fun (l : Fin m) => ⟨0,l⟩) (fun _ => U) (fun _ => inputScale) 1 a ha (fun _ => hWin)
  refine ⟨fun K => (hK K).1, ?_⟩
  calc
    _ ≤ ∑' K, E * cost K := by
      apply ENNReal.tsum_le_tsum
      intro K
      refine (hK K).2.trans_eq ?_
      let Tree := (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun l => f-(K.val.slots l).card)) : ℝ≥0∞)
      change (∏ _ : Fin 1, Win) *
        (‖(1 : ℂ) * ((Nat.factorial 0 : ℕ) : ℂ)⁻¹ * ∏ _ : Fin 1, inputScale^(f/2)‖ₑ *
          ENNReal.ofReal ((Real.sqrt R)^(∑ _ : Fin 1, f) *
            R^(∑ _ : Fin 1, ordinaryJetOrder dirs) / R^(2*0 : ℕ))) *
        (Tree * ENNReal.ofReal (a^K.val.degree * B^0 * Γ^(K.val.pairs-0))) = E * cost K
      simp only [Fin.prod_univ_one, Fin.sum_univ_one, Nat.factorial_zero, Nat.cast_one,
        inv_one, one_mul, pow_zero, Nat.mul_zero, div_one, Nat.sub_zero, mul_one]
      change Win * (‖inputScale^(f/2)‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))) *
        (Tree * ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs)) =
        (Win * ‖inputScale^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))) *
        (Tree * ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs))
      ac_rfl
    _ = E * ∑' K, cost K := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl (planeUnary_reserve hf a ρ Γ hρ ha
      (zero_le_one.trans hΓ) hReserve hGram)

/-- The normalized proper unary plane rows pay the degree reserve and
the common trim constant at the output degree weight. The effective
incoming weight `A` can absorb the marked field conversion. -/
theorem selectedPositionPlaneProperUnary_trimmedMass_at_degreeReserve_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {f m : ℕ}, Even f → 0 < f → ∀ hm : m ≤ 1,
      ∀ (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)),
        (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        (d ζ : ℂ) (ρ A : ℝ), 0 ≤ ρ → 0 < A →
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂U.variation) < ⊤ →
      let trim (K : NativePositionProperUnarySubset β) := K.val.trim (fun _ => dirs) hm
      nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
        (fun l => l.1.val.trimmedCoefficient (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP 0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm
          (fun _ => U) (fun _ => d) 1 ζ l.2) ≤
        ENNReal.ofReal (512*Γ/A^2 * (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
        (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂((d^(f/2)) • U).variation) := by
  obtain ⟨Γ, κ₀, hΓ, hκ₀, H⟩ := selectedPositionPlaneProperUnary_engineeringMass_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap f m hf hpos hm β dirs hDirs U d ζ ρ A hρ hA hReserve hGram hWin trim
  let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
  let ν (K : NativePositionProperUnarySubset β) :=
    K.val.coefficient (nativePositionShellGeometryP D g j) 0 (fun _ => dirs)
      (fun (l : Fin m) => ⟨0,l⟩) (fun _ => U) (fun _ => d) 1
  have ha : 0 ≤ a := mul_nonneg hρ (Real.sqrt_nonneg _)
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨hFinite, hBound⟩ := H i g j hz κ hκ.le hcap hf hpos β dirs hDirs U d a A ha hA
    hReserve hGram hWin
  refine (nativePositionTrimFamily_plane_mass_le trim (fun K => K.val.degree_pos) κ ρ R
    hκ hρ hR ζ ν hFinite).trans ?_
  refine (mul_le_mul' le_rfl
    (planePretrim_family_mass_le _ (fun K => K.val.degree_even) _ κ ρ R hρ hR ζ⁻¹ ν)).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hBound)).trans_eq ?_
  let C := 1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2
  let W := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂U.variation
  let Pwr := (Real.sqrt R)^f * R^(ordinaryJetOrder dirs)
  have hPwr : 0 ≤ Pwr := by dsimp only [Pwr]; positivity
  have hC : 0 ≤ C := by
    dsimp [C, nativePositionPlaneTrimCost]
    positivity
  have hConst :
      8 * ENNReal.ofReal C * (ENNReal.ofReal (4/R^2 * R^m) *
        ENNReal.ofReal Pwr * ENNReal.ofReal ((16*Γ/A^2)*A^f)) =
        ENNReal.ofReal (512*Γ/A^2*C) *
          ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4/R^2 * R^m),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4/R^2 * R^m) * Pwr),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8*C),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 512*Γ/A^2*C)]
    congr 1
    dsimp only [Pwr]
    rw [pow_add]
    ring
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm]
  calc
    _ = (8 * ENNReal.ofReal C * (ENNReal.ofReal (4/R^2 * R^m) *
        ENNReal.ofReal Pwr * ENNReal.ofReal ((16*Γ/A^2)*A^f))) * (‖d^(f/2)‖ₑ * W) := by
      change 8 * ENNReal.ofReal C * (ENNReal.ofReal (4/R^2 * R^m) *
        (W * ‖d^(f/2)‖ₑ * ENNReal.ofReal Pwr * ENNReal.ofReal ((16*Γ/A^2)*A^f))) = _
      ac_rfl
    _ = _ := by rw [hConst, mul_assoc]

/-- The normalized proper unary plane rows pay the degree reserve and
the common trim constant, on the same signed position labels. -/
theorem selectedPositionPlaneProperUnary_trimmedMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {f m : ℕ}, Even f → 0 < f → ∀ hm : m ≤ 1,
      ∀ (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)),
        (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        (d ζ : ℂ) (ρ : ℝ), 0 < ρ →
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + ρ/4 ≤ ρ → Γ ≤ (ρ/4)^2 →
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂U.variation) < ⊤ →
      let trim (K : NativePositionProperUnarySubset β) := K.val.trim (fun _ => dirs) hm
      nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
        (fun l => l.1.val.trimmedCoefficient (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP 0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm
          (fun _ => U) (fun _ => d) 1 ζ l.2) ≤
        ENNReal.ofReal (512*Γ/ρ^2 * (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
        (ENNReal.ofReal (ρ^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂((d^(f/2)) • U).variation) := by
  obtain ⟨Γ, κ₀, hΓ, hκ₀, h⟩ :=
    selectedPositionPlaneProperUnary_trimmedMass_at_degreeReserve_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap f m hf hpos hm β dirs hDirs U d ζ ρ hρ hReserve hGram hWin
  exact h i g j hz κ hκ hcap hf hpos hm β dirs hDirs U d ζ ρ ρ hρ.le hρ hReserve hGram hWin

end TiltedIsing.Impl.Reference.Packet7R1
