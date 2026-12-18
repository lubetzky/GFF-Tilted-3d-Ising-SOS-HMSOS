-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellContactMass
import TiltedIsing.Impl.Reference.PositionCarryContactVariation
import Mathlib.Tactic

/-! # The contact part of the fixed-depth torus shell estimate -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The actual torus contact block satisfies a triangular difference bound
in the effective incoming weights. The common kinetic term cancels before
pricing the outgoing contact atoms. -/
theorem selectedPositionTorusShellContactMass_difference_le_of_activity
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
        (U V : NativePositionWords labels) (kinetic : ∀ n, NativePositionLocalLabel n → ℂ)
        (ρ a A : ℝ), 0 < a → 0 < A → a + A/4 ≤ A →
      Γ ≤ (A/4)^2 → a + 4 * Real.sqrt Γ ≤ A →
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      let spatial (n : Fin 2) (i : I n)
          (Y : VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂Y.variation
      (∀ n i, spatial n i (U n i) < ⊤) → (∀ n i, spatial n i (V n i) < ⊤) →
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let price (n : Fin 2) (i : I n)
          (Y : VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        nativeJetMass (T L) κ A R R (labels.directions n i) (d n ^ (labels.degree n i/2) • Y)
      let E (n : Fin 2) := ∑' i, max (price n i (U n i)) (price n i (V n i))
      let Δ (n : Fin 2) := ∑' i, price n i (U n i - V n i)
      (∀ n, E n < ⊤) → ENNReal.ofReal θ * E 0 ≤ 1/2 →
      ∀ m : Fin 2,
      let ζ := if m = 0 then nativeDivisor D g (j+1) else 1
      let charge (x : ℝ) :=
        (max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
          ENNReal.ofReal ((min ((x * Real.sqrt R)^2) ((x * Real.sqrt R)^4) * min 1 R)⁻¹)) *
            ENNReal.ofReal (R^2/R^m.val)
      let contact (Y : NativePositionWords labels) (n : Fin 2) (l : NativePositionLocalLabel n) :=
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
          (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
          (nativeDivisor D g j) (nativeDivisor D g (j+1)) Y n l - kinetic n l
      nativeJetFamilyMass (nativePositionLocalWordLabels.degree m) (T L) κ ρ (R/2) (R/2)
        (nativePositionLocalWordLabels.directions m)
        (nativePositionContactAtoms nativePositionLocalWordLabels (contact U) m -
          nativePositionContactAtoms nativePositionLocalWordLabels (contact V) m) ≤
        ENNReal.ofReal (∑ l : NativePositionLocalLabel m,
          nativeJetContactWeight m.val ρ (R/2) (nativePositionLocalWordLabels.directions m l)) *
          (charge A * Δ m + charge a * ENNReal.ofReal (16*Γ/A^2) * Δ m +
            charge a * (32 * ENNReal.ofReal θ * E m * Δ 0 + 8 * ENNReal.ofReal θ * E 0 * Δ m)) := by
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := selectedPositionTorusUnaryContacts_difference_enorm_le_of_inputMass P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConnected⟩ :=
    selectedPositionTorusConnectedTaylorContacts_difference_enorm_le_of_activity P
  refine ⟨θ, max Γu Γc, min κu κc, hθ, hΓu.trans (le_max_left _ _), lt_min hκu hκc, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap I labels U V kinetic ρ a A ha hA hUnaryReserve
    hGram hConnectedReserve hDirs spatial hU hV d price E Δ hE hSmall m ζ charge contact
  have hR : 0 < R := by dsimp [R]; positivity
  let scaled (Y : NativePositionWords labels) (l : I m) := d m ^ (labels.degree m l/2) • Y m l
  let mass (Y : ∀ l : I m, VectorMeasure ((Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
    nativeJetFamilyMass (labels.degree m) (T L) κ A R R (labels.directions m) Y
  have hMassU : mass (scaled U) < ⊤ :=
    (ENNReal.tsum_le_tsum fun l => le_max_left (price m l (U m l)) (price m l (V m l))).trans_lt (hE m)
  have hMassV : mass (scaled V) < ⊤ :=
    (ENNReal.tsum_le_tsum fun l => le_max_right (price m l (U m l)) (price m l (V m l))).trans_lt (hE m)
  have hMassDiff : mass (scaled U - scaled V) = Δ m := by
    apply tsum_congr
    intro l
    change nativeJetMass (T L) κ A R R (labels.directions m l) (scaled U l - scaled V l) =
      price m l (U m l - V m l)
    rw [show scaled U l - scaled V l = d m ^ (labels.degree m l/2) • (U m l - V m l) by
      exact (smul_sub _ _ _).symm]
  have hConn := hConnected i g j hz hL κ hκ (hcap.trans (min_le_right _ _)) labels U V hDirs m
  have hConnReserve : a + 4 * Real.sqrt Γc ≤ A :=
    (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_max_right Γu Γc)) (by norm_num : (0 : ℝ) ≤ 4))).trans hConnectedReserve
  have hConn' (l : NativePositionLocalLabel m) :=
    hConn l a A ha hConnReserve hU hV hSmall (hE 0) (hE m)
  apply nativePositionShellContactMass_le_of_componentBounds labels D g j L κ ρ m U V kinetic
    (charge A * Δ m) (charge a * ENNReal.ofReal (16 * max Γu Γc / A^2) * Δ m)
    (charge a * (32 * ENNReal.ofReal θ * E m * Δ 0 + 8 * ENNReal.ofReal θ * E 0 * Δ m))
  · intro l
    exact (hConn' l).1
  · intro l
    exact (hConn' l).2.1
  · intro l
    have hc := (nativePositionCarryContacts_difference_enorm_le_of_inputMass labels m (T L) κ
      R A hR hκ hA (d m) ζ U V l hMassU hMassV).2.2
    rw [← hMassDiff]
    exact hc
  · intro l
    have hu := hUnary i g j hz hL κ hκ (hcap.trans (min_le_left _ _)) labels m U V a A ha hA
      hUnaryReserve ((le_max_left _ _).trans hGram) (hDirs m) (hU m) (hV m) hMassU hMassV l
    let c := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
      ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
    let w := ENNReal.ofReal (R^2/R^m.val)
    change _ ≤ (c * ENNReal.ofReal (16*Γu/A^2) * w) * mass (scaled U - scaled V) at hu
    rw [← hMassDiff]
    refine hu.trans ?_
    have hConst : ENNReal.ofReal (16*Γu/A^2) ≤ ENNReal.ofReal (16*max Γu Γc/A^2) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) (sq_nonneg _))
    refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_rfl hConst) le_rfl)
    change (c * ENNReal.ofReal (16*Γu/A^2) * w) * mass (scaled U - scaled V) ≤
      (c * w) * ENNReal.ofReal (16*Γu/A^2) * mass (scaled U - scaled V)
    exact le_of_eq (by ac_rfl)
  · intro l
    exact (hConn' l).2.2

end TiltedIsing.Impl.Reference.Packet7R1
