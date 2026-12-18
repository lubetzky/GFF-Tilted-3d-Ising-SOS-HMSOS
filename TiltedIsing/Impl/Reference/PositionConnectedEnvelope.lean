-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusConnectedBudget
public import TiltedIsing.Impl.Reference.PositionPlaneConnectedBudget
import Mathlib.Tactic

/-! # A plane-mass envelope for the positive-order Wick comparison -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem mass_sub_le_bound {J : Type} {f : J → ℕ} {m : ℕ}
    (T κ ρ s : ℝ) [Fact (0 < s*T)] (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    {B C K : ℝ≥0∞}
    (hU : nativeJetFamilyMass f T κ ρ s s dirs U ≤ 32 * B * K)
    (hV : nativeJetFamilyMass f T κ ρ s s dirs V ≤ 32 * C * K) :
    nativeJetFamilyMass f T κ ρ s s dirs (U-V) ≤ 32 * (B+C) * K := by
  have hSum : nativeJetFamilyMass f T κ ρ s s dirs (U-V) ≤
      nativeJetFamilyMass f T κ ρ s s dirs U + nativeJetFamilyMass f T κ ρ s s dirs V := by
    unfold nativeJetFamilyMass
    rw [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro l
    unfold nativeJetMass
    rw [← mul_add, ← lintegral_add_measure]
    exact mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)
  have hFactor : 32 * B * K + 32 * C * K = 32 * (B+C) * K := by
    rw [← add_mul, ← mul_add]
  exact hSum.trans ((add_le_add hU hV).trans_eq hFactor)

/-- The torus comparison of trimmed Wick branches of a fixed plane tuple
has a period-independent bound, with the product of the same incoming
plane masses as in the connected series. -/
theorem selectedPositionConnectedTuple_differenceMass_le_planeEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D/2)*L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
        (_hr : 0 < r) (hm : m ≤ 1) (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) → (∀ i, Even (f i)) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m ≃ Σ i, Fin (src i))
          (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (V i).variation]
          (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ) (ρ A : ℝ),
        0 ≤ ρ → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V i).variation) < ⊤) →
        let trim (K : NativePositionRetainedSubset f β) := K.trim dirs hm
        let C := ENNReal.ofReal (nativePositionTorusTrimCost κ) +
          ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
        nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
          (T L) κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
          (fun l => l.1.trimmedCoefficient (nativePositionShellGeometryT D g j L)
            (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
            root dirs keepSource hm V inputScale orderFactor ζ l.2 -
            l.1.trimmedCoefficient (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
              root dirs keepSource hm V inputScale orderFactor ζ l.2) ≤
          (32 : ℝ≥0∞) * C * ‖orderFactor‖ₑ * ENNReal.ofReal θ ^ r *
          ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
            R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
            (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
              ∂((inputScale k ^ (f k/2)) • V k).variation) := by
  obtain ⟨θT, ΓT, κT, hθT, hΓT, hκT, hTorus⟩ :=
    selectedPositionTorusConnectedTuple_geometricMass_of_inputMass P
  obtain ⟨θP, ΓP, κP, hθP, hΓP, hκP, hPlane⟩ :=
    selectedPositionPlaneConnectedTuple_geometricMass_of_inputMass P
  refine ⟨max θT θP, max ΓT ΓP, min κT κP, hθT.trans_le (le_max_left _ _),
    hΓT.trans (le_max_left _ _), lt_min hκT hκP, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hCap r m f src β hr hm root dirs hDirs hEven hSlots keepSource
    V _ inputScale orderFactor ζ ρ A hρ hReserve hV trim C
  let F := fun l : NativePositionTrimFamilyLabel trim => l.1.degree
  let ds := fun l : NativePositionTrimFamilyLabel trim => (trim l.1).directions l.2
  let U (l : NativePositionTrimFamilyLabel trim) := l.1.trimmedCoefficient (nativePositionShellGeometryT D g j L)
    (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
    root dirs keepSource hm V inputScale orderFactor ζ l.2
  let B (l : NativePositionTrimFamilyLabel trim) := l.1.trimmedCoefficient (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
    root dirs keepSource hm V inputScale orderFactor ζ l.2
  let CT := ENNReal.ofReal (nativePositionTorusTrimCost κ)
  let CP := ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  let E := ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
    R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
    (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂((inputScale k ^ (f k/2)) • V k).variation)
  let K := ‖orderFactor‖ₑ * (ENNReal.ofReal (max θT θP))^r * E
  have reserve (Γ : ℝ) (hΓ : Γ ≤ max ΓT ΓP) :
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A := by
    refine le_trans ?_ hReserve
    gcongr
  let ET := ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
    R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x)
      ∂((inputScale k ^ (f k/2)) • V k).variation)
  have hT₀ : nativeJetFamilyMass F (T L) κ ρ (R/2) (R/2) ds U ≤
      32 * CT * ‖orderFactor‖ₑ * ENNReal.ofReal θT^r * ET :=
    hTorus i g j hz hL κ hκ (hCap.trans (min_le_left _ _)) β hr hm root dirs hDirs hEven
      keepSource V inputScale orderFactor ζ ρ A hρ (reserve ΓT (le_max_left _ _))
  have hP₀ : nativeJetPlaneFamilyMass F κ ρ (R/2) (R/2) ds B ≤
      32 * CP * ‖orderFactor‖ₑ * ENNReal.ofReal θP^r * E :=
    hPlane i g j hz κ hκ (hCap.trans (min_le_right _ _))
      β hr hm root dirs hDirs hSlots keepSource V inputScale orderFactor ζ ρ A hρ
      (reserve ΓP (le_max_right _ _)) hV
  have hProd : ET ≤ E := by
    apply Finset.prod_le_prod
    intro k _
    letI : Nonempty (Fin (f k) ⊕ Fin (src k)) := hSlots k
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_torusSteinerWeight_le_planar (R*T L) κ hκ.le (R • x))
  have combine {Q C' θ' : ℝ≥0∞} (hQ : Q ≤ E)
      (hθ' : θ' ≤ ENNReal.ofReal (max θT θP)) :
      32 * C' * ‖orderFactor‖ₑ * θ'^r * Q ≤ 32 * C' * K := by
    simp only [K, mul_assoc]
    gcongr
  have hU := hT₀.trans (combine hProd (ENNReal.ofReal_le_ofReal (le_max_left θT θP)))
  have hB₀ := nativeJetFamilyMassAt_le_plane F (fun l => ⟨.inl ⟨0, l.1.degree_pos⟩⟩)
    (T L) κ ρ (R/2) (R/2) hκ.le ds B
  rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R/2)*T L)] at hB₀
  have hB := hB₀.trans (hP₀.trans
    (combine le_rfl (ENNReal.ofReal_le_ofReal (le_max_right θT θP))))
  have h := mass_sub_le_bound (T L) κ ρ (R/2) ds U B hU hB
  change nativeJetFamilyMass F (T L) κ ρ (R/2) (R/2) ds (U-B) ≤
    32 * (CT + CP) * ‖orderFactor‖ₑ * ENNReal.ofReal (max θT θP)^r * E
  simpa only [K, mul_assoc] using h

end TiltedIsing.Impl.Reference.Packet7R1
