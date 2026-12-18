-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthTrackOn
public import TiltedIsing.Impl.Reference.PlaneMarkedSuffixContraction
import TiltedIsing.Impl.Reference.PositionPlaneOrdinaryDifferenceStep
import Mathlib.Tactic

/-! # Propagation on a shared suffix of the aligned birth tracks -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The projected marked shell uses the same rows as the native plane shell
when its specified incoming ratio is the native ratio. -/
theorem nativePositionPlaneBirthTrackOn_marked_succ_of_ratio
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (χ : Bool) (t n : ℕ)
    (ord : ∀ j, NativePositionWords (L j).2) (z : ℕ → ℂ) (a : ℂ)
    (hz : z (t+n) = nativeStepRatio D g (t+n)) :
    nativePositionPlaneBirthTrackOn L D χ t ord z a (n+1) 1 =
      nativePositionShellRowsP (nativePositionPlaneBirthLabelsOn L χ t n).2
        nativePositionLocalWordLabels D g (t+n)
        (nativePositionPlaneBirthTrackOn L D χ t ord z a n) (fun _ _ => 0) 1 := by
  rw [nativePositionPlaneBirthTrackOn, hz]
  rfl

/-- Every relevant marked coefficient after a centered step is zero.
This holds for the prescribed ratio and ordinary words of a mixed prefix. -/
theorem nativePositionPlaneBirthTrackOn_marked_succ_eq_zero_of_relevant
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t n : ℕ)
    (ord : ∀ j, NativePositionWords (L j).2) (z : ℕ → ℂ) (a : ℂ)
    (l : (nativePositionPlaneBirthLabelsOn L χ t (n+1)).1 1)
    (hl : ¬ NativePositionIrrelevantLabel (nativePositionPlaneBirthLabelsOn L χ t (n+1)).2 1 l) :
    nativePositionPlaneBirthTrackOn L D χ t ord z a (n+1) 1 l = 0 := by
  let A := (nativePositionPlaneBirthLabelsOn L χ t n).2
  change NativePositionShellLabel A (C := NativePositionLocalLabel) 1 at l
  change ¬ NativePositionIrrelevantLabel (nativePositionShellWordLabels A
    nativePositionLocalWordLabels) 1 l at hl
  rw [nativePositionPlaneBirthTrackOn]
  cases l with
  | carry i b => exact (hl ((nativePositionCarryTrim A i).irrelevant b)).elim
  | wick r p K hK b =>
    exact (hl ((K.trim (fun i => A.directions _ (p i)) (nativePositionSourceDegree_le 1)).irrelevant b)).elim
  | contact c =>
    change VectorMeasure.dirac _ (0 : ℂ) = 0
    simp

/-- The two prescribed tracks can have different prefixes. From any
positive lag where they share the earlier native suffix, their signed
marked difference decays by the seven-eighths rate at each shell. -/
theorem selectedPositionPlaneBirthTrackOn_suffixMemory_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
        (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I) (χ : Bool) (t m v : ℕ),
      let D := packet7C3SelectedChart P i
      ∀ (U V : ∀ j, NativePositionWords (L j).2) (z z' : ℕ → ℂ) (a a' : ℂ),
      let X := nativePositionPlaneBirthTrackOn L D χ t U z a
      let Y := nativePositionPlaneBirthTrackOn L D χ t V z' a'
      let A := nativePositionPlaneBirthLabelsOn L χ t
      let R (k : ℕ) := ((2 : ℝ)^(t+k))⁻¹
      let M (k : ℕ) (q : Fin 2) :=
        nativeJetPlaneFamilyMass ((A k).2.degree q) κ ρ (R k) (R k) ((A k).2.directions q)
      0 < m →
      (∀ k, m ≤ k → k < m+v →
        ‖nativeStepRatio D g (t+k)‖ ≤ 1/201 ∧
        z (t+k) = nativeStepRatio D g (t+k) ∧ z' (t+k) = nativeStepRatio D g (t+k) ∧
        U (t+k) 0 = V (t+k) 0) →
      (∀ k, m ≤ k → k < m+v → ∀ q l p, ((A k).2.directions q l p).length ≤ 2) →
      (∀ k, m ≤ k → k < m+v → ∀ q, M k q (X k q) < ⊤ ∧ M k q (Y k q) < ⊤) →
      (∀ k, m ≤ k → k < m+v →
        ENNReal.ofReal θ * M k 0 (X k 0) ≤ 1/2 ∧
        64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ *
          M k 0 (X k 0) ≤ 1/100) →
      M (m+v) 1 (X (m+v) 1 - Y (m+v) 1) ≤
        (ENNReal.ofReal (decay (7/8)))^v * M m 1 (X m 1 - Y m 1) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ :=
    selectedPositionPlaneMarkedShell_contract_of_commonOrdinary P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g L χ t m v D U V z z' a a' X Y A R M hm
    hSchedule hDirs hMass hAct
  have hRadius (k : ℕ) : R (k+1) = R k / 2 := by
    simp only [R, ← Nat.add_assoc, pow_succ, mul_inv_rev]
    ring
  let Δ (k : ℕ) := M k 1 (X k 1 - Y k 1)
  have hNext (k : ℕ) (hkm : m ≤ k) (hkv : k < m+v) :
      Δ (k+1) ≤ ENNReal.ofReal (decay (7/8)) * Δ k := by
    obtain ⟨hz, hX, hY, hUV⟩ := hSchedule k hkm hkv
    have hRel (l : (A k).1 1) (hl : ¬ NativePositionIrrelevantLabel (A k).2 1 l) :
        X k 1 l = Y k 1 l := by
      cases k with
      | zero => omega
      | succ k =>
        exact (nativePositionPlaneBirthTrackOn_marked_succ_eq_zero_of_relevant L D χ t k U z a l hl).trans
          (nativePositionPlaneBirthTrackOn_marked_succ_eq_zero_of_relevant L D χ t k V z' a' l hl).symm
    have hCommon : X k 0 = Y k 0 := by
      cases k <;> exact hUV
    have h := hStep κ ρ hκ hcap hρ hGram hUnary i g (t+k) hz (A k).2 nativePositionLocalWordLabels
      (X k) (Y k) (fun _ _ => 0) (hDirs k hkm hkv) (fun q => (hMass k hkm hkv q).1)
      (fun q => (hMass k hkm hkv q).2) hCommon hRel (hAct k hkm hkv).1 (hAct k hkm hkv).2
    dsimp only [Δ, M, X, Y]
    rw [hRadius, nativePositionPlaneBirthTrackOn_marked_succ_of_ratio L D g χ t k U z a hX,
      nativePositionPlaneBirthTrackOn_marked_succ_of_ratio L D g χ t k V z' a' hY]
    exact h
  have hBound (q : ℕ) (hq : q ≤ v) : Δ (m+q) ≤ ENNReal.ofReal (decay (7/8))^q * Δ m := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← Nat.add_assoc, pow_succ, mul_comm (_ ^ q), mul_assoc]
      exact (hNext (m+q) (by omega) (by omega)).trans (mul_le_mul' le_rfl (ih (by omega)))
  exact hBound v le_rfl

/-- At positive lag the two actual birth recursions have zero relevant
marked words. A common native ratio therefore propagates their marked
difference with a forcing term from the two ordinary words. -/
theorem selectedPositionPlaneBirthTrackOn_forcedSuffixStep_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
        (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I) (χ : Bool) (t k : ℕ),
      let D := packet7C3SelectedChart P i
      ∀ (U V : ∀ j, NativePositionWords (L j).2) (z z' : ℕ → ℂ) (a a' : ℂ),
      let X := nativePositionPlaneBirthTrackOn L D χ t U z a
      let Y := nativePositionPlaneBirthTrackOn L D χ t V z' a'
      let A := nativePositionPlaneBirthLabelsOn L χ t
      let R (n : ℕ) := ((2 : ℝ)^(t+n))⁻¹
      let M (n : ℕ) (q : Fin 2)
          (Z : ∀ l : (A n).1 q, VectorMeasure
            ((Fin ((A n).2.degree q l) ⊕ Fin q.val) → ℝ × ℝ) ℂ) :=
        nativeJetPlaneFamilyMass ((A n).2.degree q) κ ρ (R n) (R n) ((A n).2.directions q) Z
      0 < k → ‖nativeStepRatio D g (t+k)‖ ≤ 1/201 →
      z (t+k) = nativeStepRatio D g (t+k) → z' (t+k) = nativeStepRatio D g (t+k) →
      (∀ q l p, ((A k).2.directions q l p).length ≤ 2) →
      (∀ q, M k q (X k q) < ⊤ ∧ M k q (Y k q) < ⊤) →
      let E (q : Fin 2) := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ (R k) ((A k).2.directions q l) (X k q l))
        (nativePositionPlaneLabelMass κ ρ (R k) ((A k).2.directions q l) (Y k q l))
      let T := ENNReal.ofReal (nativePositionPlaneTrimConstant κ)
      ENNReal.ofReal θ * E 0 ≤ 1/2 →
      64 * T * ENNReal.ofReal θ * E 0 ≤ 1/100 →
      M (k+1) 1 (X (k+1) 1 - Y (k+1) 1) ≤
        ENNReal.ofReal (decay (7/8)) * M k 1 (X k 1 - Y k 1) +
          256 * T * ENNReal.ofReal θ * E 1 * M k 0 (X k 0 - Y k 0) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneMarkedShell_forcedDecay_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g L χ t k D U V z z' a a' X Y A R M
    hk hz hX hY hDirs hMass E T hAct hConnected
  have hRel (l : (A k).1 1) (hl : ¬ NativePositionIrrelevantLabel (A k).2 1 l) :
      X k 1 l = Y k 1 l := by
    cases k with
    | zero => omega
    | succ n =>
      exact (nativePositionPlaneBirthTrackOn_marked_succ_eq_zero_of_relevant L D χ t n U z a l hl).trans
        (nativePositionPlaneBirthTrackOn_marked_succ_eq_zero_of_relevant L D χ t n V z' a' l hl).symm
  have h := hStep κ ρ hκ hcap hρ hGram hUnary i g (t+k) hz (A k).2 nativePositionLocalWordLabels
    (X k) (Y k) (fun _ _ => 0) hDirs (fun q => (hMass q).1) (fun q => (hMass q).2) hRel hAct hConnected
  have hRadius : R (k+1) = R k / 2 := by
    simp only [R, ← Nat.add_assoc, pow_succ, mul_inv_rev]
    ring
  dsimp only [M, X, Y]
  rw [hRadius, nativePositionPlaneBirthTrackOn_marked_succ_of_ratio L D g χ t k U z a hX,
    nativePositionPlaneBirthTrackOn_marked_succ_of_ratio L D g χ t k V z' a' hY]
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
