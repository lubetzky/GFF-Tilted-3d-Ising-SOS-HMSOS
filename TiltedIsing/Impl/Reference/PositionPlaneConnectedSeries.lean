-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneConnectedBudget
public import TiltedIsing.Impl.Reference.PositionShellInstances
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # The guarded connected plane series with a distinguished root -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem nativePositionTupleSource_bijective (m : Fin 2) (r : ℕ) :
    Function.Bijective (nativePositionTupleSource (m := m) (r := r)) := by
  constructor
  · intro a b h
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨i, a⟩
    refine Fin.cases (motive := fun i => ∀ a : Fin (nativePositionTupleSector m i).val,
      ∃ b, nativePositionTupleSource b = ⟨i, a⟩) ?_ ?_ i a
    · intro a
      change Fin m.val at a
      exact ⟨a, rfl⟩
    · intro l a
      change Fin 0 at a
      exact Fin.elim0 a

/-- Assemble an ordered tuple from the distinguished root and its ordinary slots. -/
@[expose] def nativePositionRootedTuple {I : Fin 2 → Type*} {m : Fin 2} {r : ℕ}
    (head : I m) (tail : Fin r → I 0) : NativePositionShellTuple I m r :=
  Fin.cases (motive := fun i => I (nativePositionTupleSector m i)) head tail

/-- Plane mass of one connected tuple of the graded shell. Subsets with
fewer than one contracted pair contribute zero at positive order. -/
@[expose] noncomputable def nativePositionPlaneConnectedTupleMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ)
    (U : NativePositionWords labels) {m : Fin 2} {r : ℕ} (p : NativePositionShellTuple I m r) :
    ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let f (i : Fin (r+1)) := labels.degree _ (p i)
  let β (i : Fin (r+1)) := labels.colors _ (p i)
  let dirs (i : Fin (r+1)) := labels.directions _ (p i)
  let trim (K : NativePositionRetainedSubset f β) := K.trim dirs (nativePositionSourceDegree_le m)
  let d (a : Fin 2) := if a = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let ζ := if m = 0 then (packet7C3NativeOrdinaryHistory D g).normalization j else (1 : ℂ)
  let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
  nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
    κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
    (fun l => l.1.trimmedCoefficient (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
      0 dirs nativePositionTupleSource (nativePositionSourceDegree_le m)
      (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i)) factor ζ l.2)

/-- The actual normalized connected plane rows have a summable
order bound under the ordinary activity guard when the incoming
source mass is finite. The bound charges each signed coefficient
after its histories are summed and its Taylor branches are formed. -/
theorem selectedPositionPlaneConnectedSeries_mass_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
          (U : NativePositionWords labels) (hDirs : ∀ m l k, (labels.directions m l k).length ≤ 2)
          (m : Fin 2) (ρ A : ℝ), 0 ≤ ρ →
        let d (a : Fin 2) := if a = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
        let ζ := if m = 0 then (packet7C3NativeOrdinaryHistory D g).normalization j else (1 : ℂ)
        ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        (∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U n l).variation) < ⊤) →
        let e (n : Fin 2) (l : I n) :=
          ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
            R^(ordinaryJetOrder (labels.directions n l) + n.val) / R^2) *
          ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
            ∂((d n ^ (labels.degree n l/2)) • U n l).variation
        ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 →
        (∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0,
          nativePositionPlaneConnectedTupleMass labels D g j κ ρ U (nativePositionRootedTuple h p)) ≤
          (64 : ℝ≥0∞) * ENNReal.ofReal
            (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2) *
            ENNReal.ofReal θ * (∑' h, e m h) * (∑' l, e 0 l) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionPlaneConnectedTuple_geometricMass_of_inputMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels U hDirs m ρ A hρ d ζ hReserve hWin e hsmall
  let C := ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  let M (n : ℕ) (h : I m) (p : Fin (n+1) → I 0) :=
    nativePositionPlaneConnectedTupleMass labels D g j κ ρ U (nativePositionRootedTuple h p)
  have hM (n : ℕ) (h : I m) (p : Fin (n+1) → I 0) :
      M n h p ≤ 4 * (8*C * e m h) * ENNReal.ofReal θ^(n+1) * ∏ k, e 0 (p k) := by
    let r := n+1
    let q : NativePositionShellTuple I m r := nativePositionRootedTuple h p
    let f (l : Fin (r+1)) := labels.degree _ (q l)
    let β (l : Fin (r+1)) := labels.colors _ (q l)
    let dirs (l : Fin (r+1)) := labels.directions _ (q l)
    let src (l : Fin (r+1)) := (nativePositionTupleSector m l).val
    let keep : Fin m.val ≃ Σ l, Fin (src l) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective m r)
    let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
    have hSlots (l : Fin (r+1)) : Nonempty (Fin (f l) ⊕ Fin (src l)) :=
      ⟨.inl ⟨0, labels.positive _ (q l)⟩⟩
    have hFactor : ‖factor‖ₑ ≤ 1 := by
      by_cases hm : m = 0
      · rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
        simp only [factor, hm, ite_true, norm_inv, Complex.norm_natCast]
        apply inv_le_one_of_one_le₀
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
      · simp [factor, hm]
    have hRow := hTuple i g j hz κ hκ hcap β (Nat.succ_pos n) (nativePositionSourceDegree_le m)
      0 dirs (fun l k => hDirs _ _ k) hSlots keep (fun l => U _ (q l))
      (fun l => d (nativePositionTupleSector m l)) factor ζ ρ A hρ hReserve (fun l => hWin _ _)
    change M n h p ≤ (32 : ℝ≥0∞) * C * ‖factor‖ₑ * ENNReal.ofReal θ^r *
      ∏ l, e (nativePositionTupleSector m l) (q l) at hRow
    refine hRow.trans ?_
    rw [Fin.prod_univ_succ]
    change (32 : ℝ≥0∞) * C * ‖factor‖ₑ * ENNReal.ofReal θ^r * (e m h * ∏ k, e 0 (p k)) ≤ _
    calc
      _ ≤ 32 * C * 1 * ENNReal.ofReal θ^r * (e m h * ∏ k, e 0 (p k)) := by gcongr
      _ = _ := by rw [mul_one, show (32 : ℝ≥0∞) = 4 * 8 by norm_num]; ac_rfl
  have hTotal := (nativeSquareRootedConnected_mass_le_of_tupleRows
    (e 0) (fun _ => 0) (e m) (fun _ => 0) (ENNReal.ofReal θ) (8*C)
    hsmall M (fun _ _ _ => 0) hM (fun _ _ _ => zero_le)).1
  refine hTotal.trans_eq ?_
  rw [show (64 : ℝ≥0∞) = 8 * 8 by norm_num]
  change 8 * C * (8 * ENNReal.ofReal θ * (∑' h, e m h) * ∑' l, e 0 l) =
    (8*8) * C * ENNReal.ofReal θ * (∑' h, e m h) * (∑' l, e 0 l)
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
