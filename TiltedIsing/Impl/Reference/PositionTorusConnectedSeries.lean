-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusConnectedBudget
public import TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # Summing the actual normalized connected torus rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Torus mass of one connected tuple of the graded shell. Subsets with
fewer than one contracted pair contribute zero at positive order. -/
@[expose] noncomputable def nativePositionTorusConnectedTupleMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U : NativePositionWords labels) {m : Fin 2} {r : ℕ} (p : NativePositionShellTuple I m r) :
    ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let T := (packet7InitialRadius D/2)*L
  let f (i : Fin (r+1)) := labels.degree _ (p i)
  let β (i : Fin (r+1)) := labels.colors _ (p i)
  let dirs (i : Fin (r+1)) := labels.directions _ (p i)
  let trim (K : NativePositionRetainedSubset f β) := K.trim dirs (nativePositionSourceDegree_le m)
  let d (a : Fin 2) := if a = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
  let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
  nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
    T κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
    (fun l => l.1.trimmedCoefficient (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
      0 dirs nativePositionTupleSource (nativePositionSourceDegree_le m)
      (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i)) factor ζ l.2)

/-- The actual normalized connected torus rows have a summable
order bound under the ordinary activity guard when the incoming
source mass is finite. The bound charges each signed coefficient
after its histories are summed and its Taylor branches are formed. -/
theorem selectedPositionTorusConnectedSeries_mass_of_activity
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
        ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
          (U : NativePositionWords labels) (hDirs : ∀ m l k, (labels.directions m l k).length ≤ 2)
          (m : Fin 2) (ρ A : ℝ), 0 ≤ ρ →
        let d (a : Fin 2) := if a = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
        let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
        ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        (∀ n l, (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l) ∂(U n l).variation) < ⊤) →
        let e (n : Fin 2) (l : I n) :=
          ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
            R^(ordinaryJetOrder (labels.directions n l) + n.val) / R^2) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
            ∂((d n ^ (labels.degree n l/2)) • U n l).variation
        ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 →
        (∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0,
          nativePositionTorusConnectedTupleMass labels D g j L κ ρ U (nativePositionRootedTuple h p)) ≤
          (64 : ℝ≥0∞) * ENNReal.ofReal
            (nativePositionTorusTrimCost κ) *
            ENNReal.ofReal θ * (∑' h, e m h) * (∑' l, e 0 l) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionTorusConnectedTuple_geometricMass_of_inputMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap I labels U hDirs m ρ A hρ d ζ hReserve hWin e hsmall
  let C := ENNReal.ofReal (nativePositionTorusTrimCost κ)
  let M (n : ℕ) (h : I m) (p : Fin (n+1) → I 0) :=
    nativePositionTorusConnectedTupleMass labels D g j L κ ρ U (nativePositionRootedTuple h p)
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
    let (l : Fin (r+1)) : Nonempty (Fin (f l) ⊕ Fin (src l)) :=
      ⟨.inl ⟨0, labels.positive _ (q l)⟩⟩
    have (l : Fin (r+1)) : IsFiniteMeasure (U _ (q l)).variation := by
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ.le _).trans_lt
        (hWin _ _)
    have hFactor : ‖factor‖ₑ ≤ 1 := by
      by_cases hm : m = 0
      · rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
        simp only [factor, hm, ite_true, norm_inv, Complex.norm_natCast]
        apply inv_le_one_of_one_le₀
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
      · simp [factor, hm]
    have hRow := hTuple i g j hz hL κ hκ hcap β (Nat.succ_pos n) (nativePositionSourceDegree_le m)
      0 dirs (fun l k => hDirs _ _ k) (fun l => labels.even _ (q l)) keep (fun l => U _ (q l))
      (fun l => d (nativePositionTupleSector m l)) factor ζ ρ A hρ hReserve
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
