-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneConnectedDifference
public import TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # All-order difference bound for ordinary plane connected rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Compare the signed, normalized connected branches of one ordinary
plane tuple at two inputs sharing the supplied ratios. -/
@[expose] noncomputable def nativePositionPlaneOrdinaryConnectedTupleDifferenceMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ)
    (U V : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r) :
    ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let dirs (l : Fin (r+1)) := labels.directions _ (p l)
  let trim (K : NativePositionRetainedSubset (fun l => labels.degree _ (p l))
      (fun l => labels.colors _ (p l))) := K.trim dirs (nativePositionSourceDegree_le 0)
  let row Y (l : NativePositionTrimFamilyLabel trim) :=
    l.1.trimmedCoefficient (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
      0 dirs nativePositionTupleSource (nativePositionSourceDegree_le 0)
      (fun l => Y _ (p l)) (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹
      (nativeDivisor D g (j+1)) l.2
  nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
    κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row U - row V)

/-- The entire positive-order ordinary connected variation is linear in
the incoming signed difference and in the ordinary activity. The latter
is measured on the pointwise maximum of the two incoming families. -/
theorem selectedPositionPlaneOrdinaryConnectedSeries_difference_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
          (U V : NativePositionWords labels) (ρ A : ℝ), 0 ≤ ρ →
        (∀ n l k, (labels.directions n l k).length ≤ 2) →
        ρ * Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        let spatial (n : Fin 2) (l : I n)
            (μ : VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
          ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂μ.variation
        (∀ n l, spatial n l (U n l) < ⊤) → (∀ n l, spatial n l (V n l) < ⊤) →
        let price (n : Fin 2) (l : I n)
            (μ : VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
          ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
            R^(ordinaryJetOrder (labels.directions n l) + n.val) / R^2) * spatial n l μ
        let e (l : I 0) := max (price 0 l (U 0 l)) (price 0 l (V 0 l))
        let Δ (l : I 0) := price 0 l (U 0 l - V 0 l)
        ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
        (∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
          nativePositionPlaneOrdinaryConnectedTupleDifferenceMass labels D g j κ ρ U V
            (nativePositionRootedTuple h p)) ≤
          320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
            ENNReal.ofReal θ * (∑' l, e l) * (∑' l, Δ l) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionPlaneConnectedTuple_difference_mass_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels U V ρ A hρ hDirs hReserve spatial hU hV price e Δ hsmall
  let C := ENNReal.ofReal (nativePositionPlaneTrimConstant κ)
  let M (n : ℕ) (h : I 0) (p : Fin (n+1) → I 0) :=
    nativePositionPlaneOrdinaryConnectedTupleDifferenceMass labels D g j κ ρ U V
      (nativePositionRootedTuple h p)
  have hFinite (Y : NativePositionWords labels) (hY : ∀ n l, spatial n l (Y n l) < ⊤)
      (n : Fin 2) (l : I n) : IsFiniteMeasure (Y n l).variation := by
    letI : Nonempty (Fin (labels.degree n l) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le _).trans_lt (hY n l)
  have hM (n : ℕ) (h : I 0) (p : Fin (n+1) → I 0) :
      M n h p ≤
        4 * (8*C * e h) * ENNReal.ofReal θ^(n+1) *
          (∑ t : Fin (n+1), ∏ k, if k = t then Δ (p k) else e (p k)) +
        4 * (8*C * Δ h) * ENNReal.ofReal θ^(n+1) * ∏ k, e (p k) := by
    let r := n+1
    let q : NativePositionShellTuple I 0 r := nativePositionRootedTuple h p
    let f (l : Fin (r+1)) := labels.degree _ (q l)
    let β (l : Fin (r+1)) := labels.colors _ (q l)
    let dirs (l : Fin (r+1)) := labels.directions _ (q l)
    let src (l : Fin (r+1)) := (nativePositionTupleSector 0 l).val
    let keep : Fin 0 ≃ Σ l, Fin (src l) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective 0 r)
    let factor : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    have (l : Fin (r+1)) : IsFiniteMeasure (U _ (q l)).variation := hFinite U hU _ _
    have (l : Fin (r+1)) : IsFiniteMeasure (V _ (q l)).variation := hFinite V hV _ _
    have hSlots (l : Fin (r+1)) : Nonempty (Fin (f l) ⊕ Fin (src l)) :=
      ⟨.inl ⟨0, labels.positive _ (q l)⟩⟩
    have hFactor : ‖factor‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      simp only [factor, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
    have hRow := hTuple i g j hz κ hκ hcap β (Nat.succ_pos n) (nativePositionSourceDegree_le 0)
      0 dirs (fun l k => hDirs _ _ k) hSlots keep (fun l => U _ (q l)) (fun l => V _ (q l))
      (fun _ => 1) factor (nativeDivisor D g (j+1)) ρ A hρ hReserve (fun l => hU _ _) (fun l => hV _ _)
    simp only [one_pow, one_smul] at hRow
    change M n h p ≤ 32 * C * ‖factor‖ₑ * ENNReal.ofReal θ^r *
      ∑ t, ∏ k, if k = t then price _ (q k) (U _ (q k) - V _ (q k))
        else max (price _ (q k) (U _ (q k))) (price _ (q k) (V _ (q k))) at hRow
    let δ : Fin (r+1) → ℝ≥0∞ := Fin.cons (Δ h) (fun k => Δ (p k))
    let ε : Fin (r+1) → ℝ≥0∞ := Fin.cons (e h) (fun k => e (p k))
    have hDelta (k : Fin (r+1)) : price _ (q k) (U _ (q k) - V _ (q k)) = δ k :=
      Fin.cases (motive := fun k => price _ (q k) (U _ (q k) - V _ (q k)) = δ k)
        rfl (fun _ => rfl) k
    have hE (k : Fin (r+1)) : max (price _ (q k) (U _ (q k))) (price _ (q k) (V _ (q k))) = ε k :=
      Fin.cases (motive := fun k => max (price _ (q k) (U _ (q k))) (price _ (q k) (V _ (q k))) = ε k)
        rfl (fun _ => rfl) k
    simp only [hDelta, hE] at hRow
    refine hRow.trans ?_
    calc
      _ ≤ 32 * C * 1 * ENNReal.ofReal θ^r * (∑ t : Fin (r+1), ∏ k, if k = t then δ k else ε k) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl) le_rfl
      _ = _ := by
        dsimp only [δ, ε, r]
        rw [nativeSquareRooted_telescope_split, mul_one, mul_add, show (32 : ℝ≥0∞) = 4 * 8 by norm_num]
        congr 1 <;> ac_rfl
  have h := (nativeSquareRootedConnected_mass_le_of_tupleRows e Δ e Δ
    (ENNReal.ofReal θ) (8*C) hsmall (fun _ _ _ => 0) M (fun _ _ _ => zero_le) hM).2
  refine h.trans_eq ?_
  change 8 * C * (32 * ENNReal.ofReal θ * (∑' l, e l) * (∑' l, Δ l) +
    8 * ENNReal.ofReal θ * (∑' l, e l) * (∑' l, Δ l)) = _
  rw [← add_mul, ← add_mul, ← add_mul, show (32 : ℝ≥0∞) + 8 = 40 by norm_num]
  calc
    _ = (8 * 40) * C * ENNReal.ofReal θ * (∑' l, e l) * (∑' l, Δ l) := by ac_rfl
    _ = _ := by rw [show (8 : ℝ≥0∞) * 40 = 320 by norm_num]

end TiltedIsing.Impl.Reference.Packet7R1
