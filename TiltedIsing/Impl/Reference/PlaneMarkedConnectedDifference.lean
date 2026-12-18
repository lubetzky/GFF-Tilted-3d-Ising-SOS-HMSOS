-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneConnectedDifference
public import TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
public import TiltedIsing.Impl.Reference.PositionPlaneShellDifference
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # All-order difference bound for one-source plane connected rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Compare the signed, normalized connected branches of one rooted marked
plane tuple at two inputs sharing the supplied ratios. -/
@[expose] noncomputable def nativePositionPlaneMarkedConnectedTupleDifferenceMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ)
    (U V : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 1 r) :
    ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let dirs (l : Fin (r+1)) := labels.directions _ (p l)
  let trim (K : NativePositionRetainedSubset (fun l => labels.degree _ (p l))
      (fun l => labels.colors _ (p l))) := K.trim dirs (nativePositionSourceDegree_le 1)
  let row Y (l : NativePositionTrimFamilyLabel trim) :=
    l.1.trimmedCoefficient (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
      0 dirs nativePositionTupleSource (nativePositionSourceDegree_le 1)
      (fun l => Y _ (p l))
      (fun l => if nativePositionTupleSector 1 l = 0 then 1 else (nativeDivisor D g j)⁻¹)
      1 1 l.2
  nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
    κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row U - row V)

/-- The signed positive-order variation with a marked root charges a
change of an ordinary slot to the input root mass and a change of the
root to the ordinary activity. The base prices use the pointwise
maximum over the two incoming words. -/
theorem selectedPositionPlaneMarkedConnectedSeries_difference_mass_le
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
        ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A →
        let spatial (n : Fin 2) (l : I n)
            (μ : VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
          ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂μ.variation
        (∀ n l, spatial n l (U n l) < ⊤) → (∀ n l, spatial n l (V n l) < ⊤) →
        let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
        let price (n : Fin 2) (l : I n)
            (μ : VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
          ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
            R^(ordinaryJetOrder (labels.directions n l) + n.val) / R^2) * spatial n l (d n ^ (labels.degree n l/2) • μ)
        let e (l : I 0) := max (price 0 l (U 0 l)) (price 0 l (V 0 l))
        let Δ (l : I 0) := price 0 l (U 0 l - V 0 l)
        let b (h : I 1) := max (price 1 h (U 1 h)) (price 1 h (V 1 h))
        let Δb (h : I 1) := price 1 h (U 1 h - V 1 h)
        ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
        (∑' n : ℕ, ∑' h : I 1, ∑' p : Fin (n+1) → I 0,
          nativePositionPlaneMarkedConnectedTupleDifferenceMass labels D g j κ ρ U V
            (nativePositionRootedTuple h p)) ≤
          (8 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ)) *
            (32 * ENNReal.ofReal θ * (∑' h, b h) * (∑' l, Δ l) +
              8 * ENNReal.ofReal θ * (∑' l, e l) * (∑' h, Δb h)) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionPlaneConnectedTuple_difference_mass_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels U V ρ A hρ hDirs hReserve spatial hU hV d price e Δ b Δb hsmall
  let C := ENNReal.ofReal (nativePositionPlaneTrimConstant κ)
  let M (n : ℕ) (h : I 1) (p : Fin (n+1) → I 0) :=
    nativePositionPlaneMarkedConnectedTupleDifferenceMass labels D g j κ ρ U V
      (nativePositionRootedTuple h p)
  have hFinite (Y : NativePositionWords labels) (hY : ∀ n l, spatial n l (Y n l) < ⊤)
      (n : Fin 2) (l : I n) : IsFiniteMeasure (Y n l).variation := by
    letI : Nonempty (Fin (labels.degree n l) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le _).trans_lt (hY n l)
  have hM (n : ℕ) (h : I 1) (p : Fin (n+1) → I 0) :
      M n h p ≤
        4 * (8*C * b h) * ENNReal.ofReal θ^(n+1) *
          (∑ t : Fin (n+1), ∏ k, if k = t then Δ (p k) else e (p k)) +
        4 * (8*C * Δb h) * ENNReal.ofReal θ^(n+1) * ∏ k, e (p k) := by
    let r := n+1
    let q : NativePositionShellTuple I 1 r := nativePositionRootedTuple h p
    let f (l : Fin (r+1)) := labels.degree _ (q l)
    let β (l : Fin (r+1)) := labels.colors _ (q l)
    let dirs (l : Fin (r+1)) := labels.directions _ (q l)
    let src (l : Fin (r+1)) := (nativePositionTupleSector 1 l).val
    let keep : Fin 1 ≃ Σ l, Fin (src l) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective 1 r)
    have (l : Fin (r+1)) : IsFiniteMeasure (U _ (q l)).variation := hFinite U hU _ _
    have (l : Fin (r+1)) : IsFiniteMeasure (V _ (q l)).variation := hFinite V hV _ _
    have hSlots (l : Fin (r+1)) : Nonempty (Fin (f l) ⊕ Fin (src l)) :=
      ⟨.inl ⟨0, labels.positive _ (q l)⟩⟩
    have hRow := hTuple i g j hz κ hκ hcap β (Nat.succ_pos n) (nativePositionSourceDegree_le 1)
      0 dirs (fun l k => hDirs _ _ k) hSlots keep (fun l => U _ (q l)) (fun l => V _ (q l))
      (fun l => d (nativePositionTupleSector 1 l)) 1 1 ρ A hρ
      (by simpa only [inv_one, norm_one] using hReserve) (fun l => hU _ _) (fun l => hV _ _)
    change M n h p ≤ _ at hRow
    simp only [enorm_one, mul_one] at hRow
    change M n h p ≤ 32 * C * ENNReal.ofReal θ^r *
      ∑ t, ∏ k, if k = t then price _ (q k) (U _ (q k) - V _ (q k))
        else max (price _ (q k) (U _ (q k))) (price _ (q k) (V _ (q k))) at hRow
    let δ : Fin (r+1) → ℝ≥0∞ := Fin.cons (Δb h) (fun k => Δ (p k))
    let ε : Fin (r+1) → ℝ≥0∞ := Fin.cons (b h) (fun k => e (p k))
    have hDelta (k : Fin (r+1)) : price _ (q k) (U _ (q k) - V _ (q k)) = δ k :=
      Fin.cases (motive := fun k => price _ (q k) (U _ (q k) - V _ (q k)) = δ k)
        rfl (fun _ => rfl) k
    have hE (k : Fin (r+1)) : max (price _ (q k) (U _ (q k))) (price _ (q k) (V _ (q k))) = ε k :=
      Fin.cases (motive := fun k => max (price _ (q k) (U _ (q k))) (price _ (q k) (V _ (q k))) = ε k)
        rfl (fun _ => rfl) k
    simp only [hDelta, hE] at hRow
    refine hRow.trans_eq ?_
    dsimp only [δ, ε, r]
    rw [nativeSquareRooted_telescope_split, mul_add, show (32 : ℝ≥0∞) = 4 * 8 by norm_num]
    congr 1 <;> ac_rfl
  exact (nativeSquareRootedConnected_mass_le_of_tupleRows e Δ b Δb
    (ENNReal.ofReal θ) (8*C) hsmall (fun _ _ _ => 0) M (fun _ _ _ => zero_le) hM).2

/-- The signed connected difference on the graded plane shell labels
is bounded by the same signed rooted tuple series. -/
theorem nativePositionShellRowsP_markedConnected_differenceMass_le
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ)
    (U V : NativePositionWords labels) (a b : ∀ m, C m → ℂ) :
    let R := ((2 : ℝ)^j)⁻¹/2
    let new := nativePositionShellWordLabels labels contacts
    let rowsU := nativePositionShellRowsP labels contacts D g j U a
    let rowsV := nativePositionShellRowsP labels contacts D g j V b
    let mass (l : NativePositionShellLabel labels (C := C) 1) :=
      nativePositionPlaneLabelMass κ ρ R (new.directions 1 l) (rowsU 1 l - rowsV 1 l)
    (∑' n : ℕ, ∑' p : NativePositionShellTuple I 1 (n+1),
      ∑' l : NativePositionWickBranch labels 1 p, mass (.wick (n+1) p l.1.val l.1.property l.2)) ≤
      ∑' n : ℕ, ∑' h : I 1, ∑' p : Fin (n+1) → I 0,
        nativePositionPlaneMarkedConnectedTupleDifferenceMass labels D g j κ ρ U V
          (nativePositionRootedTuple h p) := by
  intro R new rowsU rowsV mass
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← (nativePositionRootedTupleEquiv (I := I) 1 (n+1)).tsum_eq
    (fun p => ∑' l : NativePositionWickBranch labels 1 p, mass (.wick (n+1) p l.1.val l.1.property l.2)),
    ENNReal.tsum_prod']
  apply ENNReal.tsum_le_tsum
  intro h
  apply ENNReal.tsum_le_tsum
  intro p
  let q := nativePositionRootedTuple h p
  change (∑' l : NativePositionWickBranch labels 1 q,
    mass (.wick (n+1) q l.1.val l.1.property l.2)) ≤ _
  unfold nativePositionPlaneMarkedConnectedTupleDifferenceMass nativeJetPlaneFamilyMass
  dsimp only
  refine le_trans ?_ (nativePositionWickBranch_tsum_le labels 1 q _)
  apply le_of_eq
  apply tsum_congr
  intro l
  simp [mass, new, rowsU, rowsV, nativePositionPlaneLabelMass, nativePositionShellRowsP,
    nativePositionShellCoefficients, nativePositionShellWordLabels, R, q] <;> rfl

end TiltedIsing.Impl.Reference.Packet7R1
