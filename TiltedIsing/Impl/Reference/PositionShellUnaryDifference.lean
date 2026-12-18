-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusUnaryDifference
public import TiltedIsing.Impl.Reference.PositionShellFinite
import Mathlib.Tactic

/-! # Signed proper unary variation on the graded torus shell -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The proper unary portion of the signed torus shell difference
is bounded by the corresponding incoming sector difference in the
effective degree weight. -/
theorem nativePositionShellRowsT_unary_differenceMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (m : Fin 2)
        (U V : NativePositionWords labels) (a b : ∀ n, C n → ℂ)
        (ρ A : ℝ), 0 ≤ ρ → 0 < A →
      let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∀ l k, (labels.directions m l k).length ≤ 2) →
      (∀ l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun k => R • y k)
        ∂(U m l).variation) < ⊤) →
      (∀ l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun k => R • y k)
        ∂(V m l).variation) < ⊤) →
      let new := nativePositionShellWordLabels labels contacts
      let rowsU := nativePositionShellRowsT labels contacts D g j L U a
      let rowsV := nativePositionShellRowsT labels contacts D g j L V b
      let mass (l : NativePositionShellLabel labels (C := C) m) :=
        nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions m l) (rowsU m l - rowsV m l)
      (∑' p : NativePositionShellTuple I m 0,
        ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)) ≤
        ENNReal.ofReal (512*Γ/A^2 * nativePositionTorusTrimCost κ) *
          nativeJetFamilyMass (labels.degree m) (T L) κ A R R (labels.directions m)
            (fun l => d^(labels.degree m l/2) • (U m l - V m l)) := by
  classical
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hUnary⟩ :=
    selectedPositionTorusProperUnary_trimmedDifferenceMass_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap I C labels contacts m U V a b ρ A hρ hA
    d ζ hReserve hGram hDirs hU hV new rowsU rowsV mass
  let rooted := nativePositionRootedTupleEquiv (I := I) m 0
  rw [← rooted.tsum_eq
    (fun p => ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)),
    ENNReal.tsum_prod', nativeJetFamilyMass, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  let tail : Fin 0 → I 0 := Fin.elim0
  rw [tsum_eq_single tail (fun q hq => (hq (funext fun k => k.elim0)).elim)]
  let p : NativePositionShellTuple I m 0 := rooted (l, tail)
  have hSlot (k : Fin 1) : k = 0 := Subsingleton.elim _ _
  have hFinite (Y : NativePositionWords labels)
      (hY : ∀ l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun k => R • y k)
        ∂(Y m l).variation) < ⊤) : IsFiniteMeasure (Y m l).variation := by
    let _ : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ.le _).trans_lt
      (hY l)
  haveI := hFinite U hU
  haveI := hFinite V hV
  have hRow := hUnary i g j hz hL κ hκ hcap (labels.even m l)
    (nativePositionSourceDegree_le m) (labels.colors m l) (labels.directions m l)
    (hDirs l) (U m l) (V m l) (hU l) (hV l) d ζ ρ A hρ hA hReserve hGram
  let Input := Σ f : ℕ, Σ src : ℕ,
    (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) ×
    VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ ×
    VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ × ℂ
  let packed (k : Fin 1) : Input :=
    let n := nativePositionTupleSector m k
    ⟨labels.degree n (p k), n.val, labels.colors n (p k), labels.directions n (p k),
      U n (p k), V n (p k), if n = 0 then 1 else (nativeDivisor D g j)⁻¹⟩
  let single : Input :=
    ⟨labels.degree m l, m.val, labels.colors m l, labels.directions m l, U m l, V m l, d⟩
  have hPacked : packed = fun _ => single := by
    funext k
    rw [hSlot k]
    rfl
  let geom := nativePositionShellGeometryT D g j L
  let trimGeom := nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _))
  let priced (w : Fin 1 → Input) : ℝ≥0∞ :=
    let f k := (w k).1
    let src k := (w k).2.1
    let β k := (w k).2.2.1
    let dirs k := (w k).2.2.2.1
    let X k := (w k).2.2.2.2.1
    let Y k := (w k).2.2.2.2.2.1
    let scale k := (w k).2.2.2.2.2.2
    if h : src 0 ≤ 1 then
      let keep (k : Fin (src 0)) : Σ i, Fin (src i) := ⟨0,k⟩
      let trim (K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}) := K.val.trim dirs h
      let row (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
          (l : NativePositionTrimFamilyLabel trim) :=
        l.1.val.trimmedCoefficient geom trimGeom 0 dirs keep h U scale 1 ζ l.2
      nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        (T L) κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row X - row Y)
    else 0
  have hOne : priced (fun _ => single) ≤
      ENNReal.ofReal (512*Γ/A^2 * nativePositionTorusTrimCost κ) *
        nativeJetMass (T L) κ A R R (labels.directions m l)
          (d^(labels.degree m l/2) • (U m l - V m l)) := by
    simpa only [priced, single, dite_eq_left (nativePositionSourceDegree_le m), nativeJetMass] using hRow
  have hUntrimmed : priced packed = ∑' k : NativePositionWickBranch labels m p,
      mass (.wick 0 p k.1.val k.1.property k.2) := by
    have hFactor : (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) = 1 := by simp
    have hRoot : (nativePositionTupleSector (r := 0) m 0).val ≤ 1 :=
      nativePositionSourceDegree_le m
    simp only [priced, packed, dite_eq_left hRoot, nativeJetFamilyMass,
      mass, new, rowsU, rowsV, nativePositionShellRowsT, nativePositionShellCoefficients,
      nativePositionShellWordLabels, Pi.sub_apply, hFactor] <;> rfl
  exact hUntrimmed.symm.le.trans ((congrArg priced hPacked).le.trans hOne)

end TiltedIsing.Impl.Reference.Packet7R1
