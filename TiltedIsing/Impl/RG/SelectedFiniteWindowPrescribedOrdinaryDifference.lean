-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedConnectedDifference
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedUnaryDifference
import TiltedIsing.Impl.Reference.SmallDiscCarry
import Mathlib.Tactic

/-! # Common-ratio plane shell estimate for the ordinary difference -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

universe v

/-- The proper unary portion of the signed plane shell difference
is bounded by the corresponding incoming sector difference in the
effective degree weight. -/
private theorem prescribedPlaneUnaryDifference_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (j : ℕ) (z divisor : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 →
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (m : Fin 2)
        (U V : NativePositionWords labels) (a b : ∀ n, C n → ℂ)
        (ρ A : ℝ), 0 ≤ ρ → 0 < A →
      let d := if m = 0 then (1 : ℂ) else (1+z)⁻¹
      let ζ := if m = 0 then divisor else (1 : ℂ)
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∀ l k, (labels.directions m l k).length ≤ 2) →
      (∀ l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
        ∂(U m l).variation) < ⊤) →
      (∀ l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
        ∂(V m l).variation) < ⊤) →
      let new := nativePositionShellWordLabels labels contacts
      let rows (Y : NativePositionWords labels) (c : ∀ m, C m → ℂ) :=
        nativePositionShellCoefficients labels contacts (nativePositionShellGeometryPAtRatio D j z)
          nativePositionTrimGeometryP (1+z) divisor Y (nativePositionContactAtoms contacts c)
      let rowsU := rows U a
      let rowsV := rows V b
      let mass (l : NativePositionShellLabel labels (C := C) m) :=
        nativePositionPlaneLabelMass κ ρ (R/2) (new.directions m l) (rowsU m l - rowsV m l)
      (∑' p : NativePositionShellTuple I m 0,
        ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)) ≤
        ENNReal.ofReal (2560*Γ/A^2 * nativePositionPlaneTrimConstant κ) *
          nativeJetPlaneFamilyMass (labels.degree m) κ A R R (labels.directions m)
            (fun l => d^(labels.degree m l/2) • (U m l - V m l)) := by
  classical
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hUnary⟩ :=
    selectedPositionPlaneProperUnary_trimmedInputDifferenceMassAtRatio_le P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j z divisor D R hNative hz κ hκ hcap I C labels contacts m U V a b ρ A hρ hA
    d ζ hReserve hGram hDirs hU hV new rows rowsU rowsV mass
  let rooted := nativePositionRootedTupleEquiv (I := I) m 0
  rw [← rooted.tsum_eq
    (fun p => ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)),
    ENNReal.tsum_prod', nativeJetPlaneFamilyMass, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  let tail : Fin 0 → I 0 := Fin.elim0
  rw [tsum_eq_single tail (fun q hq => (hq (funext fun k => k.elim0)).elim)]
  let p : NativePositionShellTuple I m 0 := rooted (l, tail)
  have hSlot (k : Fin 1) : k = 0 := Subsingleton.elim _ _
  have hFinite (Y : NativePositionWords labels)
      (hY : ∀ l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
        ∂(Y m l).variation) < ⊤) : IsFiniteMeasure (Y m l).variation := by
    let _ : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le _).trans_lt
      (hY l)
  let := hFinite U hU
  let := hFinite V hV
  have hRow := hUnary i g j z hNative hz κ hκ hcap (labels.even m l) (labels.positive m l)
    (nativePositionSourceDegree_le m) (labels.colors m l) (labels.directions m l)
    (hDirs l) (U m l) (V m l) d ζ ρ A hρ hA hReserve hGram (hU l) (hV l)
  let Input := Σ f : ℕ, Σ src : ℕ,
    (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) ×
    VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ ×
    VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ × ℂ
  let packed (k : Fin 1) : Input :=
    let n := nativePositionTupleSector m k
    ⟨labels.degree n (p k), n.val, labels.colors n (p k), labels.directions n (p k),
      U n (p k), V n (p k), if n = 0 then 1 else (1+z)⁻¹⟩
  let single : Input :=
    ⟨labels.degree m l, m.val, labels.colors m l, labels.directions m l, U m l, V m l, d⟩
  have hPacked : packed = fun _ => single := by
    funext k
    rw [hSlot k]
    rfl
  let geom := nativePositionShellGeometryPAtRatio D j z
  let trimGeom := nativePositionTrimGeometryP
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
      nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row X - row Y)
    else 0
  have hOne : priced (fun _ => single) ≤
      ENNReal.ofReal (2560*Γ/A^2 * nativePositionPlaneTrimConstant κ) *
        nativePositionPlaneLabelMass κ A R (labels.directions m l)
          (d^(labels.degree m l/2) • (U m l - V m l)) := by
    simpa only [priced, single, dite_eq_left (nativePositionSourceDegree_le m), nativePositionPlaneLabelMass, nativePositionPlaneTrimConstant] using hRow
  have hUntrimmed : priced packed = ∑' k : NativePositionWickBranch labels m p,
      mass (.wick 0 p k.1.val k.1.property k.2) := by
    have hFactor : (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) = 1 := by simp
    have hRoot : (nativePositionTupleSector (r := 0) m 0).val ≤ 1 :=
      nativePositionSourceDegree_le m
    simp only [priced, packed, dite_eq_left hRoot, nativeJetPlaneFamilyMass,
      mass, new, rowsU, rowsV, nativePositionPlaneLabelMass, rows, nativePositionShellCoefficients,
      nativePositionShellWordLabels, Pi.sub_apply, hFactor]
    rfl
  exact hUntrimmed.symm.le.trans ((congrArg priced hPacked).le.trans hOne)

/-- When the relevant incoming words agree, the small-disc plane carry
costs at most `51/100` of the signed irrelevant difference mass.
The field divisor and the scale are common to both inputs. -/
private theorem prescribedPlaneCarryDifference_le
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z ζ : ℂ) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (U V : NativePositionWords labels) (a : ∀ m, C m → ℂ) :
    let R := ((2 : ℝ)^j)⁻¹
    let new := nativePositionShellWordLabels labels contacts
    let rows (Y : NativePositionWords labels) (c : ∀ m, C m → ℂ) :=
      nativePositionShellCoefficients labels contacts (nativePositionShellGeometryPAtRatio D j z)
        nativePositionTrimGeometryP (1+z) ζ Y (nativePositionContactAtoms contacts c)
    ‖ζ⁻¹‖ ≤ 201/200 →
    (∀ l, ¬ NativePositionIrrelevantLabel labels 0 l → U 0 l = V 0 l) →
    (∑' l : I 0, ∑' b, nativePositionPlaneLabelMass κ ρ (R/2)
      (new.directions 0 (.carry l b)) (rows U a 0 (.carry l b) - rows V a 0 (.carry l b))) ≤
        (51/100 : ℝ≥0∞) * nativePositionPlaneIrrelevantMass labels κ ρ R 0 (U - V) := by
  intro R new rows hDiv hRelevant
  have hR : 0 < R := by dsimp [R]; positivity
  unfold nativePositionPlaneIrrelevantMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  let tr := nativePositionCarryTrim labels l
  let c := ζ⁻¹ ^ (labels.degree 0 l / 2)
  change (∑' b : tr.Branch, nativePositionPlaneLabelMass κ ρ (R/2) (tr.directions b)
    (c • tr.measure nativePositionTrimGeometryP (1 ^ (labels.degree 0 l / 2) • U 0 l) b -
      c • tr.measure nativePositionTrimGeometryP (1 ^ (labels.degree 0 l / 2) • V 0 l) b)) ≤ _
  simp only [one_pow, one_smul, ← smul_sub]
  by_cases hl : NativePositionIrrelevantLabel labels 0 l
  · simp only [ite_eq_left hl]
    have hKeep : tr = .keep hl := by
      cases tr <;> first | rfl | (unfold NativePositionIrrelevantLabel at hl; omega)
    have h := nativePositionPlaneIrrelevantCarry_mass_le_of_smallDisc
      (I := Unit) (f := fun _ => labels.degree 0 l) (m := (0 : Fin 2).val) (dirs := fun _ => labels.directions 0 l)
      (fun _ => labels.positive 0 l) (fun _ => labels.even 0 l) (fun _ => hl)
      κ ρ R hκ hρ hR 1 ζ (by simpa only [mul_one] using hDiv)
      (fun _ => U 0 l - V 0 l)
    dsimp only at h
    unfold nativeJetPlaneFamilyMass at h
    rw [ENNReal.tsum_sigma', tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique] at h
    rw [tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique] at h
    rw [hKeep]
    simpa only [c, NativePositionTrim.measure, one_pow, one_smul, nativePositionTrimFamily,
      nativePositionPlaneLabelMass, Pi.sub_apply] using h
  · simp [hl, hRelevant l hl, nativePositionPlaneLabelMass, VectorMeasure.variation_zero]

/-- On a common supplied history the ordinary difference is transported
by the irrelevant carry, the proper unary rows, and the connected
variation. The common outgoing contact atoms cancel label by label. -/
theorem selectedPositionPlaneOrdinaryShell_differenceMassAtRatio_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z ζ : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖ζ⁻¹‖ ≤ 201/200 →
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type} {C : Fin 2 → Type v} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (U V : NativePositionWords labels)
        (a : ∀ m, C m → ℂ),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U n l).variation) < ⊤) →
      (∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n l).variation) < ⊤) →
      (∀ l, ¬ NativePositionIrrelevantLabel labels 0 l → U 0 l = V 0 l) →
      let E := ∑' l, max (nativePositionPlaneLabelMass κ ρ R (labels.directions 0 l) (U 0 l))
        (nativePositionPlaneLabelMass κ ρ R (labels.directions 0 l) (V 0 l))
      let Δ := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) ((U - V) 0)
      ENNReal.ofReal θ * E ≤ 1/2 →
      let new := nativePositionShellWordLabels labels contacts
      let rows (Y : NativePositionWords labels) (c : ∀ m, C m → ℂ) :=
      nativePositionShellCoefficients labels contacts (nativePositionShellGeometryPAtRatio D j z)
        nativePositionTrimGeometryP (1+z) ζ Y (nativePositionContactAtoms contacts c)
      nativeJetPlaneFamilyMass (new.degree 0) κ ρ (R/2) (R/2) (new.directions 0)
        (rows U a 0 - rows V a 0) ≤
      ((51/100 : ℝ≥0∞) + ENNReal.ofReal (2560*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) +
        4480 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E) * Δ := by
  classical
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := prescribedPlaneUnaryDifference_le.{0,v} P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConnected⟩ :=
    selectedPositionPlaneOrdinaryConnectedSeries_differenceMassAtRatio_le P
  refine ⟨θ, max Γu Γc, min κu κc, hθ, hΓu.trans (le_max_left ..), lt_min hκu hκc, ?_⟩
  intro i g j z ζ D R hNative hz hDiv κ hκ hcap ρ hρ hρΓ I C labels contacts U V a
    hDirs hU hV hRelevant E Δ hE new rows
  let Γ := max Γu Γc
  have hRoot : Real.sqrt (‖ζ⁻¹‖/2) ≤ 3/4 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3/4)]
    linarith
  have hUnaryReserve : ρ * Real.sqrt (‖ζ⁻¹‖/2) + ρ/4 ≤ ρ := by
    nlinarith [mul_le_mul_of_nonneg_left hRoot hρ.le]
  have hΓρ : Γ ≤ (ρ/4)^2 := by
    have hS : Real.sqrt Γ ≤ ρ/4 := by
      dsimp only [Γ] at *
      nlinarith [Real.sqrt_nonneg (max Γu Γc)]
    have hS2 := Real.sq_sqrt (show 0 ≤ Γ from zero_le_one.trans (hΓu.trans (le_max_left ..)))
    nlinarith [sq_nonneg (ρ/4 - Real.sqrt Γ),
      mul_nonneg (sub_nonneg.mpr hS) (Real.sqrt_nonneg Γ)]
  have hConnReserve : ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γc ≤ ρ := by
    have hc := Real.sqrt_le_sqrt (le_max_right Γu Γc)
    dsimp only [Γ] at *
    nlinarith [mul_le_mul_of_nonneg_left hRoot hρ.le]
  let mass (l : NativePositionShellLabel labels (C := C) 0) :=
    nativePositionPlaneLabelMass κ ρ (R/2) (new.directions 0 l) (rows U a 0 l - rows V a 0 l)
  let wick (r : ℕ) := ∑' p : NativePositionShellTuple I 0 r,
    ∑' l : NativePositionWickBranch labels 0 p, mass (.wick r p l.1.val l.1.property l.2)
  have hSplit :
      (∑' l, mass l) = (∑' l : I 0, ∑' b, mass (.carry l b)) +
        wick 0 + ∑' n, wick (n+1) := by
    rw [nativePositionShellLabel_tsum]
    change (∑' l : I 0, ∑' b, mass (.carry l b)) + ((∑' r, wick r) +
      ∑' c : C 0, mass (.contact c)) = _
    have hContact (c : C 0) : mass (.contact c) = 0 := by
      have hSame : rows U a 0 (.contact c) = rows V a 0 (.contact c) := rfl
      unfold mass
      rw [hSame, sub_self]
      simp [nativePositionPlaneLabelMass]
    simp only [hContact, tsum_zero, add_zero]
    rw [tsum_eq_zero_add' (f := wick) ENNReal.summable, add_assoc]
  have hCarry := prescribedPlaneCarryDifference_le labels contacts D j z ζ
    κ ρ hκ.le hρ.le U V a hDiv hRelevant
  have hΔ : nativePositionPlaneIrrelevantMass labels κ ρ R 0 (U - V) ≤ Δ := by
    unfold nativePositionPlaneIrrelevantMass Δ nativeJetPlaneFamilyMass
    apply ENNReal.tsum_le_tsum
    intro l
    split_ifs <;> simp [nativePositionPlaneLabelMass]
  have hu := hUnary i g j z ζ hNative hz κ hκ (hcap.trans (min_le_left ..)) labels contacts 0 U V a a
    ρ ρ hρ.le hρ hUnaryReserve ((le_max_left Γu Γc).trans hΓρ) (hDirs 0) (hU 0) (hV 0)
  have hc := hConnected i g j z ζ hNative hz κ hκ (hcap.trans (min_le_right ..)) labels U V ρ ρ hρ.le
    hDirs hConnReserve hU hV (by
      simpa only [E, nativePositionPlaneLabelMass, Fin.val_zero, add_zero] using hE)
  have hUnaryFactor : ENNReal.ofReal (2560*Γu/ρ^2 * nativePositionPlaneTrimConstant κ) ≤
      ENNReal.ofReal (2560*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [le_max_left Γu Γc]) (sq_nonneg ρ))
      (nativePositionPlaneTrimConstant_nonneg κ)
  change (∑' l, mass l) ≤ _
  rw [hSplit, add_mul, add_mul]
  refine add_le_add (add_le_add (hCarry.trans (mul_le_mul' le_rfl hΔ)) ?_) ?_
  · have hu' : wick 0 ≤ ENNReal.ofReal (2560*Γu/ρ^2 * nativePositionPlaneTrimConstant κ) * Δ := by
      simpa only [wick, mass, rows, new, D, R, Δ, ite_eq_left rfl, ite_true,
        one_pow, one_smul, nativeJetPlaneFamilyMass, Pi.sub_apply] using hu
    exact hu'.trans (mul_le_mul' hUnaryFactor le_rfl)
  · refine (nativePositionPlaneCoefficients_connected_differenceMassAtRatio_le labels contacts D j z ζ κ ρ
      U V a a).trans ?_
    simpa only [E, Δ, nativePositionPlaneLabelMass, nativeJetPlaneFamilyMass, Fin.val_zero,
      add_zero, Pi.sub_apply] using hc

end TiltedIsing.Impl.Reference.Packet7R1
