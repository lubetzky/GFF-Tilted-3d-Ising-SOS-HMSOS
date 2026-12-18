-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedConnectedRatioSeries
public import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import TiltedIsing.Impl.Reference.PlanePrescribedUnaryTrimDifference
import Mathlib.Tactic

/-! # Fixed-word covariance change across a plane shell -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At fixed incoming words and field factors, a prescribed ratio change
in a shell costs one factor of the ratio difference. The carry and contact
rows cancel, leaving the proper unary and positive-order Wick sums. -/
theorem selectedPositionPlaneShell_ratioInjection_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (x y incoming outgoing : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖x‖ ≤ 1/4 → ‖y‖ ≤ 1/4 →
      ∀ κ ρ A : ℝ, 0 < κ → κ ≤ κ₀ → 0 ≤ ρ → 0 < A →
      ∀ {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (U : NativePositionWords labels)
        (a : NativePositionWords contacts) (m : Fin 2),
      let d (q : Fin 2) := if q = 0 then (1 : ℂ) else incoming⁻¹
      let ζ := if m = 0 then outgoing else (1 : ℂ)
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4*Real.sqrt Γ ≤ A →
      (∀ q l p, (labels.directions q l p).length ≤ 2) →
      (∀ q l, (∫⁻ z, referencePlanar_steinerWeight κ (R • z) ∂(U q l).variation) < ⊤) →
      let e (q : Fin 2) (l : I q) :=
        nativePositionPlaneLabelMass κ A R (labels.directions q l) ((d q ^ (labels.degree q l/2)) • U q l)
      let B := nativePositionShellWordLabels labels contacts
      let rows z := nativePositionShellCoefficients labels contacts
        (nativePositionShellGeometryPAtRatio D j z) nativePositionTrimGeometryP incoming outgoing U a
      ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 →
      nativeJetPlaneFamilyMass (B.degree m) κ ρ (R/2) (R/2) (B.directions m)
        (rows x m - rows y m) ≤
        ENNReal.ofReal (512*Γ/A^2 * nativePositionPlaneTrimConstant κ) *
          (∑' l, e m l) * ENNReal.ofReal (8*‖x-y‖) +
        832 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
          ‖x-y‖ₑ * ENNReal.ofReal θ * (∑' l, e m l) * (∑' l, e 0 l) := by
  classical
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConn⟩ :=
    selectedPositionPlaneConnectedSeries_ratioDifference_mass_le_of_activity P
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ :=
    selectedPositionPlaneProperUnary_trimmedRatioDifference_of_inputMass P
  let Γ := max Γu Γc
  refine ⟨θ, Γ, min κc κu, hθ, hΓc.trans (le_max_right ..), lt_min hκc hκu, ?_⟩
  intro i g j x y incoming outgoing D R hg hx hy κ ρ A hκ hcap hρ hA I C labels contacts U a m
    d ζ hReserve hGram hTree hDirs hWin e B rows hActivity
  let w (l : NativePositionShellLabel labels (C := C) m) :=
    nativePositionPlaneLabelMass κ ρ (R/2) (B.directions m l) ((rows x m - rows y m) l)
  let wick (r : ℕ) := ∑' p : NativePositionShellTuple I m r,
    ∑' b : NativePositionWickBranch labels m p, w (.wick r p b.1.val b.1.property b.2)
  have hCarry (l : I m) (p : (nativePositionCarryTrim labels l).Branch) :
      w (.carry l p) = 0 := by
    have hw : rows x m (.carry l p) = rows y m (.carry l p) := rfl
    simp [w, Pi.sub_apply, hw, nativePositionPlaneLabelMass]
  have hContact (l : C m) : w (.contact l) = 0 := by
    have hw : rows x m (.contact l) = rows y m (.contact l) := rfl
    simp [w, Pi.sub_apply, hw, nativePositionPlaneLabelMass]
  have hSum : nativeJetPlaneFamilyMass (B.degree m) κ ρ (R/2) (R/2) (B.directions m)
        (rows x m - rows y m) = wick 0 + ∑' n : ℕ, wick (n+1) := by
    change (∑' l, w l) = _
    rw [nativePositionShellLabel_tsum]
    simp only [hCarry, hContact, tsum_zero, zero_add, add_zero]
    exact tsum_eq_zero_add' (f := wick) ENNReal.summable
  have hWick (n : ℕ) : wick (n+1) ≤
      ∑' l : I m, ∑' p : Fin (n+1) → I 0,
        nativePositionPlaneConnectedRatioDifferenceTupleMass labels D j x y incoming ζ κ ρ U
          (nativePositionRootedTuple l p) := by
    let equiv := nativePositionRootedTupleEquiv (I := I) m (n+1)
    unfold wick
    rw [← equiv.tsum_eq, ENNReal.tsum_prod']
    apply ENNReal.tsum_le_tsum
    intro l
    apply ENNReal.tsum_le_tsum
    intro tail
    let p := nativePositionRootedTuple l tail
    let trim (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))) :=
      K.trim (fun i => labels.directions _ (p i)) (nativePositionSourceDegree_le m)
    let emb (b : NativePositionWickBranch labels m p) : NativePositionTrimFamilyLabel trim :=
      ⟨b.1.val, b.2⟩
    have hEmb : Function.Injective emb := by
      rintro ⟨⟨K, hK⟩, b⟩ ⟨⟨K', hK'⟩, b'⟩ h
      cases h
      rfl
    let term (b : NativePositionTrimFamilyLabel trim) :=
      nativePositionPlaneLabelMass κ ρ (R/2) ((trim b.1).directions b.2)
        (b.1.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j x) nativePositionTrimGeometryP
          0 (fun i => labels.directions _ (p i)) nativePositionTupleSource (nativePositionSourceDegree_le m)
          (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i))
          (if m = 0 then ((n+2 : ℕ) : ℂ)⁻¹ else 1) ζ b.2 -
         b.1.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j y) nativePositionTrimGeometryP
          0 (fun i => labels.directions _ (p i)) nativePositionTupleSource (nativePositionSourceDegree_le m)
          (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i))
          (if m = 0 then ((n+2 : ℕ) : ℂ)⁻¹ else 1) ζ b.2)
    change (∑' b, term (emb b)) ≤ ∑' b, term b
    exact ENNReal.tsum_comp_le_tsum_of_injective hEmb _
  have hPositive := hConn i g j x y incoming ζ hg hx hy κ hκ (hcap.trans (min_le_left ..))
    labels U hDirs m ρ A hρ
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γu Γc))
      (by norm_num))).trans hTree) hWin hActivity
  rw [hSum]
  refine add_le_add ?_ ((ENNReal.tsum_le_tsum hWick).trans hPositive)
  let equiv := nativePositionRootedTupleEquiv (I := I) m 0
  unfold wick
  rw [← equiv.tsum_eq, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro l
  let tail : Fin 0 → I 0 := Fin.elim0
  rw [tsum_eq_single tail (fun q hq => (hq (funext fun k => k.elim0)).elim)]
  let p : NativePositionShellTuple I m 0 := equiv (l, tail)
  let field := labels.degree m l
  let dirs := labels.directions m l
  let β := labels.colors m l
  have hOne := hUnary i g j x y hg hx hy κ hκ (hcap.trans (min_le_right ..))
    (labels.even m l) (labels.positive m l) (nativePositionSourceDegree_le m) β dirs
    (hDirs m l) (U m l) (d m) ζ ρ A hρ hA hReserve ((le_max_left ..).trans hGram) (hWin m l)
  let Packed := Σ f : ℕ, Σ src : ℕ,
    (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) ×
      VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ × ℂ
  let pack (k : Fin 1) : Packed :=
    let q := nativePositionTupleSector m k
    ⟨labels.degree q (p k), q.val, labels.colors q (p k), labels.directions q (p k), U q (p k), d q⟩
  let single : Packed := ⟨field, m.val, β, dirs, U m l, d m⟩
  have hPack : pack = fun _ => single := by
    funext k
    rw [show k = 0 from Subsingleton.elim _ _]
    rfl
  let cost (w : Fin 1 → Packed) : ℝ≥0∞ :=
    let f k := (w k).1
    let src k := (w k).2.1
    let β k := (w k).2.2.1
    let dirs k := (w k).2.2.2.1
    let M k := (w k).2.2.2.2.1
    let d k := (w k).2.2.2.2.2
    if hm : src 0 ≤ 1 then
      let keep (k : Fin (src 0)) : Σ k, Fin (src k) := ⟨0,k⟩
      let trim (K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}) := K.val.trim dirs hm
      let row z (k : NativePositionTrimFamilyLabel trim) :=
        k.1.val.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j z)
          nativePositionTrimGeometryP 0 dirs keep hm M d 1 ζ k.2
      nativeJetPlaneFamilyMass (fun k : NativePositionTrimFamilyLabel trim => k.1.val.degree)
        κ ρ (R/2) (R/2) (fun k => (trim k.1).directions k.2) (row x - row y)
    else 0
  let unary (z : ℂ) (b : NativePositionWickBranch labels m p) :=
    b.1.val.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j z)
      nativePositionTrimGeometryP 0 (fun k => labels.directions _ (p k))
      nativePositionTupleSource (nativePositionSourceDegree_le m) (fun k => U _ (p k))
      (fun k => d (nativePositionTupleSector m k)) 1 ζ b.2
  have hCoeff (z : ℂ) (b : NativePositionWickBranch labels m p) :
      rows z m (.wick 0 p b.1.val b.1.property b.2) = unary z b := by
    have hFactor : (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) = 1 := by simp
    unfold rows nativePositionShellCoefficients unary
    dsimp only
    rw [hFactor]
  let unaryMass (b : NativePositionWickBranch labels m p) :=
    nativePositionPlaneLabelMass κ ρ (R/2)
      ((b.1.val.trim (fun k => labels.directions _ (p k)) (nativePositionSourceDegree_le m)).directions b.2)
      (unary x b - unary y b)
  have hWord (b : NativePositionWickBranch labels m p) :
      w (.wick 0 p b.1.val b.1.property b.2) = unaryMass b := by
    change nativePositionPlaneLabelMass κ ρ (R/2) _
      (rows x m (.wick 0 p b.1.val b.1.property b.2) -
        rows y m (.wick 0 p b.1.val b.1.property b.2)) = _
    rw [hCoeff, hCoeff]
    rfl
  have hCost : cost pack = ∑' b : NativePositionWickBranch labels m p, w (.wick 0 p b.1.val b.1.property b.2) := by
    rw [tsum_congr hWord]
    have hRoot : (nativePositionTupleSector (r := 0) m 0).val ≤ 1 := nativePositionSourceDegree_le m
    simp only [cost, pack, dite_eq_left hRoot, nativeJetPlaneFamilyMass, unaryMass,
      unary, nativePositionPlaneLabelMass, Pi.sub_apply]
    rfl
  have hSingle : cost (fun _ => single) ≤
      ENNReal.ofReal (512*Γu/A^2 * nativePositionPlaneTrimConstant κ) * e m l *
        ENNReal.ofReal (8*‖x-y‖) := by
    simpa only [cost, single, dite_eq_left (nativePositionSourceDegree_le m), e,
      nativePositionPlaneLabelMass, nativePositionPlaneTrimConstant] using hOne
  refine hCost.symm.le.trans ((congrArg cost hPack).le.trans (hSingle.trans ?_))
  apply mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left Γu Γc) (by norm_num)) (sq_nonneg A))
    (nativePositionPlaneTrimConstant_nonneg κ)

end TiltedIsing.Impl.Reference.Packet7R1
