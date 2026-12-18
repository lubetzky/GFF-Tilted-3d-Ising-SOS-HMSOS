-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLift
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrderedDilation
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSelectionDilation
import all TiltedIsing.Impl.RG.ReferencePlanarFirstOrderQuadratic
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSelectionTransport
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedBareProduct
import TiltedIsing.Impl.RG.ReferencePlanarChiralHomogeneity
import all TiltedIsing.Impl.Reference.SelectedOrdinaryUVRotation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryReflection

/-! # Square symmetries of the native finite-window UV line -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1

/-- Rotating the displacement in the native UV line multiplies it by
the inverse phase of the matching momentum rotation. -/
theorem nativeLine_quarterTurn (w : Window) (b : Bool) (x : ℝ × ℝ) :
    (Complex.I * (if b then 1 else -1)) * nativeLine w b (-x.2,x.1) =
      nativeLine w b x := by
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let N : ℤ := w.M
  let d := gmt20NativeUVRadius N
  have hd : 0 < d := by unfold d N gmt20NativeUVRadius; positivity
  let e := nativeMomentumPerm nativeQuarterTurnPerm
    (nativeQuarterTurn_mem_irModes hd w.pos) (Equiv.refl ℤˣ)
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c w.L N
  let term (y : ℝ × ℝ) (i : Fin (irDim d w.L)) : ℂ :=
    let a := (irEquiv d w.L).symm i
    if decide (a.2 = 1) = b ∧ packet7C3UVProfile.cutoff P w.L N a.1.1 ≠ 0 then
      C i * Complex.exp (-Complex.I * (dot (adaptedMode w.L a.1.1) y : ℂ))
    else 0
  let phase : ℂ := Complex.I * (if b then 1 else -1)
  change phase * ((w.L : ℂ)⁻¹ ^ 4 * ∑ i, term (-x.2,x.1) i) =
    (w.L : ℂ)⁻¹ ^ 4 * ∑ i, term x i
  rw [mul_left_comm, Finset.mul_sum, ← Equiv.sum_comp e (fun i => phase * term (-x.2,x.1) i)]
  refine congrArg ((w.L : ℂ)⁻¹ ^ 4 * ·) (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨⟨⟨n, hn⟩, ω⟩, rfl⟩ := (irEquiv d w.L).surjective i
  let i := irEquiv d w.L (⟨n, hn⟩, ω)
  have hE : e i = irEquiv d w.L
      (⟨nativeQuarterTurn n, (nativeQuarterTurn_mem_irModes hd w.pos n).2 hn⟩, ω) :=
    nativeMomentumPerm_apply nativeQuarterTurnPerm (nativeQuarterTurn_mem_irModes hd w.pos)
      (Equiv.refl ℤˣ) n hn ω
  have hCov := nativeUVCovariance_quarterTurn P packet7C3UVProfile c w.pos N i
  have hDot : dot (adaptedMode w.L (nativeQuarterTurn n)) (-x.2,x.1) =
      dot (adaptedMode w.L n) x := by
    rw [adaptedMode_nativeQuarterTurn]
    unfold dot
    ring
  change phase * term (-x.2,x.1) (e i) = term x i
  simp only [term, hE, i, Equiv.symm_apply_apply, nativeUVCutoff_quarterTurn, hDot]
  split
  · rename_i h
    have hPhase : phase = Complex.I * ((ω : ℤ) : ℂ) := by
      rcases Int.units_eq_one_or ω with rfl | rfl <;> cases b <;> simp_all [phase]
    rw [hPhase, ← mul_assoc]
    change (Complex.I * ((((irEquiv d w.L).symm i).2 : ℤ) : ℂ)) * C (e i) = C i at hCov
    rw [show (irEquiv d w.L).symm i = (⟨n, hn⟩, ω) from (irEquiv d w.L).symm_apply_apply _,
      hE] at hCov
    rw [hCov]
  · rw [mul_zero]

/-- Reflecting the displacement exchanges the two chiralities in the
native UV line with the same cutoff and physical period. -/
theorem nativeLine_secondReflection (w : Window) (b : Bool) (x : ℝ × ℝ) :
    nativeLine w (!b) (x.1,-x.2) = nativeLine w b x := by
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let N : ℤ := w.M
  let d := gmt20NativeUVRadius N
  have hd : 0 < d := by unfold d N gmt20NativeUVRadius; positivity
  let e := nativeMomentumPerm nativeChiralReflection
    (nativeChiralReflection_mem_irModes hd w.pos) nativeChiralitySwap
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c w.L N
  let term (β : Bool) (y : ℝ × ℝ) (i : Fin (irDim d w.L)) : ℂ :=
    let a := (irEquiv d w.L).symm i
    if decide (a.2 = 1) = β ∧ packet7C3UVProfile.cutoff P w.L N a.1.1 ≠ 0 then
      C i * Complex.exp (-Complex.I * (dot (adaptedMode w.L a.1.1) y : ℂ))
    else 0
  change (w.L : ℂ)⁻¹ ^ 4 * ∑ i, term (!b) (x.1,-x.2) i =
    (w.L : ℂ)⁻¹ ^ 4 * ∑ i, term b x i
  rw [← Equiv.sum_comp e (term (!b) (x.1,-x.2))]
  refine congrArg ((w.L : ℂ)⁻¹ ^ 4 * ·) (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨⟨⟨n, hn⟩, ω⟩, rfl⟩ := (irEquiv d w.L).surjective i
  let i := irEquiv d w.L (⟨n, hn⟩, ω)
  have hE : e i = irEquiv d w.L
      (⟨nativeChiralReflection n, (nativeChiralReflection_mem_irModes hd w.pos n).2 hn⟩,
        nativeChiralitySwap ω) :=
    nativeMomentumPerm_apply nativeChiralReflection (nativeChiralReflection_mem_irModes hd w.pos)
      nativeChiralitySwap n hn ω
  have hCov : C (e i) = C i :=
    nativeUVCovariance_chiralReflection P packet7C3UVProfile c w.pos N i
  rw [hE] at hCov
  have hDot : dot (adaptedMode w.L (nativeChiralReflection n)) (x.1,-x.2) =
      dot (adaptedMode w.L n) x := by
    rw [adaptedMode_nativeChiralReflection]
    unfold dot
    ring
  have hBool : (decide (nativeChiralitySwap ω = 1) = !b) ↔ decide (ω = 1) = b := by
    rcases Int.units_eq_one_or ω with rfl | rfl <;> cases b <;> decide
  change term (!b) (x.1,-x.2) (e i) = term b x i
  simp only [term, hE, Equiv.symm_apply_apply, nativeUVCutoff_chiralReflection,
    hDot, i, hCov, hBool]

/-- The signed finite logarithmic density has the rotation character of
the sources divided by the character of the retained black legs. -/
theorem finiteWindow_bandLogDensity_quarterTurn (w : Window) {r q f : ℕ}
    (η : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Slots f q) (x : ReferenceUVBarePositions r q) :
    let c : Bool → ℂ := fun ω => if ω then -Complex.I else Complex.I
    let a := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L) η s j
    let K := fun ω y => -nativeLine w ω y
    a.bandLogDensity K (fun i => (-(x i).2,(x i).1)) =
      ((∏ i, c (η i)) /
        (∏ i, if (referenceUV_bareRetainedWord η s i).2
          then c (referenceUV_bareRetainedWord η s i).1 else 1)) * a.bandLogDensity K x := by
  intro c a K
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (-y.2,y.1)
      map_add' := fun y z => Prod.ext (neg_add _ _) rfl
      map_smul' := fun b y => Prod.ext (by simp) rfl }
  have hBand (ω : Bool) (y : ℝ × ℝ) : K ω (T y) = c ω * K ω y := by
    let p : ℂ := Complex.I * (if ω then 1 else -1)
    have hPhase : c ω * p = 1 := by
      cases ω <;> simp [c, p, Complex.I_mul_I]
    have h : p * K ω (T y) = K ω y := by
      change (Complex.I * (if ω then 1 else -1)) * -nativeLine w ω (-y.2,y.1) =
        -nativeLine w ω y
      rw [mul_neg, nativeLine_quarterTurn]
    calc
      K ω (T y) = (c ω * p) * K ω (T y) := by rw [hPhase, one_mul]
      _ = c ω * K ω y := by rw [mul_assoc, h]
  change a.bandLogDensity K (fun i => T (x i)) = _
  simp only [a, referencePlanar_bareSelection_bandLogDensity]
  rw [referencePlanar_bareSelection_bandLogDensity_linear,
    show (fun ω y => K ω (T y)) = (fun ω y => c ω * K ω y) from funext fun ω => funext (hBand ω),
    ReferenceUVSelectedCoefficient.bandLogDensity_chiral_mul,
    referencePlanar_bareSelection_chiral_product_by_order η s j c
      (fun ω => by cases ω <;> simp [c, Complex.I_ne_zero])]
  have hcc : c false * c true = 1 := by
    simp [c, Complex.I_mul_I]
  rw [hcc, one_pow, one_mul]

/-- The actual finite-window line vanishes at coincident positions. -/
theorem nativeLine_at_zero (w : Window) (b : Bool) : nativeLine w b 0 = 0 := by
  let phase : ℂ := Complex.I * (if b then 1 else -1)
  have hPhase : phase - 1 ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re (sub_eq_zero.mp h)
    cases b <;> norm_num [phase] at hRe
  have h : phase * nativeLine w b 0 = nativeLine w b 0 := by
    have hTurn := nativeLine_quarterTurn w b 0
    rw [show (-(0 : ℝ × ℝ).2, (0 : ℝ × ℝ).1) = (0 : ℝ × ℝ) by simp] at hTurn
    exact hTurn
  exact (mul_eq_zero.mp (show (phase - 1) * nativeLine w b 0 = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left hPhase

/-- The first ordinary two-field order vanishes on the actual native
window, at every finite UV cutoff. -/
theorem finiteWindow_orderedQuadratic_one_eq_zero (w : Window)
    (β : Fin 2 → Bool × Bool) (a : Slots 2 0) :
    ordered w 1 Fin.elim0 β a = 0 := by
  rw [ordered_eq_sum]
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  have h : nativeWindowSelectionDensity w 1 Fin.elim0 i a = 0 := by
    funext x
    have hZero := firstOrderQuadratic_bandLogDensity_zero i a
      (fun ω y => -nativeLine w ω y) (fun ω => by rw [nativeLine_at_zero, neg_zero]) x
    rw [← referencePlanar_bareSelection_bandLogDensity w.L
      (referenceUV_gaussianTorusPotential w.L)] at hZero
    simpa only [nativeWindowSelectionDensity, ReferenceUVSelectedCoefficient.bandLogDensity,
      referenceUV_bandOccurrenceCovariance, neg_neg, Fintype.card_fin, Pi.zero_apply] using hZero
  rw [finiteWindow_orderedQuadraticSelection, h, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
