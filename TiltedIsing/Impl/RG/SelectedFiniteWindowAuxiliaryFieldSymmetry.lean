-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySlopeSymmetry
public import TiltedIsing.Impl.Reference.SelectedOrdinaryRotation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryReflection
import TiltedIsing.Impl.Reference.SelectedOrdinarySlopeSymmetry

/-! # Momentum symmetries of the auxiliary-period seed test fields -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock
open TwoRun.PlaneContract MeasureTheory

/-- The quarter-turn on the auxiliary algebra rotates the position of a
seed field and multiplies its plus block by the chiral phase. -/
theorem finiteWindow_field_quarterTurn {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    (b p : Bool) (x : ℝ × ℝ) :
    nativeQuarterTurnAction hc hB (field c B (b,p) x) =
      (if p then 1 else if b then Complex.I else -Complex.I) •
        field c B (b,p) (-x.2,x.1) := by
  have hDot (n : ℤ × ℤ) :
      dot (adaptedMode B (nativeQuarterTurnPerm n)) (-x.2,x.1) =
        dot (adaptedMode B n) x := by
    change dot (adaptedMode B (nativeQuarterTurn n)) (-x.2,x.1) = _
    rw [adaptedMode_nativeQuarterTurn]
    unfold dot
    ring
  have h := finiteWindow_field_map_of_momentumAction c B nativeQuarterTurnPerm
    (nativeQuarterTurn_mem_irModes hc hB) (Equiv.refl ℤˣ)
    (fun ω => Complex.I * ((ω : ℤ) : ℂ)) b b p x (-x.2,x.1) rfl hDot
  cases b <;> cases p <;> simpa [nativeQuarterTurnAction] using h

/-- Chiral reflection moves the auxiliary test field to the reflected
point and exchanges its chirality, with no coefficient phase. -/
theorem finiteWindow_field_chiralReflection {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    (b p : Bool) (x : ℝ × ℝ) :
    nativeChiralReflectionAction hc hB (field c B (b,p) x) =
      field c B (!b,p) (x.1,-x.2) := by
  have hDot (n : ℤ × ℤ) :
      dot (adaptedMode B (nativeChiralReflection n)) (x.1,-x.2) =
        dot (adaptedMode B n) x := by
    rw [adaptedMode_nativeChiralReflection]
    unfold dot
    ring
  have hχ : nativeChiralitySwap (if b then 1 else -1) = if !b then 1 else -1 := by
    cases b <;> simp [nativeChiralitySwap_apply]
  have h := finiteWindow_field_map_of_momentumAction c B nativeChiralReflection
    (nativeChiralReflection_mem_irModes hc hB) nativeChiralitySwap (fun _ => 1)
    b (!b) p x (x.1,-x.2) hχ hDot
  cases p <;> simpa [nativeChiralReflectionAction] using h

/-- The product of auxiliary test fields retains the original order of
the exterior legs under the rotation, with one phase per plus field. -/
theorem finiteWindow_fieldWord_quarterTurn {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    {f : ℕ} (β : Fin f → Bool × Bool) (x : Fin f → ℝ × ℝ) :
    nativeQuarterTurnAction hc hB ((List.ofFn fun i => field c B (β i) (x i)).prod) =
      (∏ i, if (β i).2 then 1 else if (β i).1 then Complex.I else -Complex.I) •
        (List.ofFn fun i => field c B (β i) (-(x i).2,(x i).1)).prod := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      map_mul, Fin.prod_univ_succ, finiteWindow_field_quarterTurn hc hB (β 0).1 (β 0).2,
      ih (fun i => β i.succ) (fun i => x i.succ)]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

/-- Chiral reflection of an ordered auxiliary test word preserves the
order and exchanges all field chiralities. -/
theorem finiteWindow_fieldWord_chiralReflection {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    {f : ℕ} (β : Fin f → Bool × Bool) (x : Fin f → ℝ × ℝ) :
    nativeChiralReflectionAction hc hB ((List.ofFn fun i => field c B (β i) (x i)).prod) =
      (List.ofFn fun i => field c B (!(β i).1,(β i).2) ((x i).1,-(x i).2)).prod := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      map_mul, finiteWindow_field_chiralReflection hc hB (β 0).1 (β 0).2,
      ih (fun i => β i.succ) (fun i => x i.succ)]

/-- The two square symmetries preserve the auxiliary seed's product
Haar integral, including the half-open integration cells used in its
coefficient formula. -/
theorem finiteWindow_auxiliaryHaar_measurePreserving (B : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Set.Ioc (-(B/2)) (B/2))
    MeasurePreserving (fun x : ℝ × ℝ => (-x.2,x.1)) (μ.prod μ) (μ.prod μ) ∧
      MeasurePreserving (fun x : ℝ × ℝ => (x.1,-x.2)) (μ.prod μ) (μ.prod μ) := by
  intro μ
  have hμ : μ = (volume : Measure ℝ).restrict (Set.Icc (-(B/2)) (B/2)) :=
    restrict_Ioc_eq_restrict_Icc
  have hInterval : (fun x : ℝ => -x) ⁻¹' (Set.Icc (-(B/2)) (B/2)) =
      Set.Icc (-(B/2)) (B/2) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, neg_le, neg_neg, and_comm]
  have hNeg : MeasurePreserving (fun x : ℝ => -x) μ μ := by
    rw [hμ]
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (measurableSet_Icc : MeasurableSet (Set.Icc (-(B/2)) (B/2)))
    rwa [hInterval] at h
  exact ⟨(hNeg.prod (MeasurePreserving.id μ)).comp Measure.measurePreserving_swap,
    (MeasurePreserving.id μ).prod hNeg⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
