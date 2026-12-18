-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningTranslation
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWick
import Mathlib.Tactic

/-! # Pinning the compensated native children at fixed source tuples -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- Center a native child at any of its fermion slots while the physical
source positions stay fixed. Only a common offset of the original tuple
is summed. The fixed mark supplies the inverse change of coordinates,
including when two source slots carry one edge (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceTuple_pinned_mass_of_fixedMarks
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    (j : ℕ) (κ : ℝ) {n m : ℕ} (pivot : Fin n) (pin : Fin m)
    (mask : (Fin n → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge)
    (hA : ∀ E α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) :
    let s := infraredScale T.native.shell j
    let site (i : Fin m) := selectedPatchFourierCoord (e i).1
    let I := {z : Fin n → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0} × (Fin m → ℤ × ℤ)
    let eligible : Set I := {v | ∃ t : ℤ × ℤ, ∀ k, v.2 k = site k + t}
    let row (v : Fin n → JetLeg × (ℤ × ℤ)) (e' : Fin m → CoefficientRgEdge) :=
      let α := fun i => (v i).1
      let z := fun i => (v i).2
      if mask α then
        s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s z e' *
          ‖coefficientRgSourceTupleReadout (fun E A => T.runningSourceInput j E A n α z) e'‖
      else 0
    let rel := eligible.indicator (fun v : I =>
      row v.1.val (fun k => (selectedPatchFourierCoord (v.2 k), (e k).2)))
    let fixed := fun v => row v e
    (Summable rel ↔ Summable fixed) ∧ (∑' v, rel v) = ∑' v, fixed v := by
  classical
  intro s site I eligible row rel fixed
  let E₀ : ({z : Fin n → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0} ×
      SourceRGTupleOffsetFiber site) ≃ eligible :=
    { toFun := fun u => ⟨(u.1, u.2.val), u.2.property⟩
      invFun := fun u => (u.val.1, ⟨u.val.2, u.property⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := (sourceRGFixedTupleOffsetEquiv (L := JetLeg) pivot pin site).trans E₀
  let f (v : eligible) :=
    row v.val.1.val (fun k => (selectedPatchFourierCoord (v.val.2 k), (e k).2))
  have hAdd (a b : ℤ × ℤ) :
      selectedPatchFourierCoord (a + b) = selectedPatchFourierCoord a + selectedPatchFourierCoord b := by
    refine Prod.ext rfl ?_
    change -(a.2 + b.2) = -a.2 + -b.2
    omega
  have hInv (a : ℤ × ℤ) : selectedPatchFourierCoord (selectedPatchFourierCoord a) = a := by
    ext <;> simp [selectedPatchFourierCoord]
  have hTranslate (v : Fin n → JetLeg × (ℤ × ℤ)) (t : ℤ × ℤ) :
      row (fun i => ((v i).1, (v i).2 + t)) (movingSourceEdgeShift (selectedPatchFourierCoord t) ∘ e) =
        row v e := by
    let α := fun i => (v i).1
    let z := fun i => (v i).2
    have hRealAdd (a b : ℤ × ℤ) : rgIntegerDisplacement (a + b) =
        rgIntegerDisplacement a + rgIntegerDisplacement b :=
      Prod.ext (Int.cast_add a.1 b.1) (Int.cast_add a.2 b.2)
    have hWeight : sourceRGFixedMarkOutgoingWeight κ s (fun i => z i + t)
        (movingSourceEdgeShift (selectedPatchFourierCoord t) ∘ e) =
          sourceRGFixedMarkOutgoingWeight κ s z e := by
      unfold sourceRGFixedMarkOutgoingWeight
      simp only [Function.comp_apply, movingSourceEdgeShift_apply, hAdd, hInv, hRealAdd]
      have hImage : (Set.range (fun i => rgIntegerDisplacement (z i) + rgIntegerDisplacement t) ∪
          Set.range (fun i => rgIntegerDisplacement (selectedPatchFourierCoord (e i).1) +
            rgIntegerDisplacement t)) =
          (fun v => v + rgIntegerDisplacement t) ''
            (Set.range (fun i => rgIntegerDisplacement (z i)) ∪
              Set.range (fun i => rgIntegerDisplacement (selectedPatchFourierCoord (e i).1))) := by
        simp only [Set.image_union, ← Set.range_comp]
        rfl
      rw [hImage, (isometry_add_right (rgIntegerDisplacement t)).diam_image]
    have hCoeff := T.runningSourceTuple_norm_translate_of_markedNorm σ hσ hMarked
      j α z e (selectedPatchFourierCoord t) (fun E => hA E α z)
    rw [hInv] at hCoeff
    by_cases hm : mask α
    · simp only [row, α, z, hm, ite_true, hWeight, hCoeff]
    · simp only [row, α, hm, ite_false]
  have hf : fixed = f ∘ E := by
    funext v
    let t := -(v pivot).2
    have hg : (fun k => (selectedPatchFourierCoord (site k - (v pivot).2), (e k).2)) =
        movingSourceEdgeShift (selectedPatchFourierCoord t) ∘ e := by
      funext k
      simp [sub_eq_add_neg, site, t, hAdd, hInv, movingSourceEdgeShift_apply]
    change row v e = row (fun k => ((v k).1, (v k).2 - (v pivot).2))
      (fun k => (selectedPatchFourierCoord (site k - (v pivot).2), (e k).2))
    rw [hg]
    simpa only [sub_eq_add_neg, t] using (hTranslate v t).symm
  rw [hf]
  refine ⟨?_, ?_⟩
  · rw [E.summable_iff]
    exact (summable_subtype_iff_indicator (s := eligible)
      (f := fun v : I => row v.1.val (fun k => (selectedPatchFourierCoord (v.2 k), (e k).2)))).symm
  · exact (tsum_subtype eligible _).symm.trans (E.tsum_eq f).symm

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

