-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocatedFieldHistories
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeProfileMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeRelativeChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocationWord
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation

/-! # Relative incoming masses for retained-field matchings -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3

/-- At a fixed child degree and allocation, the incoming sector envelope
gives ordinary absolute mass at any field pin. The jet labels and
source colours have finite carriers, including at source order zero. -/
theorem routeB_fieldChildMass_of_finiteSectors
    (U : SourceWord → Raw) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hU : ∀ (x : Pt) w n a z,
      ‖U (w.map (fun e => (e.1 + selectedPatchFourierCoord x,e.2))) n a
        (fun j => z j+x)‖ = ‖U w n a z‖)
    (hSector : ∀ {m : ℕ} (col : Fin m → Fin 3), Summable (correctionSectorRow U col κ ρ s))
    {r N m : ℕ} (A : GaussianOccurrenceFamily (Fin r) N) (owner : Fin m → Fin r)
    (v : Fin r) (hf : 2 ≤ (A.words v).length) (pin : Fin (A.words v).length) :
    Summable (fun w : {z : Fin (A.words v).length → JetLeg × Pt // (z pin).2 = 0} ×
      ({l : Fin m // owner l = v} → CoefficientRgEdge) =>
      ‖U ((item5AllocationSlots owner v).map w.2) (A.words v).length
        (Prod.fst ∘ w.1.val) (Prod.snd ∘ w.1.val)‖) := by
  let f := (A.words v).length
  let I := {l : Fin m // owner l = v}
  let Y := {z : Fin f → JetLeg × Pt // (z pin).2 = 0} × (I → CoefficientRgEdge)
  let J := item5AllocationSlots owner v
  let l := J.length
  let slots := item5AllocationSlotsEquiv owner v
  let colors (y : Y) : Fin l → Fin 3 := fun j => (y.2 (slots j)).2
  let row (y : Y) := ‖U (J.map y.2) f (Prod.fst ∘ y.1.val) (Prod.snd ∘ y.1.val)‖
  change Summable row
  apply (Equiv.sigmaFiberEquiv colors).summable_iff.mp
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨?_, Summable.of_finite⟩
  intro col
  let k := f-2
  have hDegree : f = k+2 := by change 2 ≤ f at hf; omega
  let start := Fin.cast hDegree.symm (0 : Fin (k+2))
  have hNonneg (w : Σ n, CorrectionPositiveWord n l) :
      0 ≤ correctionSectorRow U col κ ρ s w := by
    unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hWeight : 0 < ρ^(k+2) * s^(((k+2 : ℕ) : ℝ)/2-2) := by positivity
  have hSlice : Summable (correctionRelativeSourceMass U (0 : Fin (k+2)) col κ s) :=
    (summable_mul_left_iff hWeight.ne').mp
      (((summable_sigma_of_nonneg hNonneg).mp (hSector col)).1 k)
  have hCast := emittedNative_maskedRelativeMass_cast U hDegree (0 : Fin (k+2)) col κ s
    (fun _ => True) (fun _ => True) (fun _ => Iff.rfl) (by simpa only [ite_true] using hSlice)
  have hStart : Summable (correctionRelativeSourceMass U start col κ s) := by
    simpa only [ite_true] using hCast.1
  let E := sourceRGReanchorFieldOffsets (I := Fin f) (J := Fin l) (L := JetLeg) (X := Pt) start pin
  have hPin : Summable (correctionRelativeSourceMass U pin col κ s) := by
    apply E.summable_iff.mp
    exact hStart.congr fun w => (correctionRelativeSourceMass_reanchor U hU start pin col κ s w).symm
  let X := {y : Y // colors y = col}
  let decode (y : X) : CorrectionRetainedWord pin l :=
    (y.val.1, fun j => anchor (y.val.2 (slots j)))
  have hDecode : Function.Injective decode := by
    intro y z h
    apply Subtype.ext
    refine Prod.ext (congrArg (fun u => u.1) h) ?_
    funext i
    obtain ⟨j,rfl⟩ := slots.surjective i
    have hAnchor := congrFun (congrArg Prod.snd h) j
    have hy := congrFun y.property j
    have hz := congrFun z.property j
    rw [← item5SourceAt_reconstruct (y.val.2 (slots j)), ← item5SourceAt_reconstruct (z.val.2 (slots j))]
    exact congrArg₂ item5SourceAt hAnchor (hy.trans hz.symm)
  let C := ∑ a : Fin f → JetLeg, (f.factorial : ℝ) / s ^ jetWordOrder a
  refine ((hPin.comp_injective hDecode).mul_right C).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun y => ?_
  let w := decode y
  let a := Prod.fst ∘ w.1.val
  have hWord : J.map y.val.2 =
      List.ofFn (fun j : Fin l => (selectedPatchFourierCoord (w.2 j), col j)) := by
    rw [← List.ofFn_getElem_eq_map J y.val.2]
    apply congrArg List.ofFn
    funext j
    change y.val.2 (slots j) = _
    have hCol := congrFun y.property j
    change (y.val.2 (slots j)).2 = col j at hCol
    rw [← hCol]
    exact (item5SourceAt_reconstruct _).symm
  have hRatio : (f.factorial : ℝ) / s ^ jetWordOrder a ≤ C :=
    Finset.single_le_sum (f := fun b => (f.factorial : ℝ) / s ^ jetWordOrder b)
      (fun _ _ => by positivity) (Finset.mem_univ a)
  have hExp : 1 ≤ Real.exp (κ * Real.sqrt (s * Metric.diam
      (Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ w.1.val) ∪
       Set.range (rgIntegerDisplacement ∘ w.2)))) := Real.one_le_exp (by positivity)
  have hNorm : 0 ≤ correctionRelativeSourceMass U pin col κ s w := by
    unfold correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  change row y.val ≤ correctionRelativeSourceMass U pin col κ s w * C
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hRatio hNorm)
  unfold row correctionRelativeSourceMass correctionRetainedWordWeight
  rw [hWord, mul_right_comm]
  change ‖_‖ ≤ (_ * _ / (f.factorial : ℝ) * ((f.factorial : ℝ) / s ^ jetWordOrder a)) * ‖_‖
  have hPower : s ^ jetWordOrder a ≠ 0 := pow_ne_zero _ hs.ne'
  have hFac : (f.factorial : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_comm, mul_right_comm (s ^ jetWordOrder a), mul_comm (s ^ jetWordOrder a) (f.factorial : ℝ),
    mul_comm ((f.factorial : ℝ) * s ^ jetWordOrder a) (Real.exp _),
    mul_div_cancel_right₀ _ (mul_ne_zero hFac hPower)]
  exact le_mul_of_one_le_left (norm_nonneg _) hExp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
