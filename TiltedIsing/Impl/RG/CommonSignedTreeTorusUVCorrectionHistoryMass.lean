-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionChildMass
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFieldChannel
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
import Mathlib.Tactic

/-! # Weighted field histories of the bulk cutoff correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- A contracted field history of the actual outer-to-native pairing
has an absolute bound at a fixed labelled source allocation. Its
children use the compensated untrimmed ordinary input and the marked
first-step input on the same split. Both the outgoing jet weight and
the joint field–source diameter survive. The field factorials match
the original datum normalization. This estimate also treats a
one-vertex self-contraction. §5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalUVCorrection_history_mass_le_of_outerBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L M sites y) a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (degree : Fin (r + 1) → ℕ)
    (length : ∀ i, (a.words i).length = degree i + 2)
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i})
    (rootMark : Fin m) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val) :
    let s := infraredScale O.shell 0
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
      sourceRGMixedInitialChild w V (mask i) α x (v ∘ labels i)
    let N (i : Fin (r + 1)) :=
      if count i = 0 then
        (V.maskedDegreeNorm κ s (degree i) (fun α => mask i (fun j => α (Fin.cast (length i) j)))).toReal
      else sourceRGInitialMarkedChildBudget c ρm B (a.words i).length (count i) / (a.words i).length.factorial
    let points (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      Set.range (fun k => rgIntegerDisplacement (z (sourceRetainedBlock q n k)).2) ∪
        Set.range (fun k => rgIntegerDisplacement (selectedPatchFourierCoord (e k).1))
    let weight (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      Real.exp (κ * Real.sqrt (s * Metric.diam (points z)))
    let row (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      let C := jetKernelOneStepCovariance gc.value
        (fun k => z (Fin.castAdd n k))
      let out := jetWordOrder (fun k => (z (sourceRetainedBlock q n k)).1)
      (s ^ 2) ^ r * weight z * (‖jetKernelOneStepDatumNormalization a *
        ((s : ℂ) ^ out *
          (jetKernelOneStepInputProduct a (fun i α x => K i α x (fun k => e k.val)) z *
            renormalizedVertexBBFChannel a C h.1.val h.2.val))‖ / (n.factorial : ℝ))
    Summable row ∧ (∑' z, row z) ≤
      (Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s) * ∏ i, N i := by
  intro s gc w K N points weight row
  let pivot (i : Fin (r + 1)) : Fin (a.words i).length := ⟨0, by have := length i; omega⟩
  let U (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → Pt) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
    (s : ℂ) ^ jetWordOrder α * K i α x v
  have hTranslate (i) (α) (x) (v) (t : ℤ × ℤ) :
      ‖U i α (fun j => x j + t)
        (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ = ‖U i α x v‖ := by
    dsimp only [U, K, sourceRGMixedInitialChild]
    simp only [norm_mul]
    apply congrArg (‖(s : ℂ) ^ jetWordOrder α‖ * ·)
    split_ifs with hmask hempty
    · rw [V.translate]
      simp only [norm_mul, renormalizedLatticeCharacter_norm, mul_one]
    · have ht : selectedPatchFourierCoord (selectedPatchFourierCoord t) = t := by
        ext <;> simp [selectedPatchFourierCoord]
      simpa only [ht, Function.comp_def, w] using
        norm_movingFirstStepSourceTupleReadout_translate Q Kf L M sites y a₀ c ρm hρm
          (hMarked.trans_lt hB) O.shell.p (a.words i).length α x (v ∘ labels i)
          (selectedPatchFourierCoord t)
    · rfl
  let budget (i : Fin (r + 1)) := ((a.words i).length.factorial : ℝ) * N i
  have hChild (i : Fin (r + 1)) :
      let P := {z : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
      let Offsets := {j : Fin m // owner j = i} → ℤ × ℤ
      let W (z : P × Offsets) :=
        let X := Set.range (fun j => rgIntegerDisplacement (z.1.val j).2) ∪
          Set.range (fun j => rgIntegerDisplacement (z.2 j))
        ‖U i (fun j => (z.1.val j).1) (fun j => (z.1.val j).2)
          (fun j => (selectedPatchFourierCoord (z.2 j), (e j.val).2))‖ *
            Real.exp (κ * Real.sqrt (s * Metric.diam X))
      Summable W ∧ (∑' z, W z) ≤ budget i := by
    intro P Offsets W
    let O₀ := Fin (count i) → ℤ × ℤ
    let E : (P × Offsets) ≃ (P × O₀) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (labels i).symm (Equiv.refl _))
    let W₀ (z : P × O₀) :=
      let X := Set.range (fun j => rgIntegerDisplacement (z.1.val j).2) ∪
        Set.range (fun j => rgIntegerDisplacement (z.2 j))
      ‖(s : ℂ) ^ jetWordOrder (fun j => (z.1.val j).1) *
        sourceRGMixedInitialChild w V (mask i) (fun j => (z.1.val j).1)
          (fun j => (z.1.val j).2)
          (fun j => (selectedPatchFourierCoord (z.2 j), (e ((labels i j).val)).2))‖ *
            Real.exp (κ * Real.sqrt (s * Metric.diam X))
    have hEq (z : P × Offsets) : W z = W₀ (E z) := by
      have hRange : Set.range (fun j => rgIntegerDisplacement ((E z).2 j)) =
          Set.range (fun j => rgIntegerDisplacement (z.2 j)) := by
        change Set.range ((fun j => rgIntegerDisplacement (z.2 j)) ∘ (labels i).symm.symm) = _
        rw [Equiv.symm_symm]
        exact (labels i).surjective.range_comp _
      have hFirst : (E z).1 = z.1 := rfl
      have hSecond (j : Fin (count i)) : (E z).2 j = z.2 (labels i j) := by
        change z.2 ((labels i).symm.symm j) = _
        rw [Equiv.symm_symm]
      dsimp only [W, W₀, U, K, Function.comp_def]
      rw [hRange, hFirst]
      simp only [hSecond]
    have hM := physicalUVCorrection_child_mass_le_of_outerBudgets
      (fun j => (e ((labels i j).val)).2) O V w a₀ c ρm hρm B hB hMarked
      G.kappa_nonneg hρ hScale hU hs₁
      (a.words i).length (degree i) (length i) (mask i)
    change Summable W₀ ∧ (∑' z, W₀ z) ≤ _ at hM
    have hBudget : (∑' z, W₀ z) ≤ budget i := by
      refine hM.2.trans_eq ?_
      dsimp only [budget, N]
      split_ifs
      · rfl
      · have hn : ((a.words i).length.factorial : ℝ) ≠ 0 := by positivity
        field_simp
    change Summable W ∧ (∑' z, W z) ≤ budget i
    rw [show W = W₀ ∘ E from funext hEq]
    exact ⟨E.summable_iff.mpr hM.1, (E.tsum_eq W₀).trans_le hBudget⟩
  obtain ⟨hSum, hBound⟩ := jetKernelOneStep_sourceAllocation_sum_le_of_childMasses_and_outputWeight
    (SourceMergerRowBounds.ofRescaled G hpoint) a h root pivot owner e rootMark hr pins mark hm
    U hTranslate weight (fun _ => Real.exp_nonneg _) (fun z X hX hfld hsrc => by
      have hsub : points z ⊆ ⋃ i, X i := by
        rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact Set.mem_iUnion.mpr ⟨_, hfld _⟩
        · exact hsrc k
      have hdiam := Metric.diam_mono hsub (Set.finite_iUnion hX).isBounded
      have hω : weight z ≤ Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left hdiam G.scale_pos.le)) G.kappa_nonneg)
      exact hω.trans (jetKernelOneStep_childUnionWeight_le_of_childMarks a h root
        (fun k => (z k).2) X hfld κ s G.kappa_nonneg G.scale_pos.le))
    budget hChild
  let d := ‖jetKernelOneStepDatumNormalization a‖ / (n.factorial : ℝ)
  have eqRow (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
      row z = d * ((s ^ 2) ^ r * weight z *
        ‖jetKernelOneStepInputProduct a (fun i α x => U i α x (fun k => e k.val)) z *
          renormalizedVertexBBFChannel a
            (jetKernelOneStepCovariance (sourceRGRescaledPairing gc s).value
              (fun k => z (Fin.castAdd n k))) h.1.val h.2.val‖) := by
    have he := sourceRGFieldChannel_norm_eq_rescaled gc G.scale_pos a h z
      (fun i α x => K i α x (fun k => e k.val))
    dsimp only at he
    dsimp only [row, d, U]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.scale_pos, he]
    ring
  rw [show row = _ from funext eqRow]
  refine ⟨hSum.mul_left d, ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hBound (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_
  let F : ℝ := ∏ i, ((a.words i).length.factorial : ℝ)
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hd : ‖jetKernelOneStepDatumNormalization a‖ / (n.factorial : ℝ) = F⁻¹ := by
    simpa only [F, mul_one, norm_one, one_div] using jetKernelOneStep_datum_normalization_norm a (1 : ℂ)
  rw [hd, show (∏ i, budget i) = F * ∏ i, N i from
    Finset.prod_mul_distrib]
  let A := (Cgram * s) ^ (q - h.1.val.toList.length) *
    ((∏ _ ∈ pins, Cpoint * s ^ 3) *
      ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s)
  change F⁻¹ * (A * (F * ∏ i, N i)) = A * ∏ i, N i
  calc
    _ = (F⁻¹ * F) * (A * ∏ i, N i) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hF, one_mul]

end TiltedIsing.Impl.RG.Packet3

