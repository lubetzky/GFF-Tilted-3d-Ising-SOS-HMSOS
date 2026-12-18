-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionHistoryMass
import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingMass
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialRunningBudget
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
import Mathlib.Tactic

/-! # Joint source offsets of the corrected marked endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- The absolute incoming coefficient of the cutoff correction at
specified ordered source types and with the original colour mask. -/
@[expose] noncomputable def physicalUVCorrectionRelativeChild
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (V : JetKernel p)
    {f m : ℕ} (mask : (Fin f → JetLeg) → Prop) (typ : Fin m → Fin 3)
    (κ s : ℝ) (pivot : Fin f)
    (z : {y : Fin f → JetLeg × Pt // (y pivot).2 = 0} × (Fin m → Pt)) : ℝ :=
  let X := Set.range (fun j => rgIntegerDisplacement (z.1.val j).2) ∪
    Set.range (fun j => rgIntegerDisplacement (z.2 j))
  ‖(s : ℂ) ^ jetWordOrder (fun j => (z.1.val j).1) *
    sourceRGMixedInitialChild w V mask (fun j => (z.1.val j).1)
      (fun j => (z.1.val j).2) (fun j => (selectedPatchFourierCoord (z.2 j), typ j))‖ *
    Real.exp (κ * Real.sqrt (s * Metric.diam X))

/-- The cutoff correction's rooted mass uses the actual untrimmed ordinary
child and the actual marked child. Pin one retained field and
sum every source offset while keeping the joint spatial weight and
the original fermion factorials. §5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalUVCorrection_relativeHistory_mass_le_of_outerBudgets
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
    (owner : Fin m → Fin (r + 1)) (typ : Fin m → Fin 3)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i})
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) :
    let s := infraredScale O.shell 0
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
      sourceRGMixedInitialChild w V (mask i) α x (v ∘ labels i)
    let N (i : Fin (r + 1)) :=
      (∑' z, physicalUVCorrectionRelativeChild w V (mask i) (fun j => typ (labels i j).val) κ s
        ⟨0, by rw [length i]; omega⟩ z) / ((a.words i).length.factorial : ℝ)
    let Z := {z : Fin (q + q + n) → JetLeg × Pt //
      (z ((a.words root).get (pivot root))).2 = 0} × (Fin m → Pt)
    let edge (z : Z) (k : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (z.2 k), typ k)
    let weight (z : Z) := Real.exp (κ * Real.sqrt (s * Metric.diam
      (Set.range (fun k => rgIntegerDisplacement (z.1.val (sourceRetainedBlock q n k)).2) ∪
        Set.range (fun k => rgIntegerDisplacement (z.2 k)))))
    let row (z : Z) :=
      let C := jetKernelOneStepCovariance gc.value (fun k => z.1.val (Fin.castAdd n k))
      let out := jetWordOrder (fun k => (z.1.val (sourceRetainedBlock q n k)).1)
      (s ^ 2) ^ r * weight z * (‖jetKernelOneStepDatumNormalization a *
        ((s : ℂ) ^ out *
          (jetKernelOneStepInputProduct a (fun i α x => K i α x (fun k => edge z k.val)) z.1.val *
            renormalizedVertexBBFChannel a C h.1.val h.2.val))‖ / (n.factorial : ℝ))
    Summable row ∧ (∑' z, row z) ≤ (Cgram * s) ^ (q - h.1.val.toList.length) *
        (∏ _ : {i : Fin (r + 1) // i ≠ root}, Cint * s) * ∏ i, N i := by
  intro s gc w K N Z edge weight row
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
          (fun j => (selectedPatchFourierCoord (z.2 j), typ j.val))‖ *
            Real.exp (κ * Real.sqrt (s * Metric.diam X))
      Summable W ∧ (∑' z, W z) ≤ budget i := by
    intro P Offsets W
    let zero : Fin (a.words i).length := ⟨0, by rw [length i]; omega⟩
    let P₀ := {z : Fin (a.words i).length → JetLeg × Pt // (z zero).2 = 0}
    let O₀ := Fin (count i) → Pt
    let repin : P × Offsets ≃ P₀ × Offsets := sourceRGReanchorFieldOffsets (pivot i) zero
    let reorder : P₀ × Offsets ≃ P₀ × O₀ :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (labels i).symm (Equiv.refl _))
    let E := repin.trans reorder
    let W₀ : P₀ × O₀ → ℝ :=
      physicalUVCorrectionRelativeChild w V (mask i) (fun j => typ (labels i j).val) κ s zero
    have hEq (z : P × Offsets) : W z = W₀ (E z) := by
      let t := -(z.1.val zero).2
      have hFourier (u v : Pt) : selectedPatchFourierCoord (u + v) =
          selectedPatchFourierCoord u + selectedPatchFourierCoord v := by
        ext <;> simp [selectedPatchFourierCoord, add_comm]
      have hadd (u v : Pt) : rgIntegerDisplacement (u + v) =
          rgIntegerDisplacement u + rgIntegerDisplacement v :=
        Prod.ext (Int.cast_add _ _) (Int.cast_add _ _)
      have hF (j : Fin (a.words i).length) :
          (E z).1.val j = ((z.1.val j).1, (z.1.val j).2 + t) := rfl
      have hO (j : Fin (count i)) : (E z).2 j = z.2 (labels i j) + t := by
        change z.2 ((labels i).symm.symm j) - (z.1.val zero).2 = _
        rw [Equiv.symm_symm]
        rfl
      have hX :
          (Set.range (fun j => rgIntegerDisplacement ((E z).1.val j).2) ∪
            Set.range (fun j => rgIntegerDisplacement ((E z).2 j))) =
          (fun v => v + rgIntegerDisplacement t) ''
            (Set.range (fun j => rgIntegerDisplacement (z.1.val j).2) ∪
              Set.range (fun j => rgIntegerDisplacement (z.2 j))) := by
        simp only [hF, hO, hadd, Set.image_union, ← Set.range_comp]
        congr 1
        exact (labels i).surjective.range_comp
          (fun j => rgIntegerDisplacement (z.2 j) + rgIntegerDisplacement t)
      have hCoeff := hTranslate i (fun j => (z.1.val j).1) (fun j => (z.1.val j).2)
        (fun j => (selectedPatchFourierCoord (z.2 j), typ j.val)) t
      dsimp only [W, W₀, physicalUVCorrectionRelativeChild]
      rw [hX, (isometry_add_right _).diam_image]
      simp only [hF, hO, hFourier]
      exact congrArg (· * Real.exp (κ * Real.sqrt (s * Metric.diam
        (Set.range (fun j => rgIntegerDisplacement (z.1.val j).2) ∪
          Set.range (fun j => rgIntegerDisplacement (z.2 j)))))) hCoeff.symm
    have hM := physicalUVCorrection_child_mass_le_of_outerBudgets
      (fun j => typ (labels i j).val) O V w a₀ c ρm hρm B hB hMarked
      G.kappa_nonneg hρ hScale hU hs₁
      (a.words i).length (degree i) (length i) (mask i)
    change Summable W₀ ∧ (∑' z, W₀ z) ≤ _ at hM
    have hBudget : (∑' z, W₀ z) = budget i := by
      dsimp only [budget, N, W₀]
      rw [mul_div_cancel₀ _ (by positivity : ((a.words i).length.factorial : ℝ) ≠ 0)]
    change Summable W ∧ (∑' z, W z) ≤ budget i
    rw [show W = W₀ ∘ E from funext hEq]
    exact ⟨E.summable_iff.mpr hM.1, (E.tsum_eq W₀).le.trans hBudget.le⟩
  obtain ⟨hSum, hBound⟩ := jetKernelOneStep_outgoingAllocation_sum_le_of_childMasses
    (SourceMergerRowBounds.ofRescaled G hpoint) a h root pivot owner typ U hTranslate budget hChild
  let d := ‖jetKernelOneStepDatumNormalization a‖ / (n.factorial : ℝ)
  have eqRow (z : Z) :
      row z = d * ((s ^ 2) ^ r * weight z *
        ‖jetKernelOneStepInputProduct a (fun i α x => U i α x (fun k => edge z k.val)) z.1.val *
          renormalizedVertexBBFChannel a
            (jetKernelOneStepCovariance (sourceRGRescaledPairing gc s).value
              (fun k => z.1.val (Fin.castAdd n k))) h.1.val h.2.val‖) := by
    have he := sourceRGFieldChannel_norm_eq_rescaled gc G.scale_pos a h z.1.val
      (fun i α x => K i α x (fun k => edge z k.val))
    dsimp only at he
    dsimp only [row, d, U, weight]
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
    (∏ _ : {i : Fin (r + 1) // i ≠ root}, Cint * s)
  change F⁻¹ * (A * (F * ∏ i, N i)) = A * ∏ i, N i
  calc
    _ = (F⁻¹ * F) * (A * ∏ i, N i) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hF, one_mul]

end TiltedIsing.Impl.RG.Packet3

