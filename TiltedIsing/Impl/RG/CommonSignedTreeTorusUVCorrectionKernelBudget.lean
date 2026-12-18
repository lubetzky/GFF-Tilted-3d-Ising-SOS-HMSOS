-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionKernelMass
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionOrderedHistory
import Mathlib.Tactic

/-! # Relative-source budgets for the corrected first native input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

private theorem correctionRetainedWordWeight_le_of_le
    {n m : ℕ} {pin : Fin n} (z : CorrectionRetainedWord pin m)
    {κ s t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hts : t ≤ s) :
    correctionRetainedWordWeight κ t z ≤ correctionRetainedWordWeight κ s z := by
  unfold correctionRetainedWordWeight
  dsimp only
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul (pow_le_pow_left₀ ht hts _) _ (Real.exp_nonneg _)
    (pow_nonneg (ht.trans hts) _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hts Metric.diam_nonneg)) hκ

private theorem correctionEngineering_half_le
    (f : ℕ) {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s) :
    ρ ^ f * (s/2) ^ ((f : ℝ)/2-2) ≤ 4 * ((s^2)⁻¹ * ρ^f * (Real.sqrt s)^f) := by
  rw [← initialOutgoingEngineering_eq f (div_pos hs (by positivity))]
  have h : ((s/2)^2)⁻¹ = 4 * (s^2)⁻¹ := by
    field_simp
    norm_num
  rw [h]
  have hsqrt : (Real.sqrt (s/2))^f ≤ (Real.sqrt s)^f :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) _
  calc
    _ ≤ 4 * (s^2)⁻¹ * ρ^f * (Real.sqrt s)^f :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = _ := by ring

private theorem physicalUVCorrection_carryDegree_le_of_markedNorm
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hw : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hV : V.FiniteAt κ ρ (infraredScale O.shell 0))
    {m : ℕ} (hm : 0 < m) (typ : Fin m → Fin 3) (n : ℕ) :
    let s := infraredScale O.shell 0
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let row := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
    Summable row ∧ (∑' z, row z) ≤ sourceRGInitialMarkedChildBudget c σ B (n+2) m /
      ((n+2).factorial : ℝ) := by
  intro s U row
  have hs : 0 < s := div_pos O.shell.dStar.property (by positivity)
  let M := physicalUVCorrectionRelativeChild w V (fun _ => True) typ κ s (0 : Fin (n+2))
  have he (z : CorrectionPositiveWord n m) :
      M z = ((n+2).factorial : ℝ) * row z := by
    let e (i : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (z.2 i), typ i)
    let α := Prod.fst ∘ z.1.val
    let x := Prod.snd ∘ z.1.val
    have h := mixedInitialChild_eq_orderedWord w V (fun _ => True) α x e (List.ofFn e) rfl
    dsimp only at h
    simp only [ite_true] at h
    unfold M physicalUVCorrectionRelativeChild row correctionRelativeSourceMass correctionRetainedWordWeight
    change ‖(s : ℂ)^jetWordOrder α * sourceRGMixedInitialChild w V (fun _ => True) α x e‖ *
      Real.exp _ = _
    rw [h, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
    simp only [Function.comp_def]
    have hf : ((n+2).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rfl
  have hc := physicalUVCorrection_child_mass_le_of_outerBudgets typ O V w a c σ hσ B hB hw
    hκ hρ hScale hV hs₁ (n+2) n rfl (fun _ => True)
  have hc' : Summable M ∧ (∑' z, M z) ≤ sourceRGInitialMarkedChildBudget c σ B (n+2) m := by
    dsimp only at hc
    rw [ite_eq_right hm.ne'] at hc
    exact hc
  rw [show M = _ from funext he] at hc'
  have hf : 0 < ((n+2).factorial : ℝ) := by positivity
  refine ⟨(summable_mul_left_iff hf.ne').mp hc'.1, ?_⟩
  rw [tsum_mul_left] at hc'
  exact (le_div_iff₀' hf).mpr hc'.2

private theorem correctionSector_half_le
    (U : SourceWord → Raw) {m n : ℕ} (typ : Fin m → Fin 3)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (z : CorrectionPositiveWord n m) :
    correctionSectorRow U typ κ ρ (s/2) ⟨n,z⟩ ≤
      (4 * ((s^2)⁻¹ * ρ^(n+2) * (Real.sqrt s)^(n+2))) *
        correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s z := by
  have hW := correctionRetainedWordWeight_le_of_le z hκ
    (div_nonneg hs.le (by positivity : (0 : ℝ) ≤ 2)) (show s/2 ≤ s by linarith)
  have hF := correctionEngineering_half_le (n+2) hρ hs
  unfold correctionSectorRow correctionRelativeSourceMass
  dsimp only
  apply mul_le_mul hF (mul_le_mul_of_nonneg_right hW (norm_nonneg _)) _ (by positivity)
  exact mul_nonneg (by unfold correctionRetainedWordWeight; positivity) (norm_nonneg _)

private theorem correctionSector_nonneg
    (U : SourceWord → Raw) {m : ℕ} (typ : Fin m → Fin 3)
    (κ : ℝ) {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (z : Σ n, CorrectionPositiveWord n m) :
    0 ≤ correctionSectorRow U typ κ ρ s z := by
  unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
  positivity

private theorem summable_weightedSigma_of_degreeBound {I : Type*} {J : I → Type*}
    (R : (i : I) → J i → ℝ) (row : (i : I) → J i → ℝ)
    (scale F : I → ℝ) (hScale : ∀ i, 0 ≤ scale i)
    (hR : ∀ i z, 0 ≤ R i z) (hLe : ∀ i z, R i z ≤ scale i * row i z)
    (hMajor : Summable (fun i => scale i * F i))
    (hRow : ∀ i, Summable (row i) ∧ (∑' z, row i z) ≤ F i) :
    Summable (fun u : Σ i, J i => R u.1 u.2) := by
  have hRS (i) : Summable (R i) :=
    ((hRow i).1.mul_left (scale i)).of_nonneg_of_le (hR i) (hLe i)
  have hRT : Summable fun i => ∑' z, R i z := hMajor.of_nonneg_of_le
    (fun i => tsum_nonneg (hR i)) (fun i => by
      refine ((hRS i).tsum_le_tsum (hLe i) ((hRow i).1.mul_left _)).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hRow i).2 (hScale i))
  exact (summable_sigma_of_nonneg (fun u => hR u.1 u.2)).mpr ⟨hRS,hRT⟩

private theorem correctionSector_summable_of_outerDegreeMass
    (U : SourceWord → Raw) {m : ℕ} (typ : Fin m → Fin 3)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (F : ℕ → ℝ) :
    let scale (n : ℕ) := 4 * ((s^2)⁻¹ * ρ^(n+2) * (Real.sqrt s)^(n+2))
    let row (n : ℕ) := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
    Summable (fun n => scale n * F n) →
    (∀ n, Summable (row n) ∧ (∑' z, row n z) ≤ F n) →
    Summable (correctionSectorRow U typ κ ρ (s/2)) := by
  intro scale row hMajor hrow
  let R (n : ℕ) (z : CorrectionPositiveWord n m) := correctionSectorRow U typ κ ρ (s/2) ⟨n,z⟩
  have hR (n) (z) : 0 ≤ R n z :=
    correctionSector_nonneg U typ κ hρ.le (div_nonneg hs.le (by positivity)) ⟨n,z⟩
  have hle (n) (z) : R n z ≤ scale n * row n z :=
    correctionSector_half_le U typ hκ hρ.le hs z
  exact summable_weightedSigma_of_degreeBound R row scale F
    (fun n => by unfold scale; positivity) hR hle hMajor hrow

/-- The no-contraction carry on the same relative carrier as the
other correction roots, with all positive retained degrees summed.
The marked norm establishes the geometric degree majorant without
a cutoff on field degree. -/
theorem physicalUVCorrection_carrySector_summable_of_markedNorm
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hw : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hV : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (hd : 2 * ρ * Real.sqrt (infraredScale O.shell 0) / min 1 c.val < 1)
    {m : ℕ} (hm : 0 < m) (typ : Fin m → Fin 3) :
    let s := infraredScale O.shell 0
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    Summable (correctionSectorRow U typ κ ρ (s/2)) := by
  intro s U
  have hs : 0 < s := div_pos O.shell.dStar.property (by positivity)
  let F (n : ℕ) := sourceRGInitialMarkedChildBudget c σ B (n+2) m / ((n+2).factorial : ℝ)
  let major (n : ℕ) := 4 * ((s^2)⁻¹ * ρ^(n+2) * (Real.sqrt s)^(n+2)) * F n
  let b := 2 * ρ * Real.sqrt s / min 1 c.val
  have hb : 0 ≤ b := div_nonneg (by positivity) (le_min zero_le_one c.property.le)
  have hMajor : Summable major := by
    have he (n : ℕ) : major n = (16 * B.toReal * (s^2)⁻¹ * ((σ : ℝ)⁻¹)^m) * b^(n+2) := by
      unfold major F
      rw [initialMarkedChildBudget_div_factorial c σ hσ B]
      simp only [b, div_eq_mul_inv, mul_pow]
      ring
    have hGeom : Summable (fun n : ℕ => b^(n+2)) :=
      (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one hb hd)
    exact (hGeom.mul_left (16 * B.toReal * (s^2)⁻¹ * ((σ : ℝ)⁻¹)^m)).congr
      (fun n => (he n).symm)
  let row (n : ℕ) (z : CorrectionPositiveWord n m) := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s z
  have hrow (n : ℕ) : Summable (row n) ∧ (∑' z, row n z) ≤ F n :=
    physicalUVCorrection_carryDegree_le_of_markedNorm O V w a c σ hσ B hB hw
      hκ hρ hs₁ hScale hV hm typ n
  exact correctionSector_summable_of_outerDegreeMass U typ hκ hρ hs F hMajor hrow

/-- The entire corrected marked input has summable relative mass in
native engineering units at each positive source order. The carry and
every contracted order are evaluated on the same compensated outer
polynomial before signed assembly. -/
theorem physicalNativeUVBulkSource_sectorMass_summable_of_outerBudgets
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
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤) (hmax : B ≤ Bmax) :
    let s := infraredScale O.shell 0
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 →
    2 * ρ * Real.sqrt s / min 1 c.val < 1 →
    (Cint / Cgram) * (V.normAt κ ρ s).toReal ≤ 1/4 →
    ∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
      let U : SourceWord → Raw := fun e => match e with
        | [] => V.value
        | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
      Summable (correctionSectorRow (physicalNativeUVBulkSource O U) typ κ ρ (s/2)) := by
  intro s w a τ ha haτ hDegree hSmall m hm typ U
  let types (j : ℕ) : Fin j → Fin 3 := fun i =>
    if h : j = m then typ (Fin.cast h i) else 0
  have htypes : types m = typ := by funext i; simp [types]
  obtain ⟨R₁,hR₁,_,h1⟩ := physicalUVCorrection_allocatedUnary_summable_of_outerBudgets
    Q Kf L M sites y O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU Bmax hBmax hmax
    ha haτ hDegree hSmall
  obtain ⟨R₂,hR₂,_,h2⟩ := physicalUVCorrection_allocatedBranching_summable_of_outerBudgets
    Q Kf L M sites y O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU Bmax hBmax hmax
    ha haτ hDegree hSmall
  have hS := ((h1 types).comp_injective (i := fun d : JetKernelOneStepCanonicalSelfIndex => (d,m))
    (fun _ _ h => congrArg Prod.fst h))
  have hB' := ((h2 types).comp_injective
    (i := fun u : Σ k : ℕ, JetKernelOneStepColorDatum (k+2) => ⟨u.1,u.2,m⟩)
    (fun _ _ h => congrArg (fun u : Σ k : ℕ, JetKernelOneStepColorDatum (k+2) × ℕ =>
      (⟨u.1,u.2.1⟩ : Σ k : ℕ, JetKernelOneStepColorDatum (k+2))) h))
  apply physicalNativeUVBulkSource_sectorMass_summable_of_datumSums O V w κ hρ typ
  · exact physicalUVCorrection_carrySector_summable_of_markedNorm O V w a₀ c ρm hρm
      B hB hMarked G.kappa_nonneg hρ hs₁ hScale hU hDegree hm typ
  · intro r d
    exact physicalUVCorrection_allocatedDatumRow_summable_of_outerBudgets Q Kf L M sites y
      O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d typ
  · apply (summable_mul_right_iff (pow_pos hR₁ m).ne').mp
    exact hS.congr (fun i => by change _ * R₁^m = _; rw [htypes])
  · apply (summable_mul_right_iff (pow_pos hR₂ m).ne').mp
    exact hB'.congr (fun i => by change _ * R₂^m = _; rw [htypes])

end TiltedIsing.Impl.RG.Packet3

