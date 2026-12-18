-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BilinearSector
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import Mathlib.Tactic

/-! # The marked carry after the first field change -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

private theorem physicalT2_sector_replace_positive
    {m : ℕ} (typ : Fin m → Fin 3) (κ ρ s : ℝ)
    (K L : SourceWord → Raw)
    (hEq : ∀ w, w.length = m → K w = L w) :
    correctionSectorRow K typ κ ρ s = correctionSectorRow L typ κ ρ s := by
  funext z
  unfold correctionSectorRow correctionRelativeSourceMass
  rw [hEq _ List.length_ofFn]

private theorem physicalT2_sector_ignore_two
    {m : ℕ} (typ : Fin m → Fin 3) (κ : ℝ) {ρ s : ℝ}
    (hρ : 0 ≤ ρ) (hs : 0 < s) (K L : SourceWord → Raw)
    (h : ∀ w, w.length = m → ∀ k, k ≠ 0 → ∀ a x, K w (k+2) a x = L w (k+2) a x)
    (h2 : Summable (fun z : CorrectionPositiveWord 0 m => correctionSectorRow K typ κ ρ s ⟨0,z⟩))
    (hL : Summable (correctionSectorRow L typ κ ρ s)) :
    Summable (correctionSectorRow K typ κ ρ s) := by
  let Z := {z : Σ k, CorrectionPositiveWord k m | z.1 = 0}
  let f := correctionSectorRow K typ κ ρ s
  let g := correctionSectorRow L typ κ ρ s
  have hf : Summable (fun z : Z => f z.val) := by
    let e : Z ≃ CorrectionPositiveWord 0 m :=
      { toFun := fun z => z.property ▸ z.val.2
        invFun := fun z => ⟨⟨0,z⟩,rfl⟩
        left_inv := by rintro ⟨⟨k,z⟩,hk⟩; cases hk; rfl
        right_inv := fun _ => rfl }
    exact (e.summable_iff.mpr h2).congr (by rintro ⟨⟨k,z⟩,hk⟩; cases hk; rfl)
  have hf' := (summable_subtype_iff_indicator (s := Z) (f := f)).mp hf
  apply (hf'.add hL).of_nonneg_of_le (physicalT2_sectorRow_nonneg _ _ hρ hs)
  intro z
  by_cases hz : z ∈ Z
  · rw [Set.indicator_of_mem hz]
    exact le_add_of_nonneg_right (physicalT2_sectorRow_nonneg _ _ hρ hs z)
  · rw [Set.indicator_of_notMem hz,zero_add]
    unfold correctionSectorRow correctionRelativeSourceMass
    rw [h _ List.length_ofFn z.1 hz]

private theorem physicalT2_localMass_finite
    (e : CoefficientRgEdge) (l : Fin 2 → Fin 2 → ℂ) (κ : ℝ) {s : ℝ} :
    sourceBilinearMass κ s (bilinear e (sourceLocal e l)) < ⊤ := by
  let J := ((Fin 2 → Fin 4) × (Fin 2 → JetMultiIndex)) × (Fin 2 → Pt)
  let row (u : J) := ENNReal.ofReal (s ^ (∑ i, (u.1.2 i).order) *
    jetPositionWeight κ s (sourceBilinearAnchor u.2).val) *
      ‖bilinear e (sourceLocal e l) u.1.1 u.1.2 u.2‖ₑ
  have hz (u : J) (h : u.2 ≠ 0) : row u = 0 := by
    have hB : bilinear e (sourceLocal e l) u.1.1 u.1.2 u.2 = 0 := by
      simp only [bilinear, sourceLocal, liftBilinear, sourceRGRawSector, dite_true, add_sub_cancel_right]
      unfold sourceBilinearAlternating jetKernelOneStepAlternating
      rw [← mul_zero (((2 : ℕ).factorial : ℂ)⁻¹)]
      congr 1
      apply Finset.sum_eq_zero
      intro π _
      have hπ : u.2 ∘ π ≠ 0 := by
        intro hh
        apply h
        funext j
        have he := congrFun hh (π.symm j)
        simpa only [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using he
      have hπ' : (fun x => u.2 (π x)) ≠ 0 := hπ
      simp only [Function.comp_def, hπ', and_false, ite_false, mul_zero]
    simp [row,hB]
  change (∑' u : J, row u) < ⊤
  rw [ENNReal.tsum_prod',tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro a _
  rw [tsum_eq_single (0 : Fin 2 → Pt)]
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top
  · intro x hx
    exact hz (a,x) hx

private theorem physicalT2_bilinear_normalize
    (e : CoefficientRgEdge) (K : Raw) (ζ : ℂ) (κ s : ℝ)
    (h : sourceBilinearMass κ s (bilinear e K) < ⊤) :
    sourceBilinearMass κ s (bilinear e (sourceRGRawNormalize ζ K)) < ⊤ := by
  unfold sourceBilinearMass at h ⊢
  simp only [bilinear,sourceRGRawNormalize,show (2/2 : ℕ) = 1 by decide,pow_one,enorm_mul]
  simp_rw [← mul_left_comm ‖ζ⁻¹‖ₑ,ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top enorm_lt_top h

private theorem physicalT2_bilinear_add
    (e : CoefficientRgEdge) (K L : Raw) (κ s : ℝ)
    (hK : sourceBilinearMass κ s (bilinear e K) < ⊤)
    (hL : sourceBilinearMass κ s (bilinear e L) < ⊤) :
    sourceBilinearMass κ s (bilinear e (sourceRGRawAdd K L)) < ⊤ := by
  unfold sourceBilinearMass at hK hL ⊢
  refine (ENNReal.tsum_le_tsum (fun u => ?_)).trans_lt
    ((ENNReal.tsum_add ..).trans_lt (ENNReal.add_lt_top.mpr ⟨hK,hL⟩))
  rw [← mul_add]
  exact mul_le_mul_right (enorm_add_le _ _) _

/-- The second-shell input bound on every positive ordered sector.
At the singleton's two-field degree the actual remainder and the
finite local insertion supply the mass. All other degrees and words
use the single normalization of their first-shell coefficients. -/
theorem physicalT2_preparedMarkedMass_of_firstShell
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (R : PosWord → Raw)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let C := physicalKernelChart A false
    let D := physicalNativeShellChart A
    let u := PhysicalT2BulkHistory.state A V
    let carry := C.measuredSource u R (fun _ _ _ => 0)
    let U j := C.sourceInput (u j) (carry j).1 (carry j).2
    let W := orderedField (C.pair (u 0).1) (U 0)
    let s := infraredScale C.shell 0
    let ζ := PhysicalT2BulkHistory.divisor A V 0
    (∀ B : SourceBilinearKernel, sourceBilinearMass κ s B < ⊤ →
      sourceBilinearMass κ (s/2) (sourceBilinearF54Remainder D 1 B) < ⊤) →
    1/2 ≤ ‖ζ‖ →
    PhysicalT2SourceCovariant C.p (U 0) →
    (∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow W typ κ ρ s)) →
    ∀ {m : ℕ} (_ : 0 < m) (typ : Fin m → Fin 3),
      Summable (correctionSectorRow (U 1) typ κ (ρ/2) (s/2)) := by
  intro C D u carry U W s ζ hF54 hζ hCov hW m hm typ
  have hs : 0 < s := div_pos C.shell.dStar.property (by positivity)
  let L (w : SourceWord) := sourceRGRawNormalize ζ (W w)
  have hL := (physicalT2_sector_normalize_halfScale W typ hκ hρ hs ζ hζ (hW typ)).1
  have hCarry (e : CoefficientRgEdge) (es : SourceWord) (hle : es ≠ []) :
      U 1 (e::es) = L (e::es) := by
    cases es with
    | nil => exact False.elim (hle rfl)
    | cons b bs =>
      funext n a x
      simp only [U,carry,KernelChart.measuredSource,KernelChart.sourceInput,
        KernelChart.sourceNext,List.cons_ne_nil,and_false,ite_false,sourceRGRawAdd,add_zero,L,W]
      rfl
  by_cases hm1 : m = 1
  · subst m
    let e : CoefficientRgEdge := (0,typ 0)
    have ht : typ = fun _ => e.2 := funext fun i => congrArg typ (Subsingleton.elim i 0)
    have hB : sourceBilinearMass κ s (bilinear e (W [e])) < ⊤ := by
      apply (physicalT2_bilinearMass_iff_sector (hCov.orderedField _) (typ 0) κ hρ hs).mpr
      rw [← ht]
      exact ((summable_sigma_of_nonneg (physicalT2_sectorRow_nonneg W typ hρ.le hs)).mp
        (hW typ)).1 0
    have hR : sourceBilinearMass κ (s/2) (bilinear e (C.sourceR 1 e (W [e]))) < ⊤ := by
      rw [show bilinear e (C.sourceR 1 e (W [e])) =
        sourceBilinearF54Remainder D 1 (bilinear e (W [e])) from physicalT2_sourceRemainder A 0 e _]
      exact hF54 _ hB
    have hBi : sourceBilinearMass κ (s/2) (bilinear e (U 1 [e])) < ⊤ := by
      change sourceBilinearMass κ (s/2) (bilinear e (sourceRGRawAdd
        (sourceRGRawNormalize ζ (C.sourceR 1 e (W [e]))) (sourceLocal e _))) < ⊤
      exact physicalT2_bilinear_add e _ _ _ _
        (physicalT2_bilinear_normalize e _ ζ _ _ hR) (physicalT2_localMass_finite e _ κ)
    have hz := (physicalT2_bilinearMass_iff_sector (physicalT2_secondInput_covariant A V R hCov)
      (typ 0) κ (by positivity : 0 < ρ/2) (half_pos hs)).mp hBi
    rw [← ht] at hz
    refine physicalT2_sector_ignore_two typ κ (by positivity) (half_pos hs)
      (U 1) L ?_ hz hL
    intro w hlen k hk a x
    cases w with
    | nil =>
      simp at hlen
    | cons e' es =>
      cases es with
      | nil =>
        have hne : k+2 ≠ 2 := by omega
        simp only [U,carry,KernelChart.measuredSource,KernelChart.sourceInput,KernelChart.sourceNext,
          KernelChart.sourceR,sourceLocal,liftBilinear,sourceRGRawSector,dite_eq_right hne,
          sourceRGRawNormalize,sourceRGRawAdd,sourceRGRawSub,sub_self,add_zero,L,W,
          true_and, and_true]
        split_ifs <;> simp only [sourceRGRawSector, dite_eq_right hne,add_zero] <;> rfl
      | cons b bs => rw [hCarry _ _ (List.cons_ne_nil _ _)]
  · rw [physicalT2_sector_replace_positive typ κ (ρ/2) (s/2) (U 1) L]
    · exact hL
    · intro w hlen
      cases w with
      | nil => simp at hlen; omega
      | cons e es =>
        apply hCarry
        intro he
        subst es
        simp at hlen
        exact hm1 hlen.symm

end TiltedIsing.Impl.RG.Packet3
