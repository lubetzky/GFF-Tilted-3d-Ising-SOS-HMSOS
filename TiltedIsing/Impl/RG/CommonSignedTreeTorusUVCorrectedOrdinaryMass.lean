-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedColumnMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedLifts
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusPeriodGeometry
import TiltedIsing.Impl.RG.JetKernelOneStepInputMass
import TiltedIsing.Impl.RG.JetKernelSeries
import Mathlib.Tactic

/-! # The corrected ordinary child in counted shell units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal

/-- The untrimmed corrected ordinary endpoint has the summed bound
of its actual rooted expansion at the native scale. -/
theorem physicalNativeUVBulkKernel_normAt_le_of_outerNorm
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    {κ b c₁ cΓ x : ℝ}
    (P : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ (infraredScale O.shell 0) c₁ cΓ)
    (hb : 0 < b) (hreserve : (2 : ℝ) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hV : V.normAt κ b (infraredScale O.shell 0) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (physicalNativeUVBulkKernel O V).normAt κ b (infraredScale (movingNativeChart O).shell 0) ≤
      ENNReal.ofReal ((6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b)^2) * x) := by
  have ⟨hEq, hMass⟩ := physicalNativeUVBulkKernel_roots_of_outerNorm O V P hb hreserve hx hV hsmall
  rw [← hEq]
  exact (JetKernel.tsum_normAt_le _ _ _ _).trans hMass

private theorem childSubword_empty {r : ℕ} (w : SourceWord) (owner : Fin w.length → Fin r)
    (i : Fin r) (hi : i ∉ Finset.univ.image owner) :
    subword w owner i = [] := by
  unfold subword
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  have hj : owner j ≠ i := fun h => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
  simp [hj]

/-- The empty allocation of the corrected endpoint retains its colour
mask, jet powers, field factorial and the ordinary dimensionless bound.
The pivot may be any original occurrence of this child. The twisted
phases have unit norm and consume no reserve. -/
theorem physicalNativeUVOrdinaryChild_mass_le_of_normAt
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p) (U₀ : SourceWord → Raw)
    (hU₀ : U₀ [] = V.value)
    {κ b M : ℝ} (hb : 0 < b) (hM₀ : 0 ≤ M)
    (hM : (physicalNativeUVBulkKernel O V).normAt κ b
      (infraredScale (movingNativeChart O).shell 0) ≤ ENNReal.ofReal M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (τ : Fin 2 → AddChar Pt ℂ) (hτ : ∀ v z, ‖τ v z‖ = 1)
    (e : SourceWord) (owner : Fin e.length → Fin r)
    (i : Fin r) (hi : i ∉ Finset.univ.image owner)
    (d : ℕ) (hd : (a.words i).length = d+2) (pivot : Fin (a.words i).length) :
    let s := infraredScale (movingNativeChart O).shell 0
    let U := physicalNativeUVBulkSource O U₀
    let Y := {y : Fin (a.words i).length → JetLeg × Pt // (y pivot).2 = 0}
    let F (y : Y) := (jetPositionWeight κ s (Prod.snd ∘ y.val) : ℂ) *
      ((s : ℂ) ^ (∑ j, (y.val j).1.2.order) *
        markedLiftedChild a mask τ U e owner i (Prod.fst ∘ y.val) (Prod.snd ∘ y.val))
    Summable (fun y => ‖F y‖) ∧
      (∑' y, ‖F y‖) ≤ M * s^2 / (b * Real.sqrt s) ^ (a.words i).length := by
  intro s U Y F
  let W := physicalNativeUVBulkKernel O V
  have hs : 0 < s := div_pos (movingNativeChart O).shell.dStar.property (by positivity)
  have hW : W.FiniteAt κ b s := hM.trans_lt ENNReal.ofReal_lt_top
  have hnil : U (subword e owner i) = W.value := by
    rw [childSubword_empty e owner i hi]
    exact physicalNativeUVBulkSource_nil O V U₀ hU₀
  let c : ℂ := (((a.words i).length.factorial : ℂ)⁻¹)
  let mask' (α : Fin (d+2) → JetLeg) := mask i (fun j => α (Fin.cast hd j))
  let u (y : Y) :=
    let α := Prod.fst ∘ y.val
    let x := Prod.snd ∘ y.val
    ((s ^ 2)⁻¹ * jetPositionWeight κ s x) *
      ‖if mask i α then c * (W.rescaleJets s).value (a.words i).length α x else 0‖
  have hu : Summable u ∧ (∑' y, u y) =
      ((s ^ 2)⁻¹ * ‖c‖) * (a.words i).length.factorial * (W.maskedDegreeNorm κ s d mask').toReal :=
    hW.masked_joint_of_length hb hs _ d hd pivot c (mask i)
  have hfactor : ‖c‖ * ((a.words i).length.factorial : ℝ) = 1 := by
    dsimp only [c]
    rw [norm_inv, Complex.norm_natCast, inv_mul_cancel₀ (by positivity)]
  have hfact := hu.2
  rw [show (s^2)⁻¹ * ‖c‖ * ((a.words i).length.factorial : ℝ) =
    (s^2)⁻¹ * (‖c‖ * ((a.words i).length.factorial : ℝ)) from mul_assoc _ _ _, hfactor, mul_one] at hfact
  have hpt (y : Y) : ‖F y‖ = s^2 * u y := by
    have hphase (j : Fin (a.words i).length) :
        ‖(if (y.val j).1.1.val % 2 = 0 then (τ (infraredLabelFlavor (y.val j).1.1))⁻¹
          else τ (infraredLabelFlavor (y.val j).1.1)) (y.val j).2‖ = 1 := by
      split_ifs
      · rw [AddChar.inv_apply, hτ]
      · exact hτ _ _
    simp only [F, u, markedLiftedChild, sourceRGRawMaskedInput, Function.comp_apply, hnil,
      JetKernel.rescaleJets, c, jetWordOrder, norm_mul, norm_pow, norm_prod, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    have hpos : 0 ≤ jetPositionWeight κ s (Prod.snd ∘ y.val) := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hpos]
    simp only [hphase, Finset.prod_const_one, mul_one]
    split_ifs
    · simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
      field_simp [hs.ne']
    · simp
  simp_rw [hpt]
  refine ⟨hu.1.mul_left _, ?_⟩
  rw [tsum_mul_left, hfact, ← mul_assoc, mul_inv_cancel₀ (by positivity : s^2 ≠ 0), one_mul]
  let weight := b ^ (d+2) * s ^ ((d + 2 : ℝ) / 2 - 2)
  have hw : 0 < weight := by unfold weight; positivity
  have hm : ENNReal.ofReal weight * W.maskedDegreeNorm κ s d mask' ≤ ENNReal.ofReal M := by
    apply le_trans (mul_le_mul_right (W.maskedDegreeNorm_le κ s d mask') _)
    refine le_trans ?_ hM
    change ENNReal.ofReal weight * W.degreeNorm κ s d ≤ W.normAt κ b s
    unfold weight JetKernel.normAt
    exact ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal (b ^ (n+2) * s ^ ((n+2 : ℝ)/2-2)) *
      W.degreeNorm κ s n) d
  have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le] at hm'
  have hweight : weight = (b * Real.sqrt s) ^ (a.words i).length / s^2 := by
    rw [hd, mul_pow]
    unfold weight
    rw [Real.rpow_sub hs]
    have hroot : s ^ ((d+2 : ℝ) / 2) = Real.sqrt s ^ (d+2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le]
      congr 1
      push_cast
      ring
    rw [hroot, Real.rpow_two]
    ring
  rw [hweight] at hm'
  rw [ENNReal.toReal_ofReal hM₀] at hm'
  apply (le_div_iff₀ (by positivity)).2
  exact (mul_le_mul_of_nonneg_right hm' (sq_nonneg s)).trans_eq' (by field_simp [hs.ne'])

end TiltedIsing.Impl.RG.Packet3

