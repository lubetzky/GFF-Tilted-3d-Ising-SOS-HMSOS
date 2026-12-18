-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeTerminal
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.Transfer.DeletedDeterminantGridCount
import TiltedIsing.Impl.Transfer.DeletedDeterminantCellHaar
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import Mathlib.Tactic

/-! # Bounded active mode array at the native terminal integration -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Transfer Weak51

noncomputable section

/-- On the native support the number of active grid indices is bounded
in terms of the shape cap, the upper stop scale and the inverse chart
bound. The count includes both selected indices and both flavours. -/
theorem physicalT3_nativeTerminalActive_card_le
    {H hi I : ℝ} (hH : 0 < H) (hhi : 0 ≤ hi) (hI : 0 ≤ I) :
    ∃ b : ℕ, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData) (J : ℕ),
      rgTorusShapeNorm T ≤ H → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
      (T.scale : ℝ) * infraredScale (physicalNativeShellChart A).shell J ≤ hi →
      (Finset.univ.filter (fun i : Fin G.modes =>
        nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A i) ≠ 0)).card ≤ b := by
  classical
  let R := 2 * I * hi
  let d := min (Real.pi / (3 * H)) Real.pi
  obtain ⟨b, hb⟩ := exists_nat_gt (4 * ((R + d) / d)^2)
  refine ⟨b, ?_⟩
  intro T G A J hshape hInv hstop
  let D := physicalNativeShellChart A
  let s := infraredScale D.shell J
  let N := (T.scale : ℝ)
  let θ := rgKasteleynModeShift T G.twist
  let grid : Finset FourierTorus := rgMomentumGrid (rgKasteleynModeBasis T.basis) θ
  let p (w : Fin 2) := rgFourierProjection (D.shell.p w)
  let k (i : Fin G.modes) :=
    rgFourierProjection (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  let f (i : Fin G.modes) := ((G.grid i).1, k i)
  let near := grid.filter (fun v => dist v (p 0) ≤ R / N ∨ dist v (p 1) ≤ R / N)
  let active := Finset.univ.filter (fun i : Fin G.modes =>
    nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A i) ≠ 0)
  have hN : 0 < N := by
    change (0 : ℝ) < ((T.scale : ℕ) : ℝ)
    exact_mod_cast T.scale.pos
  have hs : 0 ≤ s := div_nonneg D.shell.dStar.property.le (by positivity)
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) hI) hhi
  have hf : Function.Injective f := by
    intro i j hf
    have hf₁ : (G.grid i).1 = (G.grid j).1 := congrArg (fun x : Fin 2 × FourierTorus => x.1) hf
    have hf₂ := lastMode_actualMomentum_injective T G.twist (congrArg Prod.snd hf)
    exact G.grid.injective (Prod.ext hf₁ (inv_injective hf₂))
  have hsub : active.image f ⊆ (Finset.univ : Finset (Fin 2)) ×ˢ near := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hχ := (Finset.mem_filter.mp hi).2
    let q := physicalT3NativeMomentum G A i
    have hq : ‖q‖ = dist (k i) (p (G.grid i).1) :=
      (physicalT3_nativeGrid_projection_and_distance G D i).2
    have hqBound : ‖q‖ ≤ 2 * ‖A.A.symm.toContinuousLinearMap‖ * s := by
      apply le_of_not_gt
      intro h
      exact hχ ((lastMode_adaptedCutoff_bounds D J q).2.2 h)
    have hDist : dist (k i) (p (G.grid i).1) ≤ R / N := by
      rw [← hq]
      apply (le_div_iff₀ hN).2
      calc
        ‖q‖ * N ≤ (2 * I * s) * N :=
          mul_le_mul_of_nonneg_right
            (hqBound.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hInv (by norm_num)) hs)) hN.le
        _ = 2 * I * (N * s) := by ring
        _ ≤ R := mul_le_mul_of_nonneg_left hstop (mul_nonneg (by norm_num) hI)
    have hk : k i ∈ grid := torusFirstStepActualModeMomentum_mem_rgKasteleynGrid T G.twist _
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hk, ?_⟩⟩
    generalize (G.grid i).1 = w at hDist
    fin_cases w
    · exact Or.inl hDist
    · exact Or.inr hDist
  have hc : (near.card : ℝ) ≤ 2 * ((R + d) / d)^2 :=
    rgMomentumGrid_card_near_two_le (rgKasteleynModeTorus T)
      hH ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) hR θ (p 0) (p 1)
  have hcount : active.card ≤ 2 * near.card := by
    rw [← Finset.card_image_of_injective active hf]
    simpa using Finset.card_le_card hsub
  have hcount' : (active.card : ℝ) ≤ 2 * (near.card : ℝ) := by exact_mod_cast hcount
  change active.card ≤ b
  exact_mod_cast (show (active.card : ℝ) ≤ b from by linarith)

/-- A common simple-zero margin for the native terminal denominator
bounds the rescaled diagonal covariance. The selected entries are
zero by definition, including at their exact zeros. -/
theorem physicalT3_nativeTerminalCovariance_le_of_denominator
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (J : ℕ) (h : Hist J) (selected : Fin 2 → Fin G.modes)
    {H c : ℝ} (hH : 0 < H) (hc : 0 < c)
    (hshape : rgTorusShapeNorm T ≤ H) (hnear : IsPhysicalT3Nearest G A selected)
    (hz : ‖KernelChart.z h‖ ≤ 1 / 4)
    (hDen : ∀ i, i ∉ Finset.univ.image selected →
      nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A i) ≠ 0 →
      c * ‖physicalT3NativeMomentum G A i‖ ≤ ‖physicalT3TerminalDenominator G A J h i‖)
    (i : Fin G.modes) :
    ‖physicalT3TerminalCovariance G A J h selected i i / (T.scale : ℂ)‖ ≤
      (5 * H) / (2 * c * Real.pi) := by
  let q := physicalT3NativeMomentum G A i
  let χ := nativeAdaptedInfraredCutoff A J q
  let D := physicalT3TerminalDenominator G A J h i
  let N := (T.scale : ℝ)
  have hN : 0 < N := by
    change (0 : ℝ) < ((T.scale : ℕ) : ℝ)
    exact_mod_cast T.scale.pos
  change ‖Matrix.diagonal (fun j => if j ∈ Finset.univ.image selected ∨
    nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A j) = 0 then 0
    else (1+KernelChart.z h) * (nativeAdaptedInfraredCutoff A J
      (physicalT3NativeMomentum G A j) : ℂ) / physicalT3TerminalDenominator G A J h j) i i /
        (T.scale : ℂ)‖ ≤ _
  rw [Matrix.diagonal_apply_eq]
  change ‖(if i ∈ Finset.univ.image selected ∨ χ = 0 then 0
    else (1+KernelChart.z h) * (χ : ℂ) / D) / (T.scale : ℂ)‖ ≤ _
  split_ifs with hi
  · rw [zero_div, norm_zero]
    positivity
  · obtain ⟨hNotSelected, hActive⟩ := not_or.mp hi
    have hne : i ≠ selected (G.grid i).1 := fun he =>
      hNotSelected (Finset.mem_image.mpr ⟨(G.grid i).1, Finset.mem_univ _, he.symm⟩)
    have hq := hnear.unselected_norm_ge hH hshape i hne
    have hD : c * (Real.pi / (2 * (H * N))) ≤ ‖D‖ :=
      (mul_le_mul_of_nonneg_left hq hc.le).trans (hDen i hNotSelected hActive)
    have hχ : 0 ≤ χ ∧ χ ≤ 1 :=
      ⟨(lastMode_adaptedCutoff_bounds (physicalNativeShellChart A) J q).1,
        (lastMode_adaptedCutoff_bounds (physicalNativeShellChart A) J q).2.1⟩
    have hNum : ‖(1+KernelChart.z h) * (χ : ℂ)‖ ≤ 5 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχ.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) hχ.2).trans
        ((norm_add_le _ _).trans (by rw [norm_one]; linarith))
    rw [norm_div, norm_div]
    have hnormN : ‖(T.scale : ℂ)‖ = N := by
      rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg hN.le]
    rw [hnormN]
    calc
      _ ≤ ((5 / 4) / (c * (Real.pi / (2 * (H * N))))) / N :=
        div_le_div_of_nonneg_right
          (div_le_div₀ (by norm_num) hNum (by positivity) hD) hN.le
      _ = _ := by
        field_simp
        ring

/-- Enumerate just the nonzero native contractions, followed by the
same ordered selected modes. The discarded entries have a uniform
cardinality bound even if one selected symbol vanishes. -/
theorem physicalT3_nativeTerminalActive_embedding
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (J : ℕ) (h : Hist J) (selected : Fin 2 → Fin G.modes)
    (hinj : Function.Injective selected)
    (hplateau : ∀ w, nativeAdaptedInfraredCutoff A J
      (physicalT3NativeMomentum G A (selected w)) = 1) {b : ℕ}
    (hcard : (Finset.univ.filter (fun i : Fin G.modes =>
        nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A i) ≠ 0)).card ≤ b) :
    let g i := physicalT3TerminalCovariance G A J h selected i i
    ∃ (m : ℕ) (E : Fin (m + 2) ↪ Fin G.modes), m ≤ b ∧
      E ∘ Fin.natAdd m = selected ∧
      (∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) → g i = 0) ∧
      (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (E i)) ≠ 0)
        := by
  classical
  intro g
  let active := Finset.univ.filter (fun i : Fin G.modes => g i ≠ 0)
  let m := active.card
  let f : Fin m ≃ active := (Finset.equivFin active).symm
  let d (i : Fin m) : Fin G.modes := (f i).val
  have hd : Function.Injective d := Subtype.val_injective.comp f.injective
  have hmem (i : Fin m) : g (d i) ≠ 0 := (Finset.mem_filter.mp (f i).property).2
  have hzero (i : Fin G.modes)
      (hi : i ∈ Finset.univ.image selected ∨
        nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A i) = 0) :
      g i = 0 := by
    dsimp only [g, physicalT3TerminalCovariance]
    rw [Matrix.diagonal_apply_eq]
    exact ite_eq_left hi
  have hdisj (i : Fin m) (j : Fin 2) : d i ≠ selected j := by
    intro he
    apply hmem i
    exact hzero (d i) (Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, he.symm⟩))
  let l : Fin m ⊕ Fin 2 → Fin G.modes := Sum.elim d selected
  have hl : Function.Injective l := by
    intro a b hab
    rcases a with i | i <;> rcases b with j | j
    · exact congrArg Sum.inl (hd hab)
    · exact (hdisj i j hab).elim
    · exact (hdisj j i hab.symm).elim
    · exact congrArg Sum.inr (hinj hab)
  let E : Fin (m + 2) ↪ Fin G.modes :=
    ⟨l ∘ finSumFinEquiv.symm, hl.comp finSumFinEquiv.symm.injective⟩
  have hE₀ (i : Fin m) : E (Fin.castAdd 2 i) = d i := by
    change l (finSumFinEquiv.symm (Fin.castAdd 2 i)) = d i
    rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
    rfl
  have hE₁ : E ∘ Fin.natAdd m = selected := by
    funext i
    change l (finSumFinEquiv.symm (Fin.natAdd m i)) = selected i
    rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
    rfl
  have hn : m ≤ b := by
    refine (Finset.card_le_card ?_).trans hcard
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he =>
      (Finset.mem_filter.mp hi).2 (hzero i (Or.inr he))⟩
  refine ⟨m, E, hn, hE₁, ?_, ?_⟩
  · intro i hi
    by_contra hgi
    let a : active := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩⟩
    apply hi
    refine ⟨f.symm a, ?_⟩
    rw [Function.comp_apply, hE₀]
    exact congrArg Subtype.val (f.apply_symm_apply a)
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [hE₀]
      exact fun hz => hmem j (hzero (d j) (Or.inr hz))
    · rw [show E (Fin.natAdd m j) = selected j from congrFun hE₁ j, hplateau]
      exact one_ne_zero

/-- The terminal covariance has a uniform bound in terminal units
when the linear symbol dominates the curvature on its unselected
support. The estimate uses the native half-mesh bound. -/
theorem physicalT3_nativeTerminalCovariance_le_of_curvature
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (J : ℕ) (h : Hist J) (selected : Fin 2 → Fin G.modes)
    {H c : ℝ} (hH : 0 < H) (hc : 0 < c)
    (hshape : rgTorusShapeNorm T ≤ H) (hnear : IsPhysicalT3Nearest G A selected)
    (hz : ‖KernelChart.z h‖ ≤ 1 / 4)
    (hLin : ∀ w q, c * ‖q‖ ≤ ‖linearDispersion A.shell w q‖)
    (hCurv :
      let Z := criticalComplexCumulativeNormalization (physicalShellRatio h) (J-1)
      ∀ i, i ∉ Finset.univ.image selected →
        let q := physicalT3NativeMomentum G A i
        let w := (G.grid i).1
        nativeAdaptedInfraredCutoff A J q ≠ 0 →
        ‖(localDispersion A.shell w q - linearDispersion A.shell w q) / Z‖ ≤
          (1 / 2) * ‖linearDispersion A.shell w q‖)
    (i : Fin G.modes) :
    ‖physicalT3TerminalCovariance G A J h selected i i / (T.scale : ℂ)‖ ≤
      (10 * H) / (c * Real.pi) := by
  have hDen (i : Fin G.modes) (hi : i ∉ Finset.univ.image selected)
      (hiχ : nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A i) ≠ 0) :
      (c / 4) * ‖physicalT3NativeMomentum G A i‖ ≤ ‖physicalT3TerminalDenominator G A J h i‖ := by
    let q := physicalT3NativeMomentum G A i
    let w := (G.grid i).1
    let χ := nativeAdaptedInfraredCutoff A J q
    let L := linearDispersion A.shell w q
    let R := (localDispersion A.shell w q - L) /
      criticalComplexCumulativeNormalization (physicalShellRatio h) (J-1)
    let v := KernelChart.z h * (χ : ℂ)
    have hχ : 0 ≤ χ ∧ χ ≤ 1 :=
      ⟨(lastMode_adaptedCutoff_bounds (physicalNativeShellChart A) J q).1,
        (lastMode_adaptedCutoff_bounds (physicalNativeShellChart A) J q).2.1⟩
    have hv : ‖v‖ ≤ 1/4 := by
      dsimp only [v]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) hχ.2).trans hz
    have hmain : (3/4 : ℝ) * ‖L‖ ≤ ‖(1+v)*L‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [norm_one_add_ge (x := v)]) (norm_nonneg _)
    have htri := norm_sub_le ((1+v)*L + R) R
    rw [add_sub_cancel_right] at htri
    have hcurv : ‖R‖ ≤ (1/2) * ‖L‖ := hCurv i hi hiχ
    change (c / 4) * ‖q‖ ≤ ‖(1+v)*L + R‖
    linarith [hLin w q]
  exact (physicalT3_nativeTerminalCovariance_le_of_denominator G A J h selected hH
    (div_pos hc (by norm_num)) hshape hnear hz hDen i).trans_eq (by
      field_simp
      norm_num)

end

end TiltedIsing.Impl.RG.Packet3
