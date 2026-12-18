-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourcePrefixBerezin
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourcePrefixBerezin
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceShellReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalConnected
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import all TiltedIsing.Impl.RG.DiracParityFullQuartic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalBerezin
import Mathlib.Tactic

/-! # Signed transfer from the native slow readout to the stopped polynomial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

/-- Integrating the unselected terminal block carries the last kinetic
determinant and the retained Berezin change to the actual
`physicalT3NativeStoppedPolynomial`. The square root of the system
size acts on the original ordered pair of selected modes. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem physicalT3_nativeSlowBerezin_stop_of_geometry
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (h : PhysicalT3ReferenceHistory A V u)
    (hGeo : PhysicalT3TerminalGeometry G A u selected J lo hi)
    (UV : Algebra G.modes) :
    let z k := KernelChart.z (u k).1
    let Z := criticalComplexCumulativeNormalization z
    let q := physicalT3NativeMomentum G A
    let L i := linearDispersion A.shell (G.grid i).1 (q i)
    let R i := localDispersion A.shell (G.grid i).1 (q i) - L i
    let χ i := nativeAdaptedInfraredCutoff A J (q i)
    1 + z J ≠ 0 →
    (∀ i, i ∉ Finset.univ.image selected → χ i ≠ 0 →
      L i + R i / Z (J-1) ≠ 0 ∧ (1 + z J * (χ i : ℂ)) * L i + R i / Z (J-1) ≠ 0) →
    physicalT3NativeSlowBerezin G A u selected UV J =
      ((1 + z J) / (T.scale : ℂ))^2 *
        physicalT3NativeSlowKineticFactor G A z selected J *
          berezin 2 (physicalT3NativeStoppedPolynomial G A u J selected UV) := by
  classical
  intro z Z q L R χ hζ hden
  let S := Finset.univ.image selected
  let I := Finset.univ.filter (fun i => χ i ≠ 0)
  let χ₁ i : ℂ := if i ∈ S then 0 else (χ i : ℂ)
  let μ i := L i + R i / Z (J-1)
  let ν i := (1 + z J * (χ i : ℂ)) * L i + R i / Z (J-1)
  let μ₁ i := if i ∈ S then 1 else μ i
  let jet i := -z J * L i
  let ν₁ i := μ₁ i - χ₁ i * jet i
  let ψ := lastModeGridRestriction selected
  let ζ := 1 + z J
  let t := ζ^(-(1/2 : ℂ))
  let g := physicalT3NativeSlowDiagonal G A z selected
  let C := physicalT3TerminalCovariance G A J (u J).1 selected
  let Y := physicalT3RegularMoment G A u UV J
  let a w := μ (selected w)
  let b (w : Fin 2) := jet (selected w)
  let e (v : Fin 2 → ℂ) := bilinearExp 2 (Matrix.diagonal v)
  let M := finiteVolumeShellMoment (Matrix.diagonal (g J)) LinearMap.id ψ Y
  let X := finiteVolumeShellMoment C LinearMap.id ψ
    (ExteriorAlgebra.map (diracScalarGeneratorMap t id id)
      (Y * bilinearExp G.modes (Matrix.diagonal jet)))
  let F := ExteriorAlgebra.map (t • LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2)
  let f := physicalT3NativeSlowKineticFactor G A z selected J
  have ht : t^2 = ζ⁻¹ := by
    change (ζ^(-(1/2 : ℂ)))^2 = _
    rw [← Complex.cpow_mul_nat, show -(1/2 : ℂ) * ((2 : ℕ) : ℂ) = -1 by norm_num,
      Complex.cpow_neg, Complex.cpow_one]
  have hχ₁ i (hi : i ∉ S) : χ₁ i = (χ i : ℂ) := ite_eq_right hi
  have hμ₁ i (hi : i ∉ S) : μ₁ i = μ i := ite_eq_right hi
  have hν₁ i (hi : i ∉ S) : ν₁ i = ν i := by
    rw [show ν₁ i = μ₁ i - χ₁ i * jet i from rfl, hμ₁ i hi, hχ₁ i hi]
    dsimp only [ν, μ, jet]
    ring
  have hactive i (hi : χ₁ i ≠ 0) : i ∉ S ∧ χ i ≠ 0 := by
    by_cases hs : i ∈ S
    · exact (hi (ite_eq_left hs)).elim
    · exact ⟨hs, fun hz => hi (by simp only [hχ₁ i hs, hz, Complex.ofReal_zero])⟩
  have hsel : Function.Injective selected := by
    intro v w he
    have hv := hGeo.2.2.2.1.1 v
    have hw := hGeo.2.2.2.1.1 w
    rw [he, hw] at hv
    exact hv.symm
  have hterm i : physicalT3TerminalDenominator G A J (u J).1 i = ν i := by
    unfold physicalT3TerminalDenominator
    dsimp only [ν, L, R, χ, Z, z, q, physicalT3NativeMomentum]
    rw [h.scalar_normalization J (J-1) (Nat.sub_le ..)]
  have hdiag : C = Matrix.diagonal (fun i => if i ∈ S ∨ χ i = 0 then 0
      else ζ * (χ i : ℂ) / ν i) := by
    dsimp only [C, physicalT3TerminalCovariance]
    simp only [hterm]
    rfl
  have hsplit : Matrix.diagonal (fun i => χ₁ i / ν₁ i) = t^2 • C := by
    rw [hdiag, ← Matrix.diagonal_smul, ht]
    congr 1
    funext i
    change χ₁ i / ν₁ i = ζ⁻¹ * (if i ∈ S ∨ χ i = 0 then 0 else ζ * (χ i : ℂ) / ν i)
    by_cases hs : i ∈ S
    · simp only [show χ₁ i = 0 from ite_eq_left hs, hs, true_or, ite_true, zero_div, mul_zero]
    · rw [hχ₁ i hs, hν₁ i hs]
      by_cases hcut : χ i = 0
      · simp only [hcut, or_true, ite_true, Complex.ofReal_zero, zero_div, mul_zero]
      · rw [ite_eq_right (not_or_intro hs hcut), ← mul_div_assoc, ← mul_assoc,
          inv_mul_cancel₀ hζ, one_mul]
  have hprev : Matrix.diagonal (fun i => χ₁ i / μ₁ i) = Matrix.diagonal (g J) := by
    congr 1
    funext i
    change χ₁ i / μ₁ i = if i ∈ S then 0 else (χ i : ℂ) / μ i
    by_cases hs : i ∈ S
    · rw [show χ₁ i = 0 from ite_eq_left hs, ite_eq_left hs, zero_div]
    · rw [hχ₁ i hs, hμ₁ i hs, ite_eq_right hs]
  have hfactor : (∏ i, if χ₁ i = 0 then 1 else ν₁ i / μ₁ i) = f := by
    let d i := if χ₁ i = 0 then 1 else ν₁ i / μ₁ i
    have hsub : (Finset.univ \ S) ⊆ (Finset.univ : Finset (Fin G.modes)) := Finset.sdiff_subset
    calc
      ∏ i, d i = ∏ i ∈ Finset.univ \ S, d i := by
        symm
        apply Finset.prod_subset hsub
        intro i _ hi
        have hs : i ∈ S := by simpa using hi
        simp only [d, show χ₁ i = 0 from ite_eq_left hs, ite_true]
      _ = _ := by
        unfold f physicalT3NativeSlowKineticFactor
        apply Finset.prod_congr rfl
        intro i hi
        have hs := (Finset.mem_sdiff.mp hi).2
        simp only [d, hχ₁ i hs, hμ₁ i hs, hν₁ i hs, Complex.ofReal_eq_zero]
        rfl
  have hdis i (hi : i ∉ I \ S) : χ₁ i = 0 := by
    by_contra hne
    obtain ⟨hs, hchi⟩ := hactive i hne
    exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchi⟩, hs⟩)
  have hjet i : μ₁ i - ν₁ i = χ₁ i * jet i := by simp [ν₁]
  have hzero i (hi : i ∈ I \ S) (hc : χ₁ i = 0) : jet i = 0 := by
    have he := Finset.mem_sdiff.mp hi
    exact ((Finset.mem_filter.mp he.1).2 (by simpa only [hχ₁ i he.2, Complex.ofReal_eq_zero] using hc)).elim
  have hψ i (hi : i ∈ I \ S) : ψ (blackVector i) = 0 ∧ ψ (whiteVector i) = 0 := by
    have hn w : selected w ≠ i := fun he =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, he⟩)
    simp [ψ, lastModeGridRestriction, hn]
  have hAbs := lastMode_selectedMoment_absorption_of_nonzero (I \ S) χ₁ μ₁ ν₁ jet hdis
    (fun i hi => by rw [hμ₁ i (hactive i hi).1]; exact (hden i (hactive i hi).1 (hactive i hi).2).1)
    (fun i hi => by rw [hν₁ i (hactive i hi).1]; exact (hden i (hactive i hi).1 (hactive i hi).2).2)
    hjet hzero ψ hψ Y
  dsimp only at hAbs
  have hbmap : ExteriorAlgebra.map ψ (bilinearForm G.modes (Matrix.diagonal jet)) =
      bilinearForm 2 (Matrix.diagonal b) := lastModeGridRestriction_diagonal selected hsel jet
  rw [hprev, hfactor, hbmap, ← Dimers.bipartiteBilinearExp_eq_nilpotent_exp,
    ← Dimers.bipartiteBilinearExp_eq_nilpotent_exp] at hAbs
  have hCore : F (M * e b) = f • X := by
    dsimp only [M, e, F, X]
    rw [hAbs, map_smul, nativeSelectedMoment_rescale _ C t ψ _ hsplit]
  let c := a - b
  have hE : e a = e b * e c := by
    unfold e
    rw [← nativeSlow_bilinearExp_add, Matrix.diagonal_add]
    congr 2
    funext w
    simp [c]
  have hc : (fun w => t^2 * c w) =
      fun w => physicalT3TerminalDenominator G A J (u J).1 (selected w) / ζ := by
    funext w
    have hplateau : χ (selected w) = 1 := hGeo.2.2.2.2.1 w
    rw [hterm, ht]
    dsimp only [c, a, b, Pi.sub_apply, ν, μ, jet]
    rw [hplateau, Complex.ofReal_one, mul_one, div_eq_mul_inv]
    ring
  let W := physicalT3TerminalPolynomial G A J (u J).1 selected Y
  have hW : W = X * e (fun w => physicalT3TerminalDenominator G A J (u J).1 (selected w) / ζ) := by
    dsimp only [W, physicalT3TerminalPolynomial, X, e]
    rw [nativeKeep_eq_restriction selected hsel]
    rfl
  have hMap : F (M * e a) = f • W := by
    rw [hE, ← mul_assoc, map_mul, hCore, smul_mul_assoc, hW]
    have he := nativeSlow_map_bilinearExp t c
    change F (e c) = e (fun w => t^2 * c w) at he
    rw [he, hc]
  have hScale := physicalT3_nativeRetainedBerezin_rescale_of_square
    (N := 1) (Z := ζ) one_ne_zero hζ (by simpa only [one_div] using ht) (M * e a)
  have he : diracScalarGeneratorMap (n := 2) t id id = t • LinearMap.id := by
    rw [diracScalarGeneratorMap, gaussianGeneratorMap_id]
  rw [he, div_one, show ExteriorAlgebra.map _ (M * e a) = F (M * e a) from rfl,
    hMap, map_smul, smul_eq_mul] at hScale
  let N := (T.scale : ℂ)
  let r := (Real.sqrt (T.scale : ℝ) : ℂ)
  have hN : N ≠ 0 := by
    dsimp only [N]
    exact_mod_cast T.scale.ne_zero
  have hr : r^2 = N / 1 := by
    dsimp only [r, N]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast, div_one]
  have hLast := physicalT3_nativeRetainedBerezin_rescale_of_square hN one_ne_zero hr W
  change (1 / N)^2 * berezin 2 (physicalT3NativeStoppedPolynomial G A u J selected UV) =
    berezin 2 W at hLast
  change berezin 2 (M * e a) = _
  rw [← hScale, ← hLast]
  ring

end

end TiltedIsing.Impl.RG.Packet3
