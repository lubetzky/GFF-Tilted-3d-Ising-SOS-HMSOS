-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceShellReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalConnected
public import TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticDeletion
import Mathlib.Tactic

/-! # The exact slow covariance on the native regular prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

/-- The slow covariance before the kinetic subtraction of shell `j`.
The selected pair is excluded even when its eigenvalues are nonzero.
Inversion is confined to the active unselected block. -/
@[expose] def physicalT3NativeSlowDiagonal
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (z : ℕ → ℂ)
    (selected : Fin 2 → Fin G.modes) (j : ℕ) (i : Fin G.modes) : ℂ := by
  classical
  exact if i ∈ Finset.univ.image selected then 0 else
    let q := physicalT3NativeMomentum G A i
    let L := linearDispersion A.shell (G.grid i).1 q
    let R := localDispersion A.shell (G.grid i).1 q - L
    (nativeAdaptedInfraredCutoff A j q : ℂ) /
      (L + R / criticalComplexCumulativeNormalization z (j-1))

/-- The signed determinant factor at an incoming shell. The product
keeps the grid enumeration and omits exactly the two selected indices. -/
@[expose] def physicalT3NativeSlowKineticFactor
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (z : ℕ → ℂ)
    (selected : Fin 2 → Fin G.modes) (j : ℕ) : ℂ := by
  classical
  exact ∏ i ∈ Finset.univ \ Finset.univ.image selected,
    let q := physicalT3NativeMomentum G A i
    let L := linearDispersion A.shell (G.grid i).1 q
    let R := localDispersion A.shell (G.grid i).1 q - L
    let χ := nativeAdaptedInfraredCutoff A j q
    let U := R / criticalComplexCumulativeNormalization z (j-1)
    if χ = 0 then 1 else ((1 + z j * (χ : ℂ)) * L + U) / (L + U)

/-- Native regular contraction on the actual prefix and its original
lower histories, with the two ordered selected modes left external.
The determinant is taken over active unselected grid indices. The
selected part of the incoming kinetic subtraction stays on the
left as the displayed polynomial. See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem physicalT3_nativeSlowMoment_regularStep_of_geometry
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (h : PhysicalT3ReferenceHistory A V u)
    (hGeo : PhysicalT3TerminalGeometry G A u selected J lo hi)
    (UV : Algebra G.modes) (j : ℕ) (hj : j < J) :
    let z k := KernelChart.z (u k).1
    let Z := criticalComplexCumulativeNormalization z
    let q := physicalT3NativeMomentum G A
    let L i := linearDispersion A.shell (G.grid i).1 (q i)
    let R i := localDispersion A.shell (G.grid i).1 (q i) - L i
    let χ i := nativeAdaptedInfraredCutoff A j (q i)
    let μ i := L i + R i / Z (j-1)
    let ν i := (1 + z j * (χ i : ℂ)) * L i + R i / Z (j-1)
    1 + z j ≠ 0 →
    (∀ i, i ∉ Finset.univ.image selected → χ i ≠ 0 → μ i ≠ 0 ∧ ν i ≠ 0) →
    let ψ := lastModeGridRestriction selected
    let t := (1 + z j)^(-(1/2 : ℂ))
    let g := physicalT3NativeSlowDiagonal G A z selected
    let K := Matrix.diagonal fun w : Fin 2 => -z j * L (selected w)
    let Y k := physicalT3RegularMoment G A u UV k
    ExteriorAlgebra.map (t • LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2)
        (finiteVolumeShellMoment (Matrix.diagonal (g j)) LinearMap.id ψ (Y j) * bilinearExp 2 K) =
      physicalT3NativeSlowKineticFactor G A z selected j •
        finiteVolumeShellMoment (Matrix.diagonal (g (j+1))) LinearMap.id ψ (Y (j+1)) := by
  classical
  intro z Z q L R χ μ ν hζ hden ψ t g K Y
  let D := physicalNativeShellChart A
  let S := Finset.univ.image selected
  let I := coefficientRgRetainedCutoffModes D (j+1) (q : Fin G.modes → ℝ × ℝ)
  let A₀ := Finset.univ.filter fun i => χ i ≠ 0
  let χ₁ i : ℂ := if i ∈ S then 0 else (χ i : ℂ)
  let jet i := -z j * L i
  let μ₁ i := if i ∈ S then 1 else μ i
  let ν₁ i := μ₁ i - χ₁ i * jet i
  let C := physicalTorusGridMatrix G A j (u j).1
  have ht : t^2 = (1 + z j)⁻¹ := by
    change ((1 + z j)^(-(1/2 : ℂ)))^2 = _
    rw [← Complex.cpow_mul_nat, show -(1/2 : ℂ) * ((2 : ℕ) : ℂ) = -1 by norm_num,
      Complex.cpow_neg, Complex.cpow_one]
  have hχ₁ i (hi : i ∉ S) : χ₁ i = (χ i : ℂ) := ite_eq_right hi
  have hμ₁ i (hi : i ∉ S) : μ₁ i = μ i := ite_eq_right hi
  have hν₁ i (hi : i ∉ S) : ν₁ i = ν i := by
    rw [show ν₁ i = μ₁ i - χ₁ i * jet i from rfl, hμ₁ i hi, hχ₁ i hi]
    dsimp only [μ, ν, jet]
    ring
  have hactive i (hi : χ₁ i ≠ 0) : i ∉ S ∧ χ i ≠ 0 := by
    by_cases hs : i ∈ S
    · exact (hi (ite_eq_left hs)).elim
    · exact ⟨hs, fun hz => hi (by simp [χ₁, hs, hz])⟩
  have hsel : Function.Injective selected := by
    intro v w he
    have hv := hGeo.2.2.2.1.1 v
    have hw := hGeo.2.2.2.1.1 w
    rw [he, hw] at hv
    exact hv.symm
  have hI (w : Fin 2) : selected w ∈ I := by
    simp only [I, coefficientRgRetainedCutoffModes, Finset.mem_filter, Finset.mem_univ, true_and]
    change nativeAdaptedInfraredCutoff A (j+1) (q (selected w)) ≠ 0
    rw [hGeo.outgoing_plateau hj]
    exact one_ne_zero
  have hg i (hi : i ∉ I) : g (j+1) i = 0 := by
    have hz : nativeAdaptedInfraredCutoff A (j+1) (q i) = 0 := by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    by_cases hs : i ∈ S <;> simp [g, physicalT3NativeSlowDiagonal, S, q, hs, hz]
  have hψzero (i : Fin G.modes) (hi : i ∈ A₀ \ S) :
      ψ (blackVector i) = 0 ∧ ψ (whiteVector i) = 0 := by
    have hn (w : Fin 2) : selected w ≠ i := fun he =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, he⟩)
    simp [ψ, lastModeGridRestriction, hn]
  have hproj : ψ.comp (finiteVolumeActiveModeProjection I) = ψ := by
    dsimp only [ψ]
    rw [← nativeKeep_eq_restriction selected hsel]
    rw [LinearMap.comp_assoc, finiteVolumeActiveModeProjection_comp]
    intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    exact hI w
  have hdiag : C = Matrix.diagonal (fun i => C i i) := by
    dsimp only [C]
    rw [physicalTorusGridMatrix_eq_grid]
    simp only [finiteVolumeBBFGridCovariance, Matrix.diagonal_apply_eq]
  have hsplit : Matrix.diagonal (fun i => χ₁ i / ν₁ i) =
      t^2 • (C + Matrix.diagonal (g (j+1))) := by
    rw [hdiag, Matrix.diagonal_add, ← Matrix.diagonal_smul, ht]
    congr 1
    funext i
    change χ₁ i / ν₁ i = (1 + z j)⁻¹ * (C i i + g (j+1) i)
    by_cases hs : i ∈ S
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hs
      have hc : C (selected w) (selected w) = 0 := (hGeo.2.2.2.2.2 j hj w (selected w)).1
      have hz : g (j+1) (selected w) = 0 := ite_eq_left hs
      rw [show χ₁ (selected w) = 0 from ite_eq_left hs, hc, hz]
      simp
    · rw [hχ₁ i hs, hν₁ i hs]
      change (χ i : ℂ) / ν i = (1 + z j)⁻¹ *
        (C i i + if i ∈ S then 0 else
          (nativeAdaptedInfraredCutoff A (j+1) (q i) : ℂ) / (L i + R i / Z j))
      rw [ite_eq_right hs]
      exact physicalT3_nativeRegularCovarianceSplit_of_referenceHistory G h selected j ⟨i, hs⟩ hζ
  have hprev : Matrix.diagonal (fun i => χ₁ i / μ₁ i) = Matrix.diagonal (g j) := by
    congr 1
    funext i
    change χ₁ i / μ₁ i = if i ∈ S then 0 else (χ i : ℂ) / μ i
    by_cases hs : i ∈ S
    · rw [show χ₁ i = 0 from ite_eq_left hs, ite_eq_left hs, zero_div]
    · rw [hχ₁ i hs, hμ₁ i hs, ite_eq_right hs]
  have hfactor : (∏ i, if χ₁ i = 0 then 1 else ν₁ i / μ₁ i) =
      physicalT3NativeSlowKineticFactor G A z selected j := by
    let f i := if χ₁ i = 0 then 1 else ν₁ i / μ₁ i
    have hsub : (Finset.univ \ S) ⊆ (Finset.univ : Finset (Fin G.modes)) :=
      Finset.sdiff_subset
    calc
      ∏ i, f i = ∏ i ∈ Finset.univ \ S, f i := by
        symm
        apply Finset.prod_subset hsub
        intro i _ hi
        have hs : i ∈ S := by simpa using hi
        simp [f, χ₁, hs]
      _ = _ := by
        unfold physicalT3NativeSlowKineticFactor
        apply Finset.prod_congr rfl
        intro i hi
        have hs := (Finset.mem_sdiff.mp hi).2
        simp only [f, hχ₁ i hs, hμ₁ i hs, hν₁ i hs, Complex.ofReal_eq_zero]
        rfl
  have hjet i : μ₁ i - ν₁ i = χ₁ i * jet i := by simp [ν₁]
  have hzero i (hi : i ∈ A₀ \ S) (hc : χ₁ i = 0) : jet i = 0 := by
    have he := Finset.mem_sdiff.mp hi
    exact ((Finset.mem_filter.mp he.1).2 (by simpa [χ₁, he.2] using hc)).elim
  have hdis i (hi : i ∉ A₀ \ S) : χ₁ i = 0 := by
    by_contra hne
    obtain ⟨hs, hchi⟩ := hactive i hne
    exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchi⟩, hs⟩)
  have H := physicalT3_selectedMoment_regularStep_of_split (A₀ \ S) I χ₁ μ₁ ν₁ jet (g (j+1)) C
    t ψ (Y j) hdis
    (fun i hi => by rw [hμ₁ i (hactive i hi).1]; exact
      (hden i (hactive i hi).1 (hactive i hi).2).1)
    (fun i hi => by rw [hν₁ i (hactive i hi).1]; exact
      (hden i (hactive i hi).1 (hactive i hi).2).2)
    hjet hzero hψzero hg hproj hsplit
  dsimp only at H
  rw [hprev, hfactor, lastModeGridRestriction_diagonal selected hsel jet,
    ← Dimers.bipartiteBilinearExp_eq_nilpotent_exp,
    ← Dimers.bipartiteBilinearExp_eq_nilpotent_exp] at H
  have hstep := nativeRegularMoment_step G A u UV j
  change Y (j+1) = _ at hstep
  have hz₀ : z 0 = 0 := h.scalar_prefix.1
  have hK : nativeRegularKinetic G u j = Matrix.diagonal jet := by
    cases j with
    | zero =>
      unfold jet
      rw [nativeRegularKinetic, hz₀]
      simp
    | succ k => rfl
  have htj : nativeRegularFieldScale u j = t := by
    cases j with
    | zero => simp [nativeRegularFieldScale, t, hz₀]
    | succ k => rfl
  have hC : nativeRegularCovariance G A u j = C := by
    cases j with
    | zero =>
      have hh : (u 0).1 = (fun _ => (((u 0).1 0).1, 0)) := by
        funext i
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
        subst i
        exact Prod.ext rfl h.scalar_prefix.1
      exact congrArg (physicalTorusGridMatrix G A 0) hh.symm
    | succ _ => rfl
  rw [hK, htj, hC] at hstep
  rw [hstep]
  exact H

end

end TiltedIsing.Impl.RG.Packet3
