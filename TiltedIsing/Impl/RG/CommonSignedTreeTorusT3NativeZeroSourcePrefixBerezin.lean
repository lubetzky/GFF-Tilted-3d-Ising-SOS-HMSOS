-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSlowReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceAction
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalBerezin
import all TiltedIsing.Impl.RG.DiracParityFullQuartic
import Mathlib.Tactic

/-! # Ordinary native shells preserve the signed Berezin readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

/-- The two-pair Berezin readout before shell `j`. The incoming
selected bilinear is left in the integrand in its original pair order.
The Gaussian expectation contains only the active unselected modes. -/
@[expose] def physicalT3NativeSlowBerezin
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes) (j : ℕ) : ℂ :=
  let z k := KernelChart.z (u k).1
  let a (w : Fin 2) :=
    let i := selected w
    let q := physicalT3NativeMomentum G A i
    let L := linearDispersion A.shell (G.grid i).1 q
    L + (localDispersion A.shell (G.grid i).1 q - L) /
      criticalComplexCumulativeNormalization z (j-1)
  berezin 2 (finiteVolumeShellMoment
    (Matrix.diagonal (physicalT3NativeSlowDiagonal G A z selected j)) LinearMap.id
    (lastModeGridRestriction selected) (physicalT3RegularMoment G A u UV j) *
      bilinearExp 2 (Matrix.diagonal a))

private theorem nativeSlow_bilinearExp_add {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℂ) :
    bilinearExp n (B + C) = bilinearExp n B * bilinearExp n C := by
  simp only [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, bilinearForm_add]
  exact IsNilpotent.exp_add_of_commute (bilinearForm_commute B (bilinearForm n C))
    ⟨_, bilinearForm_pow_eq_zero B⟩ ⟨_, bilinearForm_pow_eq_zero C⟩

private theorem nativeSlow_map_bilinearExp (t : ℂ) (a : Fin 2 → ℂ) :
    ExteriorAlgebra.map (t • LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2)
        (bilinearExp 2 (Matrix.diagonal a)) =
      bilinearExp 2 (Matrix.diagonal fun w => t^2 * a w) := by
  have he : diracScalarGeneratorMap (n := 2) t id id = t • LinearMap.id := by
    rw [diracScalarGeneratorMap, gaussianGeneratorMap_id]
  rw [← he, Dimers.bipartiteBilinearExp_eq_nilpotent_exp,
    IsNilpotent.map_exp ⟨_, bilinearForm_pow_eq_zero _⟩, nativeTerminal_map_diagonal,
    ← Dimers.bipartiteBilinearExp_eq_nilpotent_exp]

/-- Across each regular shell, the unnormalized signed readout is
multiplied by the unselected kinetic quotient and the inverse
Berezin determinant of the selected field map. No selected
coefficient is inverted. See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem physicalT3_nativeSlowBerezin_regularStep_of_geometry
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
    1 + z j ≠ 0 →
    (∀ i, i ∉ Finset.univ.image selected → χ i ≠ 0 →
      L i + R i / Z (j-1) ≠ 0 ∧ (1 + z j * (χ i : ℂ)) * L i + R i / Z (j-1) ≠ 0) →
    physicalT3NativeSlowBerezin G A u selected UV j =
      (1 + z j)^2 * physicalT3NativeSlowKineticFactor G A z selected j *
        physicalT3NativeSlowBerezin G A u selected UV (j+1) := by
  classical
  intro z Z q L R χ hζ hden
  let t := (1 + z j)^(-(1/2 : ℂ))
  let a k (w : Fin 2) := L (selected w) + R (selected w) / Z (k-1)
  let b (w : Fin 2) := -z j * L (selected w)
  let M k := finiteVolumeShellMoment (Matrix.diagonal (physicalT3NativeSlowDiagonal G A z selected k))
    LinearMap.id (lastModeGridRestriction selected) (physicalT3RegularMoment G A u UV k)
  let E (v : Fin 2 → ℂ) := bilinearExp 2 (Matrix.diagonal v)
  let F := ExteriorAlgebra.map (t • LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2)
  let f := physicalT3NativeSlowKineticFactor G A z selected j
  have hStep : F (M j * E b) = f • M (j+1) :=
    physicalT3_nativeSlowMoment_regularStep_of_geometry G h hGeo UV j hj hζ hden
  have ht : t^2 = (1 + z j)⁻¹ := by
    change ((1 + z j)^(-(1/2 : ℂ)))^2 = _
    rw [← Complex.cpow_mul_nat, show -(1/2 : ℂ) * ((2 : ℕ) : ℂ) = -1 by norm_num,
      Complex.cpow_neg, Complex.cpow_one]
  have hZ : Z j = Z (j-1) * (1 + z j) := by
    cases j with
    | zero =>
      have hz : z 0 = 0 := h.scalar_prefix.1
      rw [hz, add_zero, mul_one]
    | succ k => rfl
  let c := a j - b
  have hE : E (a j) = E b * E c := by
    unfold E
    rw [← nativeSlow_bilinearExp_add, Matrix.diagonal_add]
    congr 2
    funext w
    simp [c]
  have hc : (fun w => t^2 * c w) = a (j+1) := by
    funext w
    rw [ht]
    change (1 + z j)⁻¹ * (L (selected w) + R (selected w) / Z (j-1) -
      (-z j * L (selected w))) = L (selected w) + R (selected w) / Z j
    rw [hZ, div_mul_eq_div_div]
    calc
      _ = (1 + z j)⁻¹ * (1 + z j) * L (selected w) +
          (R (selected w) / Z (j-1)) * (1 + z j)⁻¹ := by ring
      _ = _ := by simp only [inv_mul_cancel₀ hζ, one_mul, div_eq_mul_inv]
  have hMap : F (M j * E (a j)) = f • (M (j+1) * E (a (j+1))) := by
    rw [hE, ← mul_assoc, map_mul, hStep, smul_mul_assoc]
    have he := nativeSlow_map_bilinearExp t c
    change F (E c) = E (fun w => t^2 * c w) at he
    rw [he, hc]
  have hScale := physicalT3_nativeRetainedBerezin_rescale_of_square
    (N := 1) (Z := 1 + z j) one_ne_zero hζ (by simpa only [one_div] using ht) (M j * E (a j))
  have he : diracScalarGeneratorMap (n := 2) t id id = t • LinearMap.id := by
    rw [diracScalarGeneratorMap, gaussianGeneratorMap_id]
  rw [he, div_one, show ExteriorAlgebra.map _ (M j * E (a j)) = F (M j * E (a j)) from rfl,
    hMap, map_smul, smul_eq_mul, ← mul_assoc] at hScale
  exact hScale.symm

/-- Iterate the signed regular readout to any depth before the native
stop. The shell factors and the selected field determinants retain
their individual indices. -/
theorem physicalT3_nativeSlowBerezin_prefix_of_geometry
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
    (∀ j < J, 1 + z j ≠ 0) →
    (∀ j < J, ∀ i, i ∉ Finset.univ.image selected →
      nativeAdaptedInfraredCutoff A j (q i) ≠ 0 →
      L i + R i / Z (j-1) ≠ 0 ∧
      (1 + z j * (nativeAdaptedInfraredCutoff A j (q i) : ℂ)) * L i + R i / Z (j-1) ≠ 0) →
    ∀ k ≤ J, physicalT3NativeSlowBerezin G A u selected UV 0 =
      (∏ j ∈ Finset.range k, (1 + z j)^2 * physicalT3NativeSlowKineticFactor G A z selected j) *
        physicalT3NativeSlowBerezin G A u selected UV k := by
  intro z Z q L R hζ hden k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hlt : k < J := hk
    calc
      _ = (∏ j ∈ Finset.range k,
          (1 + z j)^2 * physicalT3NativeSlowKineticFactor G A z selected j) *
            physicalT3NativeSlowBerezin G A u selected UV k := ih hlt.le
      _ = _ := by
        rw [physicalT3_nativeSlowBerezin_regularStep_of_geometry G h hGeo UV k hlt
          (hζ k hlt) (hden k hlt), Finset.prod_range_succ]
        simp only [mul_assoc, z]

end

end TiltedIsing.Impl.RG.Packet3
