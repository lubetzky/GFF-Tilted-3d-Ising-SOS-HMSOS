-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceAction
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedMoment
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSymmetry
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridRetainedHistory
import all TiltedIsing.Impl.RG.DiracParityFullQuartic
import TiltedIsing.Impl.RG.BulkFirstStepMatchingExponential
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalConnected
import Mathlib.Tactic

/-! # Exact active-mode restriction and connected terminal estimate -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeTerminalConnectedRing (d : ℕ) : IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

/-- The prepared interaction on the active discarded and ordered selected
mode array. It carries the last kinetic subtraction, field conversion
and the terminal scaling of the manuscript. -/
@[expose] def physicalT3NativeTerminalPrepared
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (UV : Algebra G.modes) {m : ℕ} (E : Fin (m + 2) ↪ Fin G.modes) :
    Algebra (m + 2) :=
  let Y := physicalT3RegularMoment G A u UV J
  let z := KernelChart.z (u J).1
  let K := Matrix.diagonal fun i =>
    -z * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i)
  let f := diracScalarGeneratorMap ((1+z)^(-(1/2 : ℂ))) id id
  let t := (Real.sqrt (T.scale : ℝ) : ℂ)
  let P := (diracScalarGeneratorMap t id id).comp ((lastModeGridRestriction E).comp f)
  ExteriorAlgebra.map P
    (finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y) +
      bilinearForm G.modes K)

private theorem nativeKeep_eq_restriction {d : ℕ}
    (selected : Fin 2 → Fin d) (hsel : Function.Injective selected) :
    let label (i : Fin d) : Fin 2 := if i = selected 0 then 0 else 1
    (gaussianGeneratorMap label label).comp
      (finiteVolumeActiveModeProjection (Finset.univ.image selected)) =
        lastModeGridRestriction selected := by
  classical
  intro label
  have hlabel (w : Fin 2) : label (selected w) = w := by
    fin_cases w
    · simp [label]
    · have hne : selected 1 ≠ selected 0 := fun he => (by decide : (1 : Fin 2) ≠ 0) (hsel he)
      simp [label, hne]
  apply nativeGeneratorMap_ext <;> intro i <;>
    by_cases hi : i ∈ Finset.univ.image selected
  all_goals first
    | obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
      simp [hi, hlabel, lastModeGridRestriction, hsel.eq_iff, ite_smul]
    | have hn : ∀ j, selected j ≠ i := fun j he => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, he⟩)
      simp [hi, hn, lastModeGridRestriction]

/-- The four-field interaction contracts only the active discarded
coordinates and keeps the original two selected coordinates in order.
The covariance is divided by the square of the final generator scale
in this bounded-dimensional representation. -/
theorem physicalT3_nativeStoppedInteraction_eq_activeMoment
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes)
    {m : ℕ} (E : Fin (m + 2) ↪ Fin G.modes)
    (hE : E ∘ Fin.natAdd m = selected) :
    let g i := physicalT3TerminalCovariance G A J (u J).1 selected i i
    (∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) → g i = 0) →
    GrassmannEven UV →
    grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV J) ≠ 0 →
    physicalT3NativeStoppedInteraction G A u J selected UV =
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV J) •
        finiteVolumeShellMoment (Matrix.diagonal fun i =>
          g (E (Fin.castAdd 2 i)) / (T.scale : ℂ))
          (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
          (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2)))
          (NormedSpace.exp (physicalT3NativeTerminalPrepared G A u J UV E)) := by
  intro g hg hEven hY
  let z := KernelChart.z (u J).1
  let f := diracScalarGeneratorMap (n := G.modes) ((1+z)^(-(1/2 : ℂ))) id id
  let t := (Real.sqrt (T.scale : ℝ) : ℂ)
  let Y := physicalT3RegularMoment G A u UV J
  let μ := grassmannScalarPart G.modes Y
  let W := finiteVolumeConnectedInteraction (μ⁻¹ • Y)
  let K := Matrix.diagonal fun i =>
    -z * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i)
  let B := bilinearForm G.modes K
  let g' (i : Fin m) := g (E (Fin.castAdd 2 i)) / (T.scale : ℂ)
  have hμ : grassmannScalarPart G.modes (μ⁻¹ • Y) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hY]
  have hYE := physicalT3_regularMoment_even_of_uvEven G A u UV hEven J
  obtain ⟨hW, hWExp⟩ := finiteVolume_exp_connectedInteraction _ (hYE.smul _) hμ
  have hYExp : Y = μ • IsNilpotent.exp W := by
    rw [hWExp, smul_smul, mul_inv_cancel₀ hY, one_smul]
  have hB : IsNilpotent B := ⟨_, bilinearForm_pow_eq_zero K⟩
  have hWB : Commute W B := ((bilinearForm_even K).commute W).symm
  have hSum := hWB.isNilpotent_add hW hB
  have hR : Y * bilinearExp G.modes K = μ • IsNilpotent.exp (W + B) := by
    conv_lhs => rw [hYExp]
    rw [smul_mul_assoc, Dimers.bipartiteBilinearExp_eq_nilpotent_exp,
      IsNilpotent.exp_add_of_commute hWB hW hB]
  have hC : physicalT3TerminalCovariance G A J (u J).1 selected = Matrix.diagonal g := by
    unfold physicalT3TerminalCovariance
    dsimp only [g, physicalT3TerminalCovariance]
    simp only [Matrix.diagonal_apply_eq]
  have hsel : Function.Injective selected := hE ▸ E.injective.comp (Fin.natAdd_injective 2 m)
  have ht : t^2 = (T.scale : ℂ) := by
    dsimp only [t]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  have hN : (T.scale : ℂ) ≠ 0 := by exact_mod_cast T.scale.ne_zero
  have hscale i : t ^ 2 * g' i = g (E (Fin.castAdd 2 i)) := by
    rw [ht]
    dsimp only [g']
    field_simp
  unfold physicalT3NativeStoppedInteraction
  dsimp only
  rw [hC, nativeKeep_eq_restriction selected hsel, ← finiteVolumeShellMoment_comp_retained,
    diracScalarGeneratorMap, gaussianGeneratorMap_id, LinearMap.smul_comp, LinearMap.id_comp,
    ← hE]
  change finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id
    (t • lastModeGridRestriction (E ∘ Fin.natAdd m))
    (ExteriorAlgebra.map f (Y * bilinearExp G.modes K)) = _
  rw [lastMode_terminalSelectedMoment_rescale E g hg t g' hscale, hR]
  let L := (externalCovarianceFunctional (Matrix.diagonal g')).comp
    (ExteriorAlgebra.map ((lastModeGridRestriction (Fin.castAdd 2)).prod
      (lastModeGridRestriction (Fin.natAdd m)))).toLinearMap
  change L (ExteriorAlgebra.map ((diracScalarGeneratorMap t id id).comp (lastModeGridRestriction E))
    (ExteriorAlgebra.map f (μ • IsNilpotent.exp (W + B)))) = _
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc, map_smul, map_smul,
    IsNilpotent.map_exp hSum]
  have hExp : NormedSpace.exp (physicalT3NativeTerminalPrepared G A u J UV E) =
      IsNilpotent.exp (physicalT3NativeTerminalPrepared G A u J UV E) :=
    firstBulkNormedExp_eq_nilpotentExp _ (hSum.map (ExteriorAlgebra.map _))
  rw [hExp]
  rfl

/-- A small prepared input on the bounded native active array gives the
uniform connected interaction bound in the four original fields. -/
theorem physicalT3_nativeTerminalConnected_le_of_prepared
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ m ≤ b, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes)
      (E : Fin (m + 2) ↪ Fin G.modes),
      E ∘ Fin.natAdd m = selected →
      let g i := physicalT3TerminalCovariance G A J (u J).1 selected i i
      (∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) → g i = 0) →
      (∀ i, ‖g (E (Fin.castAdd 2 i)) / (T.scale : ℂ)‖ ≤ B) →
      GrassmannEven UV →
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV J) ≠ 0 →
      let V := physicalT3NativeTerminalPrepared G A u J UV E
      ‖V‖ < η →
      let Q := physicalT3NativeStoppedInteraction G A u J selected UV
      let aug := grassmannScalarPart 2 Q
      aug ≠ 0 ∧ ‖finiteVolumeConnectedInteraction (aug⁻¹ • Q)‖ ≤ C * ‖V‖ := by
  obtain ⟨η, C, hη, hC, hbound⟩ := lastMode_terminalSelectedConnected_le b B hB
  refine ⟨η, C, hη, hC, ?_⟩
  intro m hm T G A u J selected UV E hE g hsupp hg hEven hY V hV Q aug
  let g' (i : Fin m) := g (E (Fin.castAdd 2 i)) / (T.scale : ℂ)
  let Z := finiteVolumeShellMoment (Matrix.diagonal g')
    (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
    (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2))) (NormedSpace.exp V)
  let μ := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV J)
  have hQ : Q = μ • Z :=
    physicalT3_nativeStoppedInteraction_eq_activeMoment G A u J selected UV E hE hsupp hEven hY
  obtain ⟨hZ, hsmall⟩ := hbound m hm g' hg V hV
  change grassmannScalarPart 2 Z ≠ 0 at hZ
  have hAug : aug = μ * grassmannScalarPart 2 Z := by
    dsimp only [aug]
    rw [hQ, map_smul, smul_eq_mul]
  have hn : aug ≠ 0 := hAug.symm ▸ mul_ne_zero hY hZ
  refine ⟨hn, ?_⟩
  have hnorm : aug⁻¹ • Q = (grassmannScalarPart 2 Z)⁻¹ • Z := by
    rw [hQ, hAug, smul_smul, mul_inv, mul_comm μ⁻¹, mul_assoc, inv_mul_cancel₀ hY, mul_one]
  rw [hnorm]
  exact hsmall

end

end TiltedIsing.Impl.RG.Packet3
