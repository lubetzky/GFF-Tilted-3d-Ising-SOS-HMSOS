-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVCoordinateWindows

/-! # Volume cancellation in the two modal orientations of a pinned field -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped Classical

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

private theorem residual_modalBlack {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (i : Fin G.modes) :
    finiteVolumeBBFGridField (torusFirstStepModePeriodLattice T) G.grid
      (jetBlackLabel (G.grid i).1) (G.grid i).2 =
        (Fintype.card Q[T] : ℂ)⁻¹ • blackVector i := by
  have hf : infraredLabelFlavor (jetBlackLabel (G.grid i).1) = (G.grid i).1 := by
    apply Fin.ext
    simp [infraredLabelFlavor, jetBlackLabel]
  rw [finiteVolumeBBFGridField, hf]
  simp [jetBlackLabel]

private theorem residual_modalWhite {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (i : Fin G.modes) :
    finiteVolumeBBFGridField (torusFirstStepModePeriodLattice T) G.grid
      (jetWhiteLabel (G.grid i).1) (G.grid i).2 = whiteVector i := by
  have hf : infraredLabelFlavor (jetWhiteLabel (G.grid i).1) = (G.grid i).1 := by
    apply Fin.ext
    change (2 * (G.grid i).1.val + 1) / 2 = (G.grid i).1.val
    omega
  rw [finiteVolumeBBFGridField, hf]
  simp [jetWhiteLabel]

/-- The quotient-volume factor in the quadratic receiving symbol cancels
the inverse-volume factor in its black Fourier generator. The remaining
factor (1/2) is the exterior factorial for this ordered word. -/
theorem physicalT3_uvPlanarResidual_blackFirst_weightedWedge
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (i : Fin G.modes) (c : ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let B := finiteVolumeBBFGridField Γ G.grid (jetBlackLabel (G.grid i).1) (G.grid i).2
    let W := finiteVolumeBBFGridField Γ G.grid (jetWhiteLabel (G.grid i).1) (G.grid i).2
    ((Fintype.card Q[T] : ℂ) / 2 * c) • ExteriorAlgebra.ιMulti ℂ 2 ![B,W] =
      (c / 2) • pair i i := by
  intro Γ B W
  have hB : B = (Fintype.card Q[T] : ℂ)⁻¹ • blackVector i := residual_modalBlack G i
  have hW : W = whiteVector i := residual_modalWhite G i
  have hSize : (Fintype.card Q[T] : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let v : Fin 2 → GeneratorSpace G.modes := ![blackVector i, whiteVector i]
  have hv :
      (![B,W] : Fin 2 → GeneratorSpace G.modes) =
        Function.update v 0 ((Fintype.card Q[T] : ℂ)⁻¹ • blackVector i) := by
    funext j
    fin_cases j <;> simp [v, hB, hW]
  have hp : ExteriorAlgebra.ιMulti ℂ 2 v = pair i i := by
    simp [v, pair, psiB, psiW, ExteriorAlgebra.ιMulti_apply, blackVector, whiteVector]
  rw [hv, AlternatingMap.map_update_smul]
  have hRest : Function.update v 0 (blackVector i) = v := by
    exact Function.update_eq_self 0 v
  rw [hRest, hp, smul_smul]
  congr 1
  field_simp

/-- The exterior swap sends the opposite signed white-first coefficient
to the other half of the same bilinear, in the original modal variables. -/
theorem physicalT3_uvPlanarResidual_whiteFirst_weightedWedge
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (i : Fin G.modes) (c : ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let B := finiteVolumeBBFGridField Γ G.grid (jetBlackLabel (G.grid i).1) (G.grid i).2
    let W := finiteVolumeBBFGridField Γ G.grid (jetWhiteLabel (G.grid i).1) (G.grid i).2
    ((Fintype.card Q[T] : ℂ) / 2 * -c) • ExteriorAlgebra.ιMulti ℂ 2 ![W,B] =
      (c / 2) • pair i i := by
  intro Γ B W
  let v : Fin 2 → GeneratorSpace G.modes := ![B,W]
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hv : v ∘ σ = ![W,B] := by
    funext j
    fin_cases j <;> simp [v, σ]
  have hs : σ.sign = -1 := Equiv.Perm.sign_swap (by decide)
  rw [← hv, AlternatingMap.map_perm, hs, Units.smul_def]
  simp only [Units.val_neg, Units.val_one, mul_neg, neg_smul, smul_neg, neg_neg, one_smul]
  exact physicalT3_uvPlanarResidual_blackFirst_weightedWedge G i c

end TiltedIsing.Impl.RG.Packet3
