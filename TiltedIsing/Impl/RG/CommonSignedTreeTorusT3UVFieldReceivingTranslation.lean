-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVNativeFieldTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageProduct
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSymmetry
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVNativeFieldTranslation

/-! # Common translation of a native retained input and its receiving site -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvAssignedSiteReadout_single
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (α : Fin 4) (x : Q[T]) (j : Fin (2*G.modes)) :
    physicalT3AssignedSiteReadout G (Pi.single j 1) α x =
      if physicalT3AssignedSlotLabel G j = α then physicalT3AssignedSlotSiteCoefficient G j x
      else 0 := by
  unfold physicalT3AssignedSiteReadout
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private theorem uvCharacter_translate_cancel
    {Q : Type*} [AddCommGroup Q] (χ : AddChar Q ℂ) (x t : Q) :
    χ t * χ (-(x+t)) = χ (-x) := by
  rw [← AddChar.map_add_eq_mul, show t + -(x+t) = -x by abel]

/-- Translating a Fourier generator and its receiving site cancels the
two quotient characters in the ordered inverse Fourier coefficient. -/
theorem physicalT3_uvAssignedSiteReadout_map_translation
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (v : GeneratorSpace G.modes) (α : Fin 4) (x t : Q[T]) :
    let a (i : Fin G.modes) := (G.grid i).2 t
    physicalT3AssignedSiteReadout G (physicalT3ModeGauge a v) α (x+t) =
      physicalT3AssignedSiteReadout G v α x := by
  intro a
  let M := physicalT3ModeGauge a
  let R (z : GeneratorSpace G.modes) (q : Q[T]) := physicalT3AssignedSiteReadout G z α q
  have hsum : v = ∑ j : Fin (2*G.modes), v j • Pi.single j 1 := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      ((Pi.basisFun ℂ (Fin (2*G.modes))).sum_repr v).symm
  change R (M v) (x+t) = R v x
  rw [hsum]
  simp only [map_sum, map_smul, R, physicalT3AssignedSiteReadout_sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (v j * ·)
  let z := (colorSumEquiv G.modes).symm j
  have hj : colorSumEquiv G.modes z = j := (colorSumEquiv G.modes).apply_symm_apply j
  rw [← hj]
  cases z with
  | inl i =>
    have hmode : M (Pi.single (colorSumEquiv G.modes (Sum.inl i)) 1) =
        a i • Pi.single (colorSumEquiv G.modes (Sum.inl i)) 1 := by
      simpa only [colorSumEquiv_inl, blackVector, M] using physicalT3ModeGauge_black a i
    rw [hmode]
    have hsmul := physicalT3AssignedSiteReadout_sum_smul G ({()} : Finset Unit)
      (fun _ => a i) (fun _ => Pi.single (colorSumEquiv G.modes (Sum.inl i)) 1) α (x+t)
    simp only [Finset.sum_singleton] at hsmul
    rw [hsmul]
    simp only [uvAssignedSiteReadout_single, physicalT3AssignedSlotLabel, Equiv.symm_apply_apply,
      physicalT3AssignedSlotSiteCoefficient]
    have hl : (jetBlackLabel (G.grid i).1).val % 2 = 0 := by simp [jetBlackLabel]
    by_cases he : jetBlackLabel (G.grid i).1 = α
    · have hα : α.val % 2 = 0 := he ▸ hl
      simp only [finiteVolumeBBFCharge, hα, ite_true, he, a]
      exact uvCharacter_translate_cancel (G.grid i).2 x t
    · simp only [ite_eq_right he, mul_zero]
  | inr i =>
    have hmode : M (Pi.single (colorSumEquiv G.modes (Sum.inr i)) 1) =
        (a i)⁻¹ • Pi.single (colorSumEquiv G.modes (Sum.inr i)) 1 := by
      simpa only [colorSumEquiv_inr, whiteVector, M] using physicalT3ModeGauge_white a i
    rw [hmode]
    have hsmul := physicalT3AssignedSiteReadout_sum_smul G ({()} : Finset Unit)
      (fun _ => (a i)⁻¹) (fun _ => Pi.single (colorSumEquiv G.modes (Sum.inr i)) 1) α (x+t)
    simp only [Finset.sum_singleton] at hsmul
    rw [hsmul]
    simp only [uvAssignedSiteReadout_single, physicalT3AssignedSlotLabel, Equiv.symm_apply_apply,
      physicalT3AssignedSlotSiteCoefficient]
    have hl : (jetWhiteLabel (G.grid i).1).val % 2 ≠ 0 := by simp [jetWhiteLabel]
    by_cases he : jetWhiteLabel (G.grid i).1 = α
    · have hα : α.val % 2 ≠ 0 := he ▸ hl
      simp only [finiteVolumeBBFCharge, hα, ite_false, he, ite_true]
      have hχ := uvCharacter_translate_cancel ((G.grid i).2)⁻¹ x t
      rw [mul_left_comm]
      congr 1
      simpa only [a, AddChar.inv_apply'] using hχ
    · simp only [ite_eq_right he, mul_zero]

/-- The complete retained-leg readout on the actual native grid is
unchanged under simultaneous translation of its primitive and receiving
sites. It uses the same absorbed jet, cutoff and twist. -/
theorem physicalT3_uvRetainedSiteReadout_translate
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (t : X[T])
    (p : Fin (Fintype.card X[T]) × Fin 2) (α : Fin 4) (x : Q[T]) :
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
    physicalT3AssignedSiteReadout G
      (L (physicalTorusOuterWordVector (physicalT3NativeSiteTranslate T t p.1, p.2))) α
      (x + torusFirstStepModeQuotientEquiv T t) =
        physicalT3AssignedSiteReadout G (L (physicalTorusOuterWordVector p)) α x := by
  intro L
  let τ := physicalT3NativeSiteTranslate T t
  let M := physicalT3ModeGauge (fun i => (G.grid i).2 (torusFirstStepModeQuotientEquiv T t))
  have hword : gaussianGeneratorMap τ τ (physicalTorusOuterWordVector p) =
      physicalTorusOuterWordVector (τ p.1, p.2) := by
    by_cases hp : p.2 = 0 <;> simp [physicalTorusOuterWordVector, hp]
  have hmap := LinearMap.congr_fun (nativeUVRetained_comp_translate G S O cut r t)
    (physicalTorusOuterWordVector p)
  change M (L (physicalTorusOuterWordVector p)) =
    L (gaussianGeneratorMap τ τ (physicalTorusOuterWordVector p)) at hmap
  rw [← hword, ← hmap]
  exact physicalT3_uvAssignedSiteReadout_map_translation G _ α x _

end TiltedIsing.Impl.RG.Packet3
