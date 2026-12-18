-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTuple
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingGauge
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalLocalCumulant

/-! # Finite moving rows in the paired-word gauge

The same character sum is used for the periodic and lifted rows. The
endpoint phases retain the white-mode normalization of the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The finite moving multiplier row before insertion of the local phase. -/
noncomputable def torusFirstStepMovingPeriodicRow (T : RGTorusShape) (y : Fin 3 → ℂ)
    (m : ℝ × ℝ → ℂ) (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℂ :=
  (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℂ)⁻¹ *
    ∑ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      m (torusFirstStepActualModeMomentum y η) * η (-q)

/-- Removing the lift character splits into one phase at each endpoint. -/
theorem torusFirstStep_movingPeriodicRow_eq_gaugedLocal
    (T : RGTorusShape) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ) (x z : HexCoord) :
    let τ := torusFirstStepOrientationCharacter y
    torusFirstStepMovingPeriodicRow T y m
      (↑(torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z) :
        HexCoord ⧸ torusFirstStepModePeriodLattice T) =
      (τ (torusFirstStepModeCoordinates x))⁻¹ * τ (torusFirstStepModeCoordinates z) *
        torusFirstStepMovingLocalRow T y m
          (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z) := by
  intro τ
  let a := torusFirstStepModeCoordinates x
  let b := torusFirstStepModeCoordinates z
  let P := torusFirstStepMovingPeriodicRow T y m
    (↑(a-b) : HexCoord ⧸ torusFirstStepModePeriodLattice T)
  change P = (τ a)⁻¹ * τ b * (τ (a-b) * P)
  rw [sub_eq_add_neg a b, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  have ha : τ a ≠ 0 := (τ.val_isUnit a).ne_zero
  have hb : τ b ≠ 0 := (τ.val_isUnit b).ne_zero
  calc
    P = ((τ a)⁻¹ * τ a) * (τ b * (τ b)⁻¹) * P := by
      rw [inv_mul_cancel₀ ha, mul_inv_cancel₀ hb, one_mul, one_mul]
    _ = _ := by ring

/-- The fast covariance includes the common white-mode normalization.
The two factors act on the white row and black column respectively. -/
theorem torusFirstStep_movingFastRow_eq_gaugedLocal
    (T : RGTorusShape) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ) (w b : HexCoord) :
    let R := torusFirstStepModeCoordinates
    torusFirstStepModeGauge y * torusFirstStepMovingPeriodicRow T y m
      (↑(R w - R b) : HexCoord ⧸ torusFirstStepModePeriodLattice T) =
      torusFirstTreesWhiteSiteGauge y w *
        torusFirstStepMovingLocalRow T y m (R w - R b) *
        torusFirstTreesBlackSiteGauge y b := by
  intro R
  rw [torusFirstStep_movingPeriodicRow_eq_gaugedLocal T y m w b]
  unfold torusFirstTreesWhiteSiteGauge torusFirstTreesBlackSiteGauge
  ring

/-- Periodic moving external fields on the original paired sites. -/
noncomputable def torusFirstTreesMovingPeriodicField
    {n d : ℕ} (T : RGTorusShape) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ)
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (p : Fin n × Bool) : GeneratorSpace n × GeneratorSpace d :=
  let R := torusFirstStepModeCoordinates
  let E (x z : HexCoord) := torusFirstStepMovingPeriodicRow T y m
    (↑(R x - R z) : HexCoord ⧸ torusFirstStepModePeriodLattice T)
  if p.2 then (whiteVector p.1, fun j =>
    if (out j).2 then -(rB : ℂ) * E (out j).1 (site p.1) else 0)
  else (blackVector p.1, fun j =>
    if (out j).2 then 0 else (rW : ℂ) * E (site p.1) (out j).1)

/-- The same change of phase acts on both external colours. -/
theorem torusFirstTrees_movingPeriodicField_gauge
    {n d : ℕ} (T : RGTorusShape) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ)
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (p : Fin n × Bool) :
    let R := torusFirstStepModeCoordinates
    let b i := torusFirstTreesWhiteSiteGauge y (site i)
    let w i := torusFirstTreesBlackSiteGauge y (site i)
    let a j := torusFirstTreesLocalOutputGauge y (out j)
    ((torusFirstTreesFastDiagonalGauge b w).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _))
      (torusFirstTreesMovingPeriodicField T y m site out rB rW p) =
      (if p.2 then w p.1 else b p.1) •
        ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prodMap (gaussianDiagonalScale a))
          (torusFirstTreesLocalConnectedField (R ∘ site)
            (fun i => (R (out i).1, (out i).2)) rB rW (torusFirstStepMovingLocalRow T y m) p) := by
  intro R b w a
  have hg : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  rcases p with ⟨i,v⟩
  cases v
  · apply Prod.ext
    · simp [torusFirstTreesMovingPeriodicField, torusFirstTreesLocalConnectedField]
    · funext j
      by_cases h : (out j).2 = true
      · simp [torusFirstTreesMovingPeriodicField, torusFirstTreesLocalConnectedField,
          gaussianDiagonalScale, h]
      · simp only [torusFirstTreesMovingPeriodicField, torusFirstTreesLocalConnectedField,
          Bool.false_eq_true, ite_false, LinearMap.prodMap_apply, Prod.smul_snd,
          gaussianDiagonalScale, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, h]
        simp only [LinearMap.id_apply, h, Function.comp_apply]
        rw [torusFirstStep_movingPeriodicRow_eq_gaugedLocal]
        simp only [a, b, torusFirstTreesLocalOutputGauge, h, Bool.false_eq_true, ite_false,
          torusFirstTreesWhiteSiteGauge, R]
        ring
  · apply Prod.ext
    · simp [torusFirstTreesMovingPeriodicField, torusFirstTreesLocalConnectedField]
    · funext j
      by_cases h : (out j).2 = true
      · simp only [torusFirstTreesMovingPeriodicField, torusFirstTreesLocalConnectedField,
          ite_true, LinearMap.prodMap_apply, Prod.smul_snd, gaussianDiagonalScale,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, h]
        simp only [LinearMap.id_apply, h, ite_true, Function.comp_apply]
        rw [torusFirstStep_movingPeriodicRow_eq_gaugedLocal]
        simp only [a, w, torusFirstTreesLocalOutputGauge, h, ite_true,
          torusFirstTreesBlackSiteGauge, R]
        field_simp
      · simp [torusFirstTreesMovingPeriodicField, torusFirstTreesLocalConnectedField,
          gaussianDiagonalScale, h]

end TiltedIsing.Impl.RG
