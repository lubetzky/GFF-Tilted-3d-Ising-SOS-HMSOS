-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgCoordinateBridge
public import TiltedIsing.Impl.RG.HmsosRgShapeCollection

/-! # Actual data for the HMSOS RG record

Definition 4.3 [`def:rg-admissible`]; §6.2.3 [`sec:hmsos-rooting`]. The planar family is evaluated in
sorting coordinates and transported back to the generic physical chart.
Only temperatures in `betaRange` are used. For a total function on ℝ,
the value below its threshold is the value at the threshold.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris Filter Topology
noncomputable section

namespace HmsosRgAssemblyData
variable {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K}

/-- Temperature restricted to the range of the verified core. -/
def temperature (D : HmsosRgVerifiedCore K hK) (β : ℝ) : ℝ := max D.betaThreshold β

/-- The source temperature range, after one uniform threshold. -/
def betaRange (D : HmsosRgVerifiedCore K hK) : Set ℝ := Set.Ici D.betaThreshold

/-- The actual planar coefficient triple in physical diagonal coordinates. -/
def planarParts (D : HmsosRgVerifiedCore K hK) (β : ℝ) (P : RGPlanarPattern) : ℝ × ℝ × ℝ :=
  hmsosRgPlanarRealParts (temperature D β) (D.radiusTwo _ (le_max_left _ _))
    (hmsosRgInverseRotate P)

/-- The actual canonical torus coefficient triple on the allowed physical tori. -/
def torusParts (D : HmsosRgVerifiedCore K hK) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) : ℝ × ℝ × ℝ :=
  let p := hmsosRgShapePeriods T hT
  hmsosRgRealParts K hK (temperature D β) (D.radiusTwo _ (le_max_left _ _)) T
    p.1 p.2.1 p.2.2 (hmsosRgShapePeriods_lattice T hT) P

/-- A common thin rate, also at most one for the size lower bound. -/
def c₀ (D : HmsosRgVerifiedCore K hK) : ℝ := min D.c₀ 1

/-- A uniform count constant, including all zero-coefficient inputs. -/
def C₀ (D : HmsosRgVerifiedCore K hK) : ℝ := max (D.C₀ : ℝ) 20736

/-- One constant covers both bounded shape and the torus entropy correction. -/
def shapeConstant (D : HmsosRgVerifiedCore K hK) : ℝ :=
  max D.entropyCorrection (Classical.choose (hmsosRgTori_bounded K hK))

/-- Coefficients and envelopes carry no additional auxiliary parameter. -/
def planarCoefficient (D : HmsosRgVerifiedCore K hK) (β : ℝ) (_ : Unit)
    (P : RGPlanarPattern) : ℝ := (planarParts D β P).1

def planarThinEnvelope (D : HmsosRgVerifiedCore K hK) (β : ℝ) (_ : Unit)
    (P : RGPlanarPattern) : ℝ := (planarParts D β P).2.1

def planarFatEnvelope (D : HmsosRgVerifiedCore K hK) (β : ℝ) (_ : Unit)
    (P : RGPlanarPattern) : ℝ := (planarParts D β P).2.2

def torusCoefficient (D : HmsosRgVerifiedCore K hK) (β : ℝ) (_ : Unit)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) : ℝ :=
  (torusParts D β T hT P).1

def torusThinEnvelope (D : HmsosRgVerifiedCore K hK) (β : ℝ) (_ : Unit)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) : ℝ :=
  (torusParts D β T hT P).2.1

def torusFatEnvelope (D : HmsosRgVerifiedCore K hK) (β : ℝ) (_ : Unit)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) : ℝ :=
  (torusParts D β T hT P).2.2

/-- An exponential superset of the nonzero thin supports; including zeros
makes the generic classification total, without changing any envelope. -/
def planarThin (_D : HmsosRgVerifiedCore K hK) (_β : ℝ) (_ξ : Unit)
    (_P : RGPlanarPattern) : Prop := True

def torusThin (_D : HmsosRgVerifiedCore K hK) (_β : ℝ) (_ξ : Unit)
    (T : RGTorusShape) (_hT : T ∈ hmsosRgTori K) (_P : RGTorusPattern T) : Prop := True

/-- Fat supports are precisely those with a nonzero fat envelope. -/
def planarFat (D : HmsosRgVerifiedCore K hK) (β : ℝ) (ξ : Unit)
    (P : RGPlanarPattern) : Prop := planarFatEnvelope D β ξ P ≠ 0

def torusFat (D : HmsosRgVerifiedCore K hK) (β : ℝ) (ξ : Unit)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) : Prop :=
  torusFatEnvelope D β ξ T hT P ≠ 0

/-- Numeric envelope fields, after the fixed coordinate change and constant normalization. -/
theorem planar_bounds (D : HmsosRgVerifiedCore K hK) (β : ℝ) (hβ : β ∈ betaRange D)
    (P : RGPlanarPattern) :
    let b := planarParts D β P
    0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ |b.1| ≤ b.2.1+b.2.2 ∧
      b.2.1 ≤ Real.exp (-c₀ D*β^(2/5 : ℝ)*rgPlanarPatternSize P) ∧
      b.2.2 ≤ Real.exp (D.epsilon β*rgPlanarPatternSize P) := by
  have ht : temperature D β = β := max_eq_right hβ
  have hb := D.planar_real_envelopes β hβ (hmsosRgInverseRotate P)
  simp only [hmsosRgInverseRotate_size] at hb
  dsimp only [planarParts]
  simp only [temperature,max_eq_right hβ]
  refine ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1.trans ?_,hb.2.2.2.2⟩
  apply Real.exp_le_exp.mpr
  have hc := min_le_left D.c₀ 1
  have hp : 0 ≤ β^(2/5 : ℝ) := Real.rpow_nonneg (D.betaThreshold_pos.le.trans hβ) _
  have hs : (0 : ℝ) ≤ rgPlanarPatternSize P := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc) hp) hs

/-- Torus numeric envelopes use the same normalized thin rate. -/
theorem torus_bounds (D : HmsosRgVerifiedCore K hK) (β : ℝ) (hβ : β ∈ betaRange D)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) :
    let b := torusParts D β T hT P
    0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ |b.1| ≤ b.2.1+b.2.2 ∧
      b.2.1 ≤ Real.exp (-c₀ D*β^(2/5 : ℝ)*rgTorusPatternSize P) ∧
      b.2.2 ≤ Real.exp (D.epsilon β*rgTorusPatternSize P) := by
  let p := hmsosRgShapePeriods T hT
  have hn : 1000 ≤ (p.1 : ℕ) := (hmsosRgShapePeriods_spec T hT).1.1
  have ht : temperature D β = β := max_eq_right hβ
  have hb := D.torus_real_envelopes β hβ T
    p.1 p.2.1 p.2.2 hn (hmsosRgShapePeriods_lattice T hT) P
  dsimp only [torusParts]
  simp only [temperature,max_eq_right hβ]
  refine ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1.trans ?_,hb.2.2.2.2⟩
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_left D.c₀ 1)) (Real.rpow_nonneg (D.betaThreshold_pos.le.trans hβ) _))
      (Nat.cast_nonneg _)

/-- Positivity on every matching sector, with the actual coefficient function. -/
theorem torus_positive (D : HmsosRgVerifiedCore K hK) (β : ℝ) (ξ : Unit)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (M : RGTorusPerfectEdgeMatching T) :
    0 < rgTorusPatternCompletion (torusCoefficient D β ξ T hT) M.1 := by
  let p := hmsosRgShapePeriods T hT
  exact ((D.positive (temperature D β) (le_max_left _ _)).torus T p.1 p.2.1 p.2.2
    (hmsosRgShapePeriods_spec T hT).1.1 (hmsosRgShapePeriods_lattice T hT)).2.2 M

/-- The chosen shape constant bounds every allowed torus. -/
theorem bounded_shape (D : HmsosRgVerifiedCore K hK) (T : RGTorusShape)
    (hT : T ∈ hmsosRgTori K) : rgTorusShapeNorm T ≤ shapeConstant D :=
  ((Classical.choose_spec (hmsosRgTori_bounded K hK)).2 T hT).trans (le_max_right _ _)

end HmsosRgAssemblyData
end
end TiltedIsing.Impl.RG
