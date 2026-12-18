-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistAssembly
public import TiltedIsing.Impl.RG.OverlappingWitnessBerezinInsertion
public import TiltedIsing.Impl.RG.DiracParityBerezinChange
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.Dual

import Mathlib.Tactic

/-! # Site coordinates and shifted Fourier modes for the torus first step

The site carrier of `rgBerezinTorusKernel` uses the honeycomb coordinate shifts
`(0,-1)`, `(1,0)`, and `0`, with frozen orientation weights `(c,b,a)`. The source Kasteleyn
symbol uses orientation 2 as its constant `a` term. This module records that actual unimodular
coordinate change and its boundary-character gauge.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge

/-- The unimodular coordinate change taking the frozen directions relative to orientation 2 to
the source Kasteleyn coordinate vectors (§5.1 [`sec:fat-determinant`]). -/
def torusFirstStepModeCoordinates : HexCoord ≃+ HexCoord where
  toFun x := (x.1, -x.2)
  invFun x := (x.1, -x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

@[simp] theorem torusFirstStepModeCoordinates_offset_zero :
    torusFirstStepModeCoordinates (honeycombOffset 2 - honeycombOffset 2) = (0, 0) := by
  simp [torusFirstStepModeCoordinates, honeycombOffset]

@[simp] theorem torusFirstStepModeCoordinates_offset_one :
    torusFirstStepModeCoordinates (honeycombOffset 1 - honeycombOffset 2) = (1, 0) := by
  simp [torusFirstStepModeCoordinates, honeycombOffset]

@[simp] theorem torusFirstStepModeCoordinates_offset_two :
    torusFirstStepModeCoordinates (honeycombOffset 0 - honeycombOffset 2) = (0, 1) := by
  simp [torusFirstStepModeCoordinates, honeycombOffset]

/-- The period subgroup in the source's Kasteleyn coordinates. -/
def torusFirstStepModePeriodLattice (T : RGTorusShape) : AddSubgroup HexCoord :=
  AddSubgroup.map torusFirstStepModeCoordinates.toAddMonoidHom
    (rgPeriodLattice T.basis)

/-- The site quotient and the quotient in Kasteleyn mode coordinates are canonically
isomorphic. -/
noncomputable def torusFirstStepModeQuotientEquiv (T : RGTorusShape) :
    (HexCoord ⧸ rgPeriodLattice T.basis) ≃+
      (HexCoord ⧸ torusFirstStepModePeriodLattice T) :=
  QuotientAddGroup.congr (rgPeriodLattice T.basis)
    (torusFirstStepModePeriodLattice T) torusFirstStepModeCoordinates (by rfl)

noncomputable instance torusFirstStepModeQuotientFinite (T : RGTorusShape) :
    Finite (HexCoord ⧸ torusFirstStepModePeriodLattice T) := by
  letI : Finite (HexCoord ⧸ rgPeriodLattice T.basis) :=
    Finite.of_injective (fun q => (q, false))
      (fun q r h => congrArg Prod.fst h)
  exact Finite.of_injective (torusFirstStepModeQuotientEquiv T).symm
    (torusFirstStepModeQuotientEquiv T).symm.injective

noncomputable instance torusFirstStepModeQuotientFintype (T : RGTorusShape) :
    Fintype (HexCoord ⧸ torusFirstStepModePeriodLattice T) :=
  Fintype.ofFinite _

/-- The black site represented by a coordinate in the transformed quotient. -/
noncomputable def torusFirstStepBlackSite (T : RGTorusShape)
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    HexCoord ⧸ rgPeriodLattice T.basis :=
  (torusFirstStepModeQuotientEquiv T).symm q

/-- White sites are shifted by orientation 2, the frozen `a` edge, before applying the mode
coordinates, so orientations 2, 1, and 0 become `0`, `e₁`, and `e₂`. -/
noncomputable def torusFirstStepWhiteSite (T : RGTorusShape)
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    HexCoord ⧸ rgPeriodLattice T.basis :=
  (torusFirstStepModeQuotientEquiv T).symm q +
    (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (honeycombOffset 2)

/-- The actual `rgBerezinTorusKernel`, with its black and white coordinates relabelled by the
source mode coordinates. -/
noncomputable def rgBerezinModeKernelRaw {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    Matrix (HexCoord ⧸ torusFirstStepModePeriodLattice T)
      (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ :=
  fun q r => rgBerezinTorusKernel w y
    ((rgBerezinCoordinateIndex T).symm (torusFirstStepBlackSite T q))
    ((rgBerezinCoordinateIndex T).symm (torusFirstStepWhiteSite T r))

/-- Unit-modulus white-coordinate gauge removing the phase of the frozen orientation-2 edge.
It is defined for every twist; on the unitary source carrier it equals `y 2⁻¹`. -/
noncomputable def torusFirstStepModeGauge (y : Fin 3 → ℂ) : ℂ :=
  Complex.exp (Complex.I * (-(y 2).arg : ℂ))

/-- The reindexed kernel entries are exactly the three labelled edge shifts of the actual
`rgBerezinTorusKernel`. The first white shift is absorbed into the color-coordinate gauge. -/
theorem rgBerezinModeKernelRaw_apply {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (q r : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    rgBerezinModeKernelRaw w y q r =
      ∑ d : Fin 3, if r = q +
        ((QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset d)) -
          (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset 2))) then
          rgBerezinLiquidEdgeWeight w d * y d else 0 := by
  classical
  let e := torusFirstStepModeQuotientEquiv T
  let idx := rgBerezinCoordinateIndex T
  let q₀ := e.symm q
  let r₀ := e.symm r
  let b := idx.symm q₀
  let v := idx.symm (r₀ + (QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    (honeycombOffset 2)))
  change rgBerezinTorusKernel w y b v = _
  rw [rgBerezinTorusKernel_apply_eq_directions]
  have hpair (d : Fin 3) :
      (rgBerezinOrbitPair (rgBerezinEdgeAt b d)).2 =
        idx.symm (q₀ + (QuotientAddGroup.mk' (rgPeriodLattice T.basis)
          (honeycombOffset d))) := by
    simp [rgBerezinOrbitPair, rgBerezinEdgeAt, rgBerezinBlackEndpoint,
      rgBerezinWhiteEndpoint, rgTorusEdgeWhiteEndpoint, quotientNeighbor, idx, b, q₀]
  have hcondition (d : Fin 3) :
      (idx.symm (q₀ + (QuotientAddGroup.mk' (rgPeriodLattice T.basis)
          (honeycombOffset d))) = v) ↔
        r = q + ((QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset d)) -
          (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset 2))) := by
    change idx.symm (q₀ + (QuotientAddGroup.mk' (rgPeriodLattice T.basis)
        (honeycombOffset d))) =
      idx.symm (r₀ + (QuotientAddGroup.mk' (rgPeriodLattice T.basis)
        (honeycombOffset 2))) ↔ _
    have hinj : idx.symm (q₀ + (QuotientAddGroup.mk' (rgPeriodLattice T.basis)
        (honeycombOffset d))) =
          idx.symm (r₀ + (QuotientAddGroup.mk' (rgPeriodLattice T.basis)
            (honeycombOffset 2))) ↔
        q₀ + (QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset d)) =
          r₀ + (QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset 2)) := by
      constructor
      · intro h
        simpa using congrArg idx h
      · intro h
        exact congrArg idx.symm h
    rw [hinj]
    let D := QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
      (torusFirstStepModeCoordinates (honeycombOffset d))
    let Z := QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
      (torusFirstStepModeCoordinates (honeycombOffset 2))
    have h0 : e (QuotientAddGroup.mk' (rgPeriodLattice T.basis)
        (honeycombOffset 2)) = Z := by
      simp [Z, e, torusFirstStepModeQuotientEquiv, QuotientAddGroup.congr,
        QuotientAddGroup.map_mk']
    have hd : e (QuotientAddGroup.mk' (rgPeriodLattice T.basis)
        (honeycombOffset d)) = D := by
      simp [D, e, torusFirstStepModeQuotientEquiv, QuotientAddGroup.congr,
        QuotientAddGroup.map_mk']
    have hq : e q₀ = q := e.apply_symm_apply q
    have hr₀ : e r₀ = r := e.apply_symm_apply r
    have hmap :
        (q₀ + QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset d) =
          r₀ + QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset 2)) ↔
        q + D = r + Z := by
      constructor
      · intro h
        have hm := congrArg e h
        simp only [map_add, hq, hr₀, hd, h0] at hm
        exact hm
      · intro h
        apply e.injective
        calc
          e (q₀ + QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset d)) =
              q + D := by simp only [map_add, hq, hd]
          _ = r + Z := h
          _ = e (r₀ + QuotientAddGroup.mk' (rgPeriodLattice T.basis)
                (honeycombOffset 2)) := by simp only [map_add, hr₀, h0]
    have hdiff : (q + D = r + Z) ↔ r = q + (D - Z) := by
      constructor
      · intro h
        calc
          r = (r + Z) - Z := by abel
          _ = (q + D) - Z := by rw [← h]
          _ = q + (D - Z) := by abel
      · intro h
        calc
          q + D = (q + (D - Z)) + Z := by abel
          _ = r + Z := by rw [h]
    constructor
    · intro h
      simpa [D, Z] using hdiff.mp (hmap.mp h)
    · intro h
      exact hmap.mpr (hdiff.mpr (by simpa [D, Z] using h))
  apply Finset.sum_congr rfl
  intro d hd
  rw [hpair]
  have hite :
      (if idx.symm (q₀ + (QuotientAddGroup.mk' (rgPeriodLattice T.basis)
          (honeycombOffset d))) = v then
          rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b d) else 0) =
        (if r = q + ((QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset d)) -
          (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset 2))) then
          rgBerezinLiquidEdgeWeight w d * y d else 0) := by
    by_cases hc : idx.symm (q₀ + (QuotientAddGroup.mk' (rgPeriodLattice T.basis)
        (honeycombOffset d))) = v
    · have hr := (hcondition d).mp hc
      rw [if_pos hc, if_pos hr]
      simp only [rgBerezinEdgeCoefficient, rgBerezinLiquidEdgeWeight,
        rgBerezinEdgeAt]
      by_cases h0 : d = 0
      · simp [h0]
      · by_cases h1 : d = 1 <;> simp [h0, h1]
    · have hr : ¬ r = q + ((QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
        (torusFirstStepModeCoordinates (honeycombOffset d)) -
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
        (torusFirstStepModeCoordinates (honeycombOffset 2))) := by
          intro h
          exact hc ((hcondition d).mpr h)
      rw [if_neg hc, if_neg hr]
  exact hite

/-- The mode kernel after the twist-dependent white-field gauge. It is the raw reindexed
quadratic kernel divided by the unit phase `y 2`, so orientation 2 contributes the source's
constant `a` coefficient. -/
noncomputable def rgBerezinModeKernel {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    Matrix (HexCoord ⧸ torusFirstStepModePeriodLattice T)
      (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ :=
  fun q r => torusFirstStepModeGauge y * rgBerezinModeKernelRaw w y q r

/-- Entries of the gauge-normalized mode kernel have the frozen three-direction coefficients. -/
theorem rgBerezinModeKernel_apply {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (q r : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    rgBerezinModeKernel w y q r =
      ∑ d : Fin 3, if r = q +
        ((QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset d)) -
          (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset 2))) then
          torusFirstStepModeGauge y * (rgBerezinLiquidEdgeWeight w d * y d) else 0 := by
  rw [rgBerezinModeKernel, rgBerezinModeKernelRaw_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs <;> simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The finite Fourier eigenvector identity for a translation-invariant kernel whose three
displacements are `0`, `e₁`, and `e₂`. -/
theorem finiteThreeDirectionKernel_characterEigenvector
    {Q : Type} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (d : Fin 3 → Q) (c : Fin 3 → ℂ)
    (K : Matrix Q Q ℂ)
    (hK : ∀ q r, K q r = ∑ j : Fin 3, if r = q + d j then c j else 0)
    (η : AddChar Q ℂ) (q : Q) :
    (∑ r : Q, K q r * η (-r)) =
      η (-q) * ∑ j : Fin 3, c j * η (-d j) := by
  calc
    (∑ r : Q, K q r * η (-r)) =
        ∑ r : Q, (∑ j : Fin 3, if r = q + d j then c j else 0) * η (-r) := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [hK q r]
    _ = ∑ r : Q, ∑ j : Fin 3,
        (if r = q + d j then c j else 0) * η (-r) := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.sum_mul]
    _ = ∑ j : Fin 3, ∑ r : Q,
        (if r = q + d j then c j else 0) * η (-r) := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, c j * η (-(q + d j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_eq_single (q + d j)]
          · simp
          · intro r hr hne
            simp [hne]
          · simp
    _ = η (-q) * ∑ j : Fin 3, c j * η (-d j) := by
          simp only [neg_add, AddChar.map_add_eq_mul]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring

/-- The finite-character eigenvector identity for the actual torus Berezin kernel after the
unimodular site relabelling above. In particular, this diagonalizes the kernel whose entries
are used by `rgBerezin`, including the direction weights and the first-edge gauge shift
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem rgBerezinModeKernel_characterEigenvector {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    (∑ r : HexCoord ⧸ torusFirstStepModePeriodLattice T,
      rgBerezinModeKernel w y q r * η (-r)) =
      η (-q) * ∑ d : Fin 3,
        (torusFirstStepModeGauge y * (rgBerezinLiquidEdgeWeight w d * y d)) *
          η (-((QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset d)) -
          (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset 2)))) := by
  exact finiteThreeDirectionKernel_characterEigenvector
    (fun d : Fin 3 =>
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset d)) -
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 2)))
    (fun d : Fin 3 => torusFirstStepModeGauge y *
      (rgBerezinLiquidEdgeWeight w d * y d))
    (rgBerezinModeKernel w y)
    (by
      intro q r
      exact rgBerezinModeKernel_apply w y q r)
    η q

/-- The two phase variables of the actual oriented torus kernel are the values of one unitary
boundary character in the transformed site coordinates. -/
noncomputable def torusFirstStepOrientationAngle (y : Fin 3 → ℂ)
    (x : ℤ × ℤ) : ℝ := (x.1 : ℝ) * ((torusFirstStepModeGauge y * y 1).arg) +
      (x.2 : ℝ) * ((torusFirstStepModeGauge y * y 0).arg)

/-- Boundary phase character determined by the two unitary orientation variables. -/
noncomputable def torusFirstStepOrientationCharacter (y : Fin 3 → ℂ) :
    AddChar (ℤ × ℤ) ℂ where
  toFun x := Complex.exp (Complex.I * (torusFirstStepOrientationAngle y x : ℂ))
  map_zero_eq_one' := by simp [torusFirstStepOrientationAngle]
  map_add_eq_mul' x z := by
    have ha : torusFirstStepOrientationAngle y (x + z) =
        torusFirstStepOrientationAngle y x + torusFirstStepOrientationAngle y z := by
      simp [torusFirstStepOrientationAngle, Prod.fst_add, Prod.snd_add,
        Int.cast_add]
      ring
    rw [ha, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem torusFirstStepOrientationCharacter_norm (y : Fin 3 → ℂ)
    (x : ℤ × ℤ) : ‖torusFirstStepOrientationCharacter y x‖ = 1 := by
  simp [torusFirstStepOrientationCharacter, Complex.norm_exp_I_mul_ofReal]

theorem torusFirstStepOrientationCharacter_generators (y : Fin 3 → ℂ)
    (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1) :
    torusFirstStepOrientationCharacter y (1, 0) = torusFirstStepModeGauge y * y 1 ∧
      torusFirstStepOrientationCharacter y (0, 1) = torusFirstStepModeGauge y * y 0 := by
  constructor
  · simp [torusFirstStepOrientationCharacter, torusFirstStepOrientationAngle]
    have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
      rw [torusFirstStepModeGauge]
      simpa only [Complex.ofReal_neg] using
        Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
    have hratio : ‖torusFirstStepModeGauge y * y 1‖ = 1 := by
      rw [norm_mul, hg, h₁]
      norm_num
    have harg := Complex.norm_mul_exp_arg_mul_I (torusFirstStepModeGauge y * y 1)
    rw [hratio] at harg
    calc
      Complex.exp (Complex.I * ((torusFirstStepModeGauge y * y 1).arg : ℂ)) =
          Complex.exp (((torusFirstStepModeGauge y * y 1).arg : ℂ) * Complex.I) := by
            congr 1
            ring
      _ = torusFirstStepModeGauge y * y 1 := by simpa using harg
  · simp [torusFirstStepOrientationCharacter, torusFirstStepOrientationAngle]
    have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
      rw [torusFirstStepModeGauge]
      simpa only [Complex.ofReal_neg] using
        Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
    have hratio : ‖torusFirstStepModeGauge y * y 0‖ = 1 := by
      rw [norm_mul, hg, h₀, norm_one]
      norm_num
    have harg := Complex.norm_mul_exp_arg_mul_I (torusFirstStepModeGauge y * y 0)
    rw [hratio] at harg
    calc
      Complex.exp (Complex.I * ((torusFirstStepModeGauge y * y 0).arg : ℂ)) =
          Complex.exp (((torusFirstStepModeGauge y * y 0).arg : ℂ) * Complex.I) := by
            congr 1
            ring
      _ = torusFirstStepModeGauge y * y 0 := by simpa using harg

/-- The diagonal scalar of the actual mode kernel, indexed by a quotient character. -/
noncomputable def rgBerezinModeSymbol {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) : ℂ :=
  ∑ d : Fin 3, (torusFirstStepModeGauge y * (rgBerezinLiquidEdgeWeight w d * y d)) *
    η (-((QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
      (torusFirstStepModeCoordinates (honeycombOffset d)) -
    (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
      (torusFirstStepModeCoordinates (honeycombOffset 2))))

/-- The actual kernel eigenvalue is the liquid Kasteleyn symbol at the momentum of the
boundary-character-shifted quotient mode, with the sign fixed by the `η (-r)` Fourier
convention. -/
theorem rgBerezinModeSymbol_eq_kasteleyn {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    rgBerezinModeSymbol w y η =
      kasteleynSymbol w
        (-infraredCharacterMomentum
          (infraredShiftedCharacter (torusFirstStepModePeriodLattice T)
            (torusFirstStepOrientationCharacter y) η)) := by
  let τ := torusFirstStepOrientationCharacter y
  let α := infraredShiftedCharacter (torusFirstStepModePeriodLattice T) τ η
  let p := infraredCharacterMomentum α
  have hτ := torusFirstStepOrientationCharacter_norm y
  have hgens := torusFirstStepOrientationCharacter_generators y hy₀ hy₁ hy₂
  have hα : ∀ x : ℤ × ℤ, ‖α x‖ = 1 := by
    intro x
    simp [α, τ, infraredShiftedCharacter, AddChar.div_apply,
      AddChar.compAddMonoidHom_apply, hτ x, η.norm_apply]
  have hα₁ : α (1, 0) = (torusFirstStepModeGauge y * y 1) * η (-((QuotientAddGroup.mk'
      (torusFirstStepModePeriodLattice T)) (1, 0))) := by
    calc
      α (1, 0) = τ (1, 0) * η
          (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (-(1, 0))) := by
        simp [α, infraredShiftedCharacter, AddChar.div_apply,
          AddChar.compAddMonoidHom_apply]
      _ = (torusFirstStepModeGauge y * y 1) * η (-((QuotientAddGroup.mk'
          (torusFirstStepModePeriodLattice T)) (1, 0))) := by
        rw [hgens.1]
        congr 1
  have hα₂ : α (0, 1) = (torusFirstStepModeGauge y * y 0) * η (-((QuotientAddGroup.mk'
      (torusFirstStepModePeriodLattice T)) (0, 1))) := by
    calc
      α (0, 1) = τ (0, 1) * η
          (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (-(0, 1))) := by
        simp [α, infraredShiftedCharacter, AddChar.div_apply,
          AddChar.compAddMonoidHom_apply]
      _ = (torusFirstStepModeGauge y * y 0) * η (-((QuotientAddGroup.mk'
          (torusFirstStepModePeriodLattice T)) (0, 1))) := by
        rw [hgens.2]
        congr 1
  have hplane₁ : α (1, 0) = Complex.exp (Complex.I * ((-p).1 : ℂ)) := by
    calc
      α (1, 0) = Complex.exp (-Complex.I *
          (momentumPairing p (1, 0) : ℂ)) :=
        by simpa [p] using infraredCharacterMomentum_apply α hα (1, 0)
      _ = Complex.exp (Complex.I * ((-p).1 : ℂ)) := by
        congr 1
        simp [momentumPairing, p, infraredCharacterMomentum]
  have hplane₂ : α (0, 1) = Complex.exp (Complex.I * ((-p).2 : ℂ)) := by
    calc
      α (0, 1) = Complex.exp (-Complex.I *
          (momentumPairing p (0, 1) : ℂ)) :=
        by simpa [p] using infraredCharacterMomentum_apply α hα (0, 1)
      _ = Complex.exp (Complex.I * ((-p).2 : ℂ)) := by
        congr 1
        simp [momentumPairing, p, infraredCharacterMomentum]
  have hcoord₁ : torusFirstStepModeCoordinates (honeycombOffset 1) -
      torusFirstStepModeCoordinates (honeycombOffset 2) = (1, 0) := by
    simp [torusFirstStepModeCoordinates, honeycombOffset]
  have hcoord₂ : torusFirstStepModeCoordinates (honeycombOffset 0) -
      torusFirstStepModeCoordinates (honeycombOffset 2) = (0, 1) := by
    simp [torusFirstStepModeCoordinates, honeycombOffset]
  have hdir₁ :
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 1)) -
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 2)) =
        QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (1, 0) := by
    have hm := congrArg (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)) hcoord₁
    simpa [map_sub] using hm
  have hdir₂ :
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 0)) -
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 2)) =
        QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (0, 1) := by
    have hm := congrArg (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)) hcoord₂
    simpa [map_sub] using hm
  have hdir₁neg :
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 2)) -
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 1)) =
        -QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (1, 0) := by
    calc
      _ = -((QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 1)) -
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 2))) := by abel
      _ = _ := by rw [hdir₁]
  have hdir₂neg :
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 2)) -
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 0)) =
        -QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (0, 1) := by
    calc
      _ = -((QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 0)) -
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates (honeycombOffset 2))) := by abel
      _ = _ := by rw [hdir₂]
  have hvalue₁ : (torusFirstStepModeGauge y * y 1) * η (-((QuotientAddGroup.mk'
      (torusFirstStepModePeriodLattice T)) (1, 0))) =
      Complex.exp (Complex.I * ((-p).1 : ℂ)) := by
    calc
      (torusFirstStepModeGauge y * y 1) * η (-((QuotientAddGroup.mk'
          (torusFirstStepModePeriodLattice T)) (1, 0))) = α (1, 0) := hα₁.symm
      _ = Complex.exp (Complex.I * ((-p).1 : ℂ)) := hplane₁
  have hvalue₂ : (torusFirstStepModeGauge y * y 0) * η (-((QuotientAddGroup.mk'
      (torusFirstStepModePeriodLattice T)) (0, 1))) =
      Complex.exp (Complex.I * ((-p).2 : ℂ)) := by
    calc
      (torusFirstStepModeGauge y * y 0) * η (-((QuotientAddGroup.mk'
          (torusFirstStepModePeriodLattice T)) (0, 1))) = α (0, 1) := hα₂.symm
      _ = Complex.exp (Complex.I * ((-p).2 : ℂ)) := hplane₂
  have hmk₁ : QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (1, 0) =
      (((1, 0) : HexCoord) : HexCoord ⧸ torusFirstStepModePeriodLattice T) := rfl
  have hmk₂ : QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (0, 1) =
      (((0, 1) : HexCoord) : HexCoord ⧸ torusFirstStepModePeriodLattice T) := rfl
  have hvalue₁cast : (torusFirstStepModeGauge y * y 1) * η (-(((1, 0) : HexCoord) : HexCoord ⧸
      torusFirstStepModePeriodLattice T)) =
      Complex.exp (Complex.I * ((-p).1 : ℂ)) := by
    simpa only [hmk₁] using hvalue₁
  have hvalue₂cast : (torusFirstStepModeGauge y * y 0) * η (-(((0, 1) : HexCoord) : HexCoord ⧸
      torusFirstStepModePeriodLattice T)) =
      Complex.exp (Complex.I * ((-p).2 : ℂ)) := by
    simpa only [hmk₂] using hvalue₂
  have hphase : torusFirstStepModeGauge y * y 2 = 1 := by
    have harg := Complex.norm_mul_exp_arg_mul_I (y 2)
    rw [hy₂] at harg
    have hunit : Complex.exp (Complex.I * ((y 2).arg : ℂ)) = y 2 := by
      calc
        Complex.exp (Complex.I * ((y 2).arg : ℂ)) =
            Complex.exp (((y 2).arg : ℂ) * Complex.I) := by congr 1; ring
        _ = y 2 := by simpa [hy₂] using harg
    calc
      torusFirstStepModeGauge y * y 2 =
      Complex.exp (Complex.I * (-(y 2).arg : ℂ)) *
            Complex.exp (Complex.I * ((y 2).arg : ℂ)) := by rw [hunit]; rfl
      _ = Complex.exp (Complex.I * (-(y 2).arg : ℂ) +
          Complex.I * ((y 2).arg : ℂ)) := by rw [← Complex.exp_add]
      _ = 1 := by
        have hz : Complex.I * (-(y 2).arg : ℂ) +
            Complex.I * ((y 2).arg : ℂ) = 0 := by ring
        rw [hz]
        simp
  have hterm₀ : (torusFirstStepModeGauge y * ((w.c : ℂ) * y 0)) *
      η (-(((0, 1) : HexCoord) :
      HexCoord ⧸ torusFirstStepModePeriodLattice T)) =
      (w.c : ℂ) * Complex.exp (Complex.I * ((-p).2 : ℂ)) := by
    calc
      _ = (w.c : ℂ) * ((torusFirstStepModeGauge y * y 0) * η (-(((0, 1) : HexCoord) :
          HexCoord ⧸ torusFirstStepModePeriodLattice T))) := by ring
      _ = _ := by rw [hvalue₂cast]
  have hterm₁ : (torusFirstStepModeGauge y * ((w.b : ℂ) * y 1)) *
      η (-(((1, 0) : HexCoord) :
      HexCoord ⧸ torusFirstStepModePeriodLattice T)) =
      (w.b : ℂ) * Complex.exp (Complex.I * ((-p).1 : ℂ)) := by
    calc
      _ = (w.b : ℂ) * ((torusFirstStepModeGauge y * y 1) * η (-(((1, 0) : HexCoord) :
          HexCoord ⧸ torusFirstStepModePeriodLattice T))) := by ring
      _ = _ := by rw [hvalue₁cast]
  have hterm₂ : torusFirstStepModeGauge y * ((w.a : ℂ) * y 2) = w.a := by
    calc
      _ = (w.a : ℂ) * (torusFirstStepModeGauge y * y 2) := by ring
      _ = w.a := by rw [hphase]; simp
  unfold rgBerezinModeSymbol
  rw [Fin.sum_univ_three]
  rw [hdir₁, hdir₂]
  simp [rgBerezinLiquidEdgeWeight]
  rw [hterm₀, hterm₁, hterm₂]
  simp [kasteleynSymbol, p, α, τ, hphase]
  ring

/-- Inversion of finite quotient characters, which converts the Fourier convention
`η (-q)` used by the kernel into the character-basis convention. -/
noncomputable def torusFirstStepCharacterInversionEquiv
    (Q : Type) [AddCommGroup Q] : AddChar Q ℂ ≃ AddChar Q ℂ where
  toFun η := η⁻¹
  invFun η := η⁻¹
  left_inv η := by simp
  right_inv η := by simp

/-- The complete Fourier basis on the transformed torus quotient, ordered so its basis vectors
are `η (-q)`. It spans every site function on the quotient. -/
noncomputable def rgBerezinModeFourierBasis {T : RGTorusShape} :
    Module.Basis (AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) ℂ
      ((HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) :=
  (AddChar.complexBasis (HexCoord ⧸ torusFirstStepModePeriodLattice T)).reindex
    (torusFirstStepCharacterInversionEquiv
      (HexCoord ⧸ torusFirstStepModePeriodLattice T))

@[simp] theorem rgBerezinModeFourierBasis_apply {T : RGTorusShape}
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) (q : _) :
    rgBerezinModeFourierBasis (T := T) η q = η (-q) := by
  simp [rgBerezinModeFourierBasis, torusFirstStepCharacterInversionEquiv,
    AddChar.map_neg_eq_inv]

/-- The convolution operator of the actual reindexed `rgBerezinTorusKernel` on site functions.
This is the black-to-white quadratic matrix acting on each finite quotient coordinate. -/
noncomputable def rgBerezinModeKernelOperator {T : RGTorusShape} (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) :
    ((HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) →ₗ[ℂ]
      ((HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) where
  toFun f q := ∑ r, rgBerezinModeKernel w y q r * f r
  map_add' f g := by
    funext q
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    funext q
    simp [Pi.smul_apply, Finset.mul_sum, smul_eq_mul, mul_assoc,
      mul_left_comm, mul_comm]

/-- The actual quotient convolution operator is diagonal on a complete Fourier basis; its
eigenvalue at each character is the actual shifted Kasteleyn symbol in
`rgBerezinModeSymbol` (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem rgBerezinModeKernelOperator_fourierBasis {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    rgBerezinModeKernelOperator w y (rgBerezinModeFourierBasis (T := T) η) =
      rgBerezinModeSymbol w y η • rgBerezinModeFourierBasis (T := T) η := by
  funext q
  change (∑ r, rgBerezinModeKernel w y q r *
      rgBerezinModeFourierBasis (T := T) η r) =
    rgBerezinModeSymbol w y η * rgBerezinModeFourierBasis (T := T) η q
  simp_rw [rgBerezinModeFourierBasis_apply]
  calc
    _ = η (-q) * ∑ d : Fin 3,
        (torusFirstStepModeGauge y * (rgBerezinLiquidEdgeWeight w d * y d)) *
          η (-((QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset d)) -
          (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
            (torusFirstStepModeCoordinates (honeycombOffset 2)))) :=
              rgBerezinModeKernel_characterEigenvector w y η q
    _ = rgBerezinModeSymbol w y η * η (-q) := by
          simp [rgBerezinModeSymbol, mul_comm]

/-- The matrix coefficients of the actual quotient kernel after the black Fourier coefficient
map and the white character basis change. -/
noncomputable def torusFirstStepFourierKernelCoefficient {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (η θ : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) : ℂ :=
  Finsupp.equivFunOnFinite
    ((rgBerezinModeFourierBasis (T := T)).repr
      (rgBerezinModeKernelOperator w y (rgBerezinModeFourierBasis (T := T) θ))) η

/-- In the complete site-to-mode Fourier coordinates used by the Grassmann map below, the
actual kernel matrix is diagonal with the actual twisted Kasteleyn eigenvalue on each mode. -/
theorem torusFirstStepFourierKernelCoefficient_eq_diagonal {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (η θ : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    torusFirstStepFourierKernelCoefficient w y η θ =
      if η = θ then rgBerezinModeSymbol w y θ else 0 := by
  unfold torusFirstStepFourierKernelCoefficient
  rw [rgBerezinModeKernelOperator_fourierBasis]
  by_cases h : η = θ
  · subst η
    simp [Finsupp.equivFunOnFinite]
  · simp [Finsupp.equivFunOnFinite, h]

/-- Completeness clause for the site-to-mode Fourier expansion. -/
theorem rgBerezinModeFourierBasis_complete {T : RGTorusShape}
    (f : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) :
    (∑ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      (rgBerezinModeFourierBasis (T := T)).repr f η •
        rgBerezinModeFourierBasis (T := T) η) = f := by
  exact (rgBerezinModeFourierBasis (T := T)).sum_repr f

/-- Reindex a function-space vector by an equivalence of its finite coordinate set. -/
noncomputable def torusFirstStepFunctionReindex {α β : Type} (e : α ≃ β) :
    (α → ℂ) ≃ₗ[ℂ] (β → ℂ) where
  toFun f b := f (e.symm b)
  invFun g a := g (e a)
  left_inv f := by funext a; simp
  right_inv g := by funext b; simp
  map_add' f g := by funext b; simp
  map_smul' c f := by funext b; simp

/-- Multiplication of every coordinate by one nonzero scalar is a linear equivalence. -/
noncomputable def torusFirstStepScalarFunctionEquiv {α : Type}
    (c : ℂ) (hc : c ≠ 0) : (α → ℂ) ≃ₗ[ℂ] (α → ℂ) where
  toFun f := c • f
  invFun f := c⁻¹ • f
  left_inv f := by funext a; simp [smul_smul, hc]
  right_inv f := by funext a; simp [smul_smul, hc]
  map_add' f g := by funext a; simp [mul_add]
  map_smul' d f := by
    ext a
    change c * (d * f a) = d * (c * f a)
    ring

/-- The mode quotient's black site coordinates in the original `rgBerezin` generator space. -/
noncomputable def torusFirstStepBlackModeIndex (T : RGTorusShape) :
    (HexCoord ⧸ torusFirstStepModePeriodLattice T) ≃
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  (torusFirstStepModeQuotientEquiv T).toEquiv.symm.trans
    (rgBerezinCoordinateIndex T).symm

/-- Translation of a group by one fixed element. -/
def torusFirstStepTranslateEquiv {G : Type} [AddGroup G] (a : G) : G ≃ G where
  toFun x := x + a
  invFun x := x - a
  left_inv x := by simp
  right_inv x := by simp

/-- The mode quotient's white site coordinates in the original `rgBerezin` generator space;
the frozen orientation-2 edge displacement is absorbed in this white-coordinate gauge. -/
noncomputable def torusFirstStepWhiteModeIndex (T : RGTorusShape) :
    (HexCoord ⧸ torusFirstStepModePeriodLattice T) ≃
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  ((torusFirstStepModeQuotientEquiv T).toEquiv.symm.trans
    (torusFirstStepTranslateEquiv
      (QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset 2)))).trans
        (rgBerezinCoordinateIndex T).symm

/-- A mode-character enumeration in the actual `rgBerezin` coordinate count. -/
noncomputable def torusFirstStepCharacterModeIndex (T : RGTorusShape) :
    AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ ≃
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) := by
  apply Fintype.equivOfCardEq
  change Fintype.card
      (AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) =
    Fintype.card (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
  rw [AddChar.card_eq, Fintype.card_fin]
  exact (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm

/-- Convert the finite-support coordinate representation of a finite-dimensional basis into
ordinary function coordinates. -/
noncomputable def torusFirstStepFinsuppFunctionEquiv {ι : Type} [Finite ι] :
    (ι →₀ ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  toFun := Finsupp.equivFunOnFinite
  invFun := Finsupp.equivFunOnFinite.symm
  left_inv := by intro f; simp
  right_inv := by intro f; funext i; rfl
  map_add' := by intro f g; funext i; rfl
  map_smul' := by intro c f; funext i; rfl

/-- Fourier coefficient equivalence from quotient-site functions to the shifted character
coordinates. -/
noncomputable def torusFirstStepModeFourierEquiv (T : RGTorusShape) :
    ((HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) ≃ₗ[ℂ]
      (AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ → ℂ) :=
  ((rgBerezinModeFourierBasis (T := T)).repr).trans
    torusFirstStepFinsuppFunctionEquiv

/-- The transpose Fourier equivalence on white coordinates. Its dual-map definition is the
finite algebraic form of multiplying the white Fourier coefficient by the quotient cardinality. -/
noncomputable def torusFirstStepModeFourierDualEquiv (T : RGTorusShape) :
    ((HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) ≃ₗ[ℂ]
      (AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ → ℂ) := by
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let Χ := AddChar Q ℂ
  let qDual := dotProductEquiv ℂ Q
  let χDual := dotProductEquiv ℂ Χ
  exact qDual.trans
    ((torusFirstStepModeFourierEquiv T).symm.dualMap.trans χDual.symm)

/-- Split the actual `2n` generator coordinates into black and white `n`-vectors. -/
noncomputable def torusFirstStepGeneratorColorEquiv (n : ℕ) :
    GeneratorSpace n ≃ₗ[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)) where
  toFun v := (fun i => v (i.castLE (by omega)), fun i => v ⟨n + i.val, by omega⟩)
  invFun bw j := if h : j.val < n then bw.1 ⟨j.val, h⟩
    else bw.2 ⟨j.val - n, by omega⟩
  left_inv v := by
    funext j
    by_cases h : j.val < n
    · simp [h]
    · simp [h]
      have hle : n ≤ j.val := Nat.le_of_not_gt h
      have hval : n + (j.val - n) = j.val := Nat.add_sub_of_le hle
      have hindex : (⟨n + (j.val - n), by omega⟩ : Fin (2 * n)) = j := by
        apply Fin.ext
        exact hval
      exact congrArg v hindex
  right_inv bw := by
    rcases bw with ⟨b, w⟩
    apply Prod.ext <;> funext i <;> simp [Fin.ext_iff]
  map_add' v u := by
    apply Prod.ext <;> funext i <;> simp
  map_smul' c v := by
    apply Prod.ext <;> funext i <;> simp

/-- Black Grassmann coefficients in the quotient-character basis. The inverted character basis
implements the Fourier coefficient `|Q|⁻¹ ∑_q η(q) f(q)`. -/
noncomputable def torusFirstStepBlackFourierCoordinates (T : RGTorusShape) :
    (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) ≃ₗ[ℂ]
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) := by
  exact (torusFirstStepFunctionReindex (torusFirstStepBlackModeIndex T).symm).trans
    ((torusFirstStepModeFourierEquiv T).trans (torusFirstStepFunctionReindex
      (torusFirstStepCharacterModeIndex T)))

/-- White Grassmann coefficients in the quotient-character basis, with the factor `|Q|` that
makes the transformed black-white quadratic matrix have the unscaled Kasteleyn eigenvalues. -/
noncomputable def torusFirstStepWhiteFourierCoordinatesBase (T : RGTorusShape) :
    (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) ≃ₗ[ℂ]
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) := by
  exact (torusFirstStepFunctionReindex (torusFirstStepWhiteModeIndex T).symm).trans
    ((torusFirstStepModeFourierDualEquiv T).trans (torusFirstStepFunctionReindex
      (torusFirstStepCharacterModeIndex T)))

/-- White mode coordinates with the unit phase gauge at the frozen orientation-2 edge. -/
noncomputable def torusFirstStepWhiteFourierCoordinates (T : RGTorusShape)
    (y : Fin 3 → ℂ) :
    (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) ≃ₗ[ℂ]
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) :=
  (torusFirstStepWhiteFourierCoordinatesBase T).trans
    (torusFirstStepScalarFunctionEquiv (torusFirstStepModeGauge y)
      (Complex.exp_ne_zero _))

/-- The actual invertible site-to-mode change of variables on the `2n` Grassmann generators
used by `rgBerezin`. It transforms black and white generators with their source Fourier
normalizations and includes the first-edge white gauge shift. -/
noncomputable def torusFirstStepActualGrassmannFourierEquiv (T : RGTorusShape)
    (y : Fin 3 → ℂ) :
    GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  let eColor := torusFirstStepGeneratorColorEquiv
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
  let ePair := (torusFirstStepBlackFourierCoordinates T).prodCongr
    (torusFirstStepWhiteFourierCoordinates T y)
  eColor.trans (ePair.trans eColor.symm)

/-- The generator-space form of applying independent black and white coefficient maps. -/
noncomputable def torusFirstStepColorwiseGeneratorMap {n : ℕ}
    (b w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace n where
  toFun v j := if h : j.val < n then
      b (fun i => v (i.castLE (by omega))) ⟨j.val, h⟩
    else w (fun i => v ⟨n + i.val, by omega⟩) ⟨j.val - n, by omega⟩
  map_add' v z := by
    funext j
    by_cases h : j.val < n
    · simp only [dif_pos h, Pi.add_apply]
      exact congrFun (map_add b
        (fun i => v (i.castLE (by omega)))
        (fun i => z (i.castLE (by omega)))) ⟨j.val, h⟩
    · simp only [dif_neg h, Pi.add_apply]
      exact congrFun (map_add w
        (fun i => v ⟨n + i.val, by omega⟩)
        (fun i => z ⟨n + i.val, by omega⟩)) ⟨j.val - n, by omega⟩
  map_smul' c v := by
    funext j
    by_cases h : j.val < n
    · simp only [dif_pos h, Pi.smul_apply]
      exact congrFun (map_smul b c (fun i => v (i.castLE (by omega)))) ⟨j.val, h⟩
    · simp only [dif_neg h, Pi.smul_apply]
      exact congrFun (map_smul w c (fun i => v ⟨n + i.val, by omega⟩))
        ⟨j.val - n, by omega⟩

private theorem firstStepBlackProjection_single {n : ℕ} (i : Fin n) :
    (fun a : Fin n =>
      (Pi.single (i.castLE (by omega) : Fin (2 * n)) (1 : ℂ) : Fin (2 * n) → ℂ)
        (a.castLE (by omega) : Fin (2 * n))) =
      (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
  funext a
  simp only [Pi.single_apply]
  by_cases h : i = a
  · subst a
    simp
  · have hcast : (i.castLE (by omega) : Fin (2 * n)) ≠
        (a.castLE (by omega) : Fin (2 * n)) := by
      intro heq
      apply h
      exact Fin.castLE_injective (by omega) heq
    simp [h, hcast]

private theorem firstStepWhiteProjection_single {n : ℕ} (i : Fin n) :
    (fun a : Fin n =>
      (Pi.single (⟨n + i.val, by omega⟩ : Fin (2 * n)) (1 : ℂ) : Fin (2 * n) → ℂ)
        (⟨n + a.val, by omega⟩ : Fin (2 * n))) =
      (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
  funext a
  simp [Pi.single_apply, Fin.ext_iff]

private theorem firstStepBlackProjection_white_zero {n : ℕ} (i : Fin n) :
    (fun a : Fin n =>
      (Pi.single (i.castLE (by omega) : Fin (2 * n)) (1 : ℂ) : Fin (2 * n) → ℂ)
        (⟨n + a.val, by omega⟩ : Fin (2 * n))) = 0 := by
  funext a
  simp only [Pi.single_apply]
  split_ifs with heq
  · have hv := congrArg Fin.val heq
    simp only [Fin.val_castLE, Fin.val_mk] at hv
    omega
  · simp

private theorem firstStepWhiteProjection_black_zero {n : ℕ} (i : Fin n) :
    (fun a : Fin n =>
      (Pi.single (⟨n + i.val, by omega⟩ : Fin (2 * n)) (1 : ℂ) : Fin (2 * n) → ℂ)
        (a.castLE (by omega) : Fin (2 * n))) = 0 := by
  funext a
  simp only [Pi.single_apply]
  split_ifs with heq
  · have hv := congrArg Fin.val heq
    simp only [Fin.val_castLE, Fin.val_mk] at hv
    omega
  · simp

/-- The colorwise map sends a site black generator to its black Fourier coefficient column. -/
theorem torusFirstStepColorwiseGeneratorMap_black {n : ℕ}
    (b w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (i : Fin n) :
    torusFirstStepColorwiseGeneratorMap b w
        (Pi.single (i.castLE (by omega)) (1 : ℂ)) =
      fun j => if h : j.val < n then
        b (Pi.single i 1) ⟨j.val, h⟩ else 0 := by
  funext j
  rw [torusFirstStepColorwiseGeneratorMap]
  change (if h : j.val < n then
    b (fun a => (Pi.single (i.castLE (by omega)) (1 : ℂ) : Fin (2 * n) → ℂ)
      (a.castLE (by omega))) ⟨j.val, h⟩ else
    w (fun a => (Pi.single (i.castLE (by omega)) (1 : ℂ) : Fin (2 * n) → ℂ)
      ⟨n + a.val, by omega⟩) ⟨j.val - n, by omega⟩) = _
  rw [firstStepBlackProjection_single, firstStepBlackProjection_white_zero]
  by_cases hj : j.val < n
  · simp [hj]
  · simp [hj]

/-- The colorwise map sends a site white generator to its white Fourier coefficient column. -/
theorem torusFirstStepColorwiseGeneratorMap_white {n : ℕ}
    (b w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (i : Fin n) :
    torusFirstStepColorwiseGeneratorMap b w
        (Pi.single (⟨n + i.val, by omega⟩ : Fin (2 * n)) (1 : ℂ)) =
      fun j => if h : j.val < n then 0 else
        w (Pi.single i 1) ⟨j.val - n, by omega⟩ := by
  funext j
  rw [torusFirstStepColorwiseGeneratorMap]
  change (if h : j.val < n then
    b (fun a => (Pi.single (⟨n + i.val, by omega⟩ : Fin (2 * n)) (1 : ℂ)
      : Fin (2 * n) → ℂ) (a.castLE (by omega))) ⟨j.val, h⟩ else
    w (fun a => (Pi.single (⟨n + i.val, by omega⟩ : Fin (2 * n)) (1 : ℂ)
      : Fin (2 * n) → ℂ) ⟨n + a.val, by omega⟩) ⟨j.val - n, by omega⟩) = _
  rw [firstStepWhiteProjection_black_zero, firstStepWhiteProjection_single]
  by_cases hj : j.val < n
  · simp [hj]
  · simp [hj]

/-- Exterior-algebra image of a black basis generator under the colorwise linear map. -/
theorem torusFirstStepColorwiseExteriorMap_psiB {n : ℕ}
    (b w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (i : Fin n) :
    ExteriorAlgebra.map (torusFirstStepColorwiseGeneratorMap b w) (psiB i) =
      ∑ a : Fin n, b (Pi.single i 1) a • psiB a := by
  rw [psiB, ExteriorAlgebra.map_apply_ι]
  have hv := torusFirstStepColorwiseGeneratorMap_black b w i
  have hvec : torusFirstStepColorwiseGeneratorMap b w
        (Pi.single (i.castLE (by omega)) 1) =
      ∑ a : Fin n, b (Pi.single i 1) a •
        Pi.single (a.castLE (by omega)) 1 := by
    rw [hv]
    funext j
    by_cases hj : j.val < n
    · simp only [if_pos hj, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨j.val, hj⟩]
      · rw [dif_pos hj]
        have hidx : ((⟨j.val, hj⟩ : Fin n).castLE (by omega) : Fin (2 * n)) = j := by
          apply Fin.ext
          rfl
        simp [Pi.single_apply, hidx]
      · intro a ha hne
        have hneq : (a.castLE (by omega) : Fin (2 * n)) ≠ j := by
          intro heq
          apply hne
          apply Fin.ext
          simpa using congrArg Fin.val heq
        simp [Pi.smul_apply, Pi.single_apply, smul_eq_mul, hneq]
      · simp
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [dif_neg hj]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      split_ifs with heq
      · have hval : j.val = a.val := by simpa using congrArg Fin.val heq
        omega
      · simp
  rw [hvec]
  simp only [map_sum, map_smul, psiB]

/-- Exterior-algebra image of a white basis generator under the colorwise linear map. -/
theorem torusFirstStepColorwiseExteriorMap_psiW {n : ℕ}
    (b w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (i : Fin n) :
    ExteriorAlgebra.map (torusFirstStepColorwiseGeneratorMap b w) (psiW i) =
      ∑ a : Fin n, w (Pi.single i 1) a • psiW a := by
  rw [psiW, ExteriorAlgebra.map_apply_ι]
  have hv := torusFirstStepColorwiseGeneratorMap_white b w i
  have hvec : torusFirstStepColorwiseGeneratorMap b w
        (Pi.single ⟨n + i.val, by omega⟩ 1) =
      ∑ a : Fin n, w (Pi.single i 1) a •
        Pi.single ⟨n + a.val, by omega⟩ 1 := by
    rw [hv]
    funext j
    by_cases hj : j.val < n
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [dif_pos hj]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      split_ifs with heq
      · have hval : j.val = n + a.val := by simpa using congrArg Fin.val heq
        omega
      · simp
    · have j' : Fin n := ⟨j.val - n, by omega⟩
      have hjidx : (⟨n + (j.val - n), by omega⟩ : Fin (2 * n)) = j := by
        apply Fin.ext
        simp only [Fin.val_mk]
        exact Nat.add_sub_of_le (Nat.le_of_not_gt hj)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [dif_neg hj]
      rw [Finset.sum_eq_single (⟨j.val - n, by omega⟩ : Fin n)]
      · simp [hjidx, Pi.single_apply, Fin.ext_iff]
      · intro a ha hne
        have hneq : j ≠ (⟨n + a.val, by omega⟩ : Fin (2 * n)) := by
          intro h
          have hval : j.val = n + a.val := by simpa using congrArg Fin.val h
          have haeq : a = (⟨j.val - n, by omega⟩ : Fin n) := by
            apply Fin.ext
            simp only [Fin.val_mk]
            omega
          exact hne haeq
        simp [hneq]
      · simp
  rw [hvec]
  simp only [map_sum, map_smul, psiW]

end TiltedIsing.Impl.RG

end
