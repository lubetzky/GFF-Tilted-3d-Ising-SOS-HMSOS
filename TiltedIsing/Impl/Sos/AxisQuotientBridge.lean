-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.StackCoverExcess
public import TiltedIsing.Impl.Sos.InnerGasEnergy
public import TiltedIsing.Impl.Tetris.QuotientEstimates
public import TiltedIsing.Impl.Tetris.QuotientEnergyIdentity
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Basis.Fin

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge

/-- The coordinate along which an axis defect is sorted. -/
def axisCubeCoordinate (i : Fin 3) : Cube →+ ℤ where
  toFun c := cubeCoord c i
  map_zero' := by fin_cases i <;> rfl
  map_add' a b := by fin_cases i <;> rfl

/-- Rotate a cube so that the chosen sorting coordinate is vertical and its transverse pair is
in the order used by `AxisSquareTorus`. -/
def axisRotateCube (i : Fin 3) (c : Cube) : Cube :=
  ((axisPlanePoint i c).1, (axisPlanePoint i c).2, cubeCoord c i)

/-- The inverse coordinate rotation, taking the sorting coordinate back to the original axis. -/
def axisUnrotateCube (i : Fin 3) (c : Cube) : Cube :=
  match i with
  | 0 => (c.2.2, c.1, c.2.1)
  | 1 => (c.1, c.2.2, c.2.1)
  | 2 => c

theorem axisUnrotateCube_axisRotateCube (i : Fin 3) (c : Cube) :
    axisUnrotateCube i (axisRotateCube i c) = c := by
  fin_cases i <;> rfl

theorem axisRotateCube_axisUnrotateCube (i : Fin 3) (c : Cube) :
    axisRotateCube i (axisUnrotateCube i c) = c := by
  fin_cases i <;> rfl

theorem axisUnrotateCube_add (i : Fin 3) (a b : Cube) :
    axisUnrotateCube i (a + b) = axisUnrotateCube i a + axisUnrotateCube i b := by
  fin_cases i <;> ext <;> rfl

/-- A configuration read in coordinates with its sorting axis vertical. -/
def axisRotatedConfig (i : Fin 3) (σ : Cube → Bool) : Cube → Bool :=
  fun c => σ (axisUnrotateCube i c)

/-- The origin-based representative of a transverse axis fiber. -/
def axisSortingFiberBase (i : Fin 3) (v : Square) : Cube :=
  match i with
  | 0 => (0, v.1, v.2)
  | 1 => (v.1, 0, v.2)
  | 2 => (v.1, v.2, 0)

/-- The period-parameter map identifies the physical period lattice with the period subgroup
of the transverse plane for each sorting direction. -/
theorem axisPeriodMap_injective (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    Function.Injective (axisPeriodMap n Θ₁ Θ₂ i) := by
  intro a b hab
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  fin_cases i
  · have h₁ := congrArg Prod.fst hab
    have h₂ := congrArg Prod.snd hab
    have hb : a.2 = b.2 := by
      apply mul_right_cancel₀ hn
      simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods] using h₁
    have hθ : (Θ₁ : ℤ) ≠ 0 := by exact_mod_cast Θ₁.ne_zero
    have ha : a.1 = b.1 := by
      have hh : -(a.1 * (Θ₁ : ℤ)) = -(b.1 * (Θ₁ : ℤ)) := by
        simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods, hb] using h₂
      exact mul_right_cancel₀ hθ (neg_injective hh)
    exact Prod.ext ha hb
  · have h₁ := congrArg Prod.fst hab
    have h₂ := congrArg Prod.snd hab
    have ha : a.1 = b.1 := by
      apply mul_right_cancel₀ hn
      simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods] using h₁
    have hθ : (Θ₂ : ℤ) ≠ 0 := by exact_mod_cast Θ₂.ne_zero
    have hb : a.2 = b.2 := by
      have hh : -(a.2 * (Θ₂ : ℤ)) = -(b.2 * (Θ₂ : ℤ)) := by
        simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods, ha] using h₂
      exact mul_right_cancel₀ hθ (neg_injective hh)
    exact Prod.ext ha hb
  · have h₁ := congrArg Prod.fst hab
    have h₂ := congrArg Prod.snd hab
    have ha : a.1 = b.1 := by
      apply mul_right_cancel₀ hn
      simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods] using h₁
    have hb : a.2 = b.2 := by
      apply mul_right_cancel₀ hn
      simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods] using h₂
    exact Prod.ext ha hb

/-- The period parameters are additively equivalent to their transverse period image. -/
noncomputable def axisPeriodRangeEquiv (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    Square ≃+ (axisPeriodMap n Θ₁ Θ₂ i).range :=
  AddMonoidHom.ofInjective (f := axisPeriodMap n Θ₁ Θ₂ i)
    (axisPeriodMap_injective n Θ₁ Θ₂ i)

noncomputable def axisPeriodRangeBasis (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    Module.Basis (Fin 2) ℤ ((axisPeriodMap n Θ₁ Θ₂ i).range) :=
  (Module.Basis.finTwoProd ℤ).map
    (axisPeriodRangeEquiv n Θ₁ Θ₂ i).toIntLinearEquiv

private theorem axisPeriodRangeBasis_coe (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (j : Fin 2) :
    ((axisPeriodRangeBasis n Θ₁ Θ₂ i j : (axisPeriodMap n Θ₁ Θ₂ i).range) : Square) =
      axisPeriodMap n Θ₁ Θ₂ i (Module.Basis.finTwoProd ℤ j) := by
  rw [axisPeriodRangeBasis, Module.Basis.map_apply]
  rfl

private theorem axisPeriodRangeBasis_det (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    (Module.Basis.finTwoProd ℤ).det (fun j =>
      ((axisPeriodRangeBasis n Θ₁ Θ₂ i j : (axisPeriodMap n Θ₁ Θ₂ i).range) : Square)) ≠ 0 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  change (axisPeriodRangeBasis n Θ₁ Θ₂ i 0 : Square).1 *
      (axisPeriodRangeBasis n Θ₁ Θ₂ i 1 : Square).2 -
      (axisPeriodRangeBasis n Θ₁ Θ₂ i 1 : Square).1 *
      (axisPeriodRangeBasis n Θ₁ Θ₂ i 0 : Square).2 ≠ 0
  rw [axisPeriodRangeBasis_coe n Θ₁ Θ₂ i 0,
    axisPeriodRangeBasis_coe n Θ₁ Θ₂ i 1,
    Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  fin_cases i
  · simp [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods]
  · simp [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods]
  · simp [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods]

theorem axisPeriodRange_finiteIndex (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    (axisPeriodMap n Θ₁ Θ₂ i).range.FiniteIndex := by
  have hindex := AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ)
    (axisPeriodMap n Θ₁ Θ₂ i).range (axisPeriodRangeBasis n Θ₁ Θ₂ i)
  have hdet := axisPeriodRangeBasis_det n Θ₁ Θ₂ i
  have hnz : (AddSubgroup.index (axisPeriodMap n Θ₁ Θ₂ i).range : ℕ) ≠ 0 := by
    rw [hindex]
    exact Int.natAbs_ne_zero.mpr hdet
  exact AddSubgroup.finiteIndex_iff.mpr hnz

noncomputable def axisHeightOffset (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    (axisPeriodMap n Θ₁ Θ₂ i).range →+ ℤ :=
  ((axisCubeCoordinate i).comp (physicalPeriods n Θ₁ Θ₂)).comp
    (axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm.toAddMonoidHom

/-- The generic finite transverse quotient associated with the axis-`i` torus. Its offset is
the displacement in the sorting coordinate of the unique physical period above a transverse
period (§3.2 [`sec:sos`]; quotient carrier ). -/
noncomputable def axisFiniteTransverseQuotient (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    FiniteTransverseQuotient where
  periods := (axisPeriodMap n Θ₁ Θ₂ i).range
  finiteIndex := axisPeriodRange_finiteIndex n Θ₁ Θ₂ i
  heightOffset := axisHeightOffset n Θ₁ Θ₂ i

/-- The axis torus and the generic quotient carrier have literally the same transverse square
classes. -/
theorem axisSquareTorus_eq_transverseQuotientSites (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    AxisSquareTorus n Θ₁ Θ₂ i =
      TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) := rfl

/-- The original defect support transported across the definitional axis-to-quotient carrier
identification. -/
noncomputable def axisDefectSupportQuotient {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    Set (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)) :=
  {q | (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm q) ∈ d.support}

theorem mem_axisDefectSupportQuotient {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) (x : Square) :
    QuotientAddGroup.mk x ∈ axisDefectSupportQuotient d ↔
      (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support := by
  change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
    (QuotientAddGroup.mk x) ∈ d.support) ↔ _
  cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
  rfl

/-- The unique physical period above a period in the axis quotient. -/
theorem axisFiniteTransverseQuotient_physicalPeriod
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (p : (axisFiniteTransverseQuotient n Θ₁ Θ₂ i).periods) :
    quotientPhysicalPeriod (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) p =
      axisRotateCube i
        (physicalPeriods n Θ₁ Θ₂ ((axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm p)) := by
  let q := (axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm p
  have hq : axisPeriodMap n Θ₁ Θ₂ i q = p.1 := by
    change axisPeriodMap n Θ₁ Θ₂ i ((axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm p) = p.1
    exact congrArg Subtype.val
      ((axisPeriodRangeEquiv n Θ₁ Θ₂ i).apply_symm_apply p)
  have hxy : p.1 = axisProjection i (physicalPeriods n Θ₁ Θ₂ q) := hq.symm
  change (p.1.1, p.1.2, axisHeightOffset n Θ₁ Θ₂ i p) =
    ((axisProjection i (physicalPeriods n Θ₁ Θ₂ q)).1,
      (axisProjection i (physicalPeriods n Θ₁ Θ₂ q)).2,
      cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i)
  have hcoord : axisHeightOffset n Θ₁ Θ₂ i p =
      cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i := rfl
  exact Prod.ext (congrArg (fun x : Square => x.1) hxy)
    (Prod.ext (congrArg (fun x : Square => x.2) hxy) hcoord)

/-- The original tilted periods are precisely the two generators used by `physicalPeriods`. -/
theorem tiltedConfigs_periodic_physicalPeriod {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (q : Square) : Function.Periodic σ (physicalPeriods n Θ₁ Θ₂ q) := by
  let v₁ : Cube := (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ))
  let v₂ : Cube := (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ))
  have hp₁ : Function.Periodic σ v₁ := by
    intro c
    rcases c with ⟨x, y, z⟩
    simpa [v₁, sub_eq_add_neg, Prod.mk_add_mk] using (hσ.1 (x, y, z)).1
  have hp₂ : Function.Periodic σ v₂ := by
    intro c
    rcases c with ⟨x, y, z⟩
    simpa [v₂, sub_eq_add_neg, Prod.mk_add_mk] using (hσ.1 (x, y, z)).2
  have hp := (hp₁.zsmul q.1).add_period (hp₂.zsmul q.2)
  intro c
  have hperiod : q.1 • v₁ + q.2 • v₂ = physicalPeriods n Θ₁ Θ₂ q := by
    rcases q with ⟨a, b⟩
    change a • v₁ + b • v₂ =
      (a * (n : ℕ), b * (n : ℕ), -(a * (Θ₁ : ℕ)) - b * (Θ₂ : ℕ))
    simp [v₁, v₂, sub_eq_add_neg]
  rw [← hperiod]
  exact hp c

/-- In quotient coordinates, a period translation is the rotation of the original physical
period. -/
theorem axisUnrotateCube_quotientTranslateCube
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (p : (axisFiniteTransverseQuotient n Θ₁ Θ₂ i).periods) (c : Cube) :
    axisUnrotateCube i (quotientTranslateCube
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) p c) =
      axisUnrotateCube i c +
        physicalPeriods n Θ₁ Θ₂ ((axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm p) := by
  rw [show quotientTranslateCube (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) p c =
      c + quotientPhysicalPeriod (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) p by
        ext <;> rfl]
  rw [axisUnrotateCube_add]
  have hperiod := axisFiniteTransverseQuotient_physicalPeriod n Θ₁ Θ₂ i p
  rw [hperiod, axisUnrotateCube_axisRotateCube]

/-- The rotated defect configuration is periodic under the finite quotient's physical periods. -/
theorem axisRotatedConfig_periodic {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (p : (axisFiniteTransverseQuotient n Θ₁ Θ₂ i).periods) (c : Cube) :
    axisRotatedConfig i d.configuration
        (quotientTranslateCube (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) p c) =
      axisRotatedConfig i d.configuration c := by
  rw [axisRotatedConfig, axisUnrotateCube_quotientTranslateCube]
  rcases d.periodicBubbleFree with ⟨M, hM, _⟩
  exact tiltedConfigs_periodic_physicalPeriod hM
    ((axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm p) (axisUnrotateCube i c)

/-- The reference graph height read from the fibers of the unsorted axis defect. -/
noncomputable def axisQuotientHeight {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) : Square → ℤ :=
  fun v => charge (fiber i d.configuration (axisSortingFiberBase i v))

/-- The charge height is periodic with the quotient's prescribed physical offset. -/
theorem axisQuotientHeight_periodic {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (x : Square) (p : (axisFiniteTransverseQuotient n Θ₁ Θ₂ i).periods) :
    axisQuotientHeight d (x + p.1) =
      axisQuotientHeight d x +
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i).heightOffset p := by
  rcases d.periodicBubbleFree with ⟨M, hM, _⟩
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M d.configuration hM i
  let q := (axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm p
  have hperiod := tiltedConfigs_periodic_physicalPeriod hM q
  have hqp : p.1 = axisPeriodMap n Θ₁ Θ₂ i q := by
    change p.1 = axisPeriodMap n Θ₁ Θ₂ i ((axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm p)
    exact (congrArg Subtype.val
      ((axisPeriodRangeEquiv n Θ₁ Θ₂ i).apply_symm_apply p)).symm
  have hfiber (z : ℤ) :
      fiber i d.configuration (axisSortingFiberBase i (x + p.1)) z =
        fiber i d.configuration (axisSortingFiberBase i x) (z - cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i) := by
    have hcoords : setCubeCoord (axisSortingFiberBase i (x + p.1)) i z =
        setCubeCoord (axisSortingFiberBase i x) i
          (z - cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i) +
          physicalPeriods n Θ₁ Θ₂ q := by
      rw [hqp]
      fin_cases i <;> rcases x with ⟨a, b⟩ <;>
        simp [axisSortingFiberBase, axisPeriodMap, axisProjection, axisPlanePoint,
          physicalPeriods, setCubeCoord, cubeCoord] <;> ring
    change d.configuration (setCubeCoord (axisSortingFiberBase i (x + p.1)) i z) =
      d.configuration (setCubeCoord (axisSortingFiberBase i x) i
        (z - cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i))
    rw [hcoords]
    exact hperiod _
  have hcharge := charge_shift
    (fiber i d.configuration (axisSortingFiberBase i x))
    (hends (axisSortingFiberBase i x)) (cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i)
  change charge (fiber i d.configuration (axisSortingFiberBase i (x + p.1))) = _
  rw [show fiber i d.configuration (axisSortingFiberBase i (x + p.1)) =
      (fun z => fiber i d.configuration (axisSortingFiberBase i x)
        (z - cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i)) by
        funext z
        exact hfiber z]
  rw [hcharge]
  rfl

/-- The axis charge height as a quotient-periodic height. -/
noncomputable def axisQuotientPeriodicHeight {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) :=
  ⟨axisQuotientHeight d, axisQuotientHeight_periodic d⟩

/-- A vertical column after rotating the sorting coordinate is the original axis fiber. -/
theorem axisRotatedConfig_column (i : Fin 3) (σ : Cube → Bool) (x : Square) :
    column (axisRotatedConfig i σ) x = fiber i σ (axisSortingFiberBase i x) := by
  funext z
  fin_cases i <;> rcases x with ⟨a, b⟩ <;> rfl

/-- Rotating the Tetris output identifies it with the SOS graph of the axis charge height. -/
theorem axisRotatedImage_eq_quotientGraph {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    axisRotatedConfig i φ = sosSpin (axisQuotientHeight d) := by
  funext c
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂
    (Classical.choose d.periodicBubbleFree) d.configuration
    (Classical.choose_spec d.periodicBubbleFree).1 i
  have hcoord : axisUnrotateCube i c =
      setCubeCoord (axisSortingFiberBase i (c.1, c.2.1)) i c.2.2 := by
    fin_cases i <;> rfl
  change φ (axisUnrotateCube i c) = sosSpin (axisQuotientHeight d) c
  have hpoint := congrFun d.tetrisImage (axisUnrotateCube i c)
  rw [← hpoint]
  rw [tetris_apply i d.configuration hends (axisUnrotateCube i c)]
  rw [hcoord]
  simp only [sosSpin, axisQuotientHeight]
  have hfiber : fiber i d.configuration
      (setCubeCoord (axisSortingFiberBase i (c.1, c.2.1)) i c.2.2) =
        fiber i d.configuration (axisSortingFiberBase i (c.1, c.2.1)) := by
    funext z
    fin_cases i <;> rfl
  rw [hfiber]
  fin_cases i <;> rfl

private theorem axisRotateStarAdj {i : Fin 3} {a b : Cube}
    (hab : TiltedIsing.StarAdj a b) :
    TiltedIsing.StarAdj (axisRotateCube i a) (axisRotateCube i b) := by
  rcases hab with ⟨hne, hdist⟩
  constructor
  · intro heq
    apply hne
    have hback := congrArg (axisUnrotateCube i) heq
    simpa only [axisUnrotateCube_axisRotateCube] using hback
  · fin_cases i
    · change (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2 +
        (a.1 - b.1) ^ 2 ≤ 2
      nlinarith [hdist]
    · change (a.1 - b.1) ^ 2 + (a.2.2 - b.2.2) ^ 2 +
        (a.2.1 - b.2.1) ^ 2 ≤ 2
      nlinarith [hdist]
    · exact hdist

private theorem axisBubblePath_endpointSpin {σ : Cube → Bool} {c d : Cube}
    (p : Relation.ReflTransGen
      (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d) : σ d = σ c := by
  induction p with
  | refl => rfl
  | @tail a b p hab ih => exact hab.2

private theorem axisBubblePath_to_occupied {i : Fin 3} {σ : Cube → Bool}
    {c d : Cube} (p : Relation.ReflTransGen
      (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d)
    (hc : σ c = true) :
    OccupiedPath (axisRotatedConfig i σ) (axisRotateCube i c) (axisRotateCube i d) := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b p hab ih =>
      have ha : σ a = true := (axisBubblePath_endpointSpin p).trans hc
      have hb : σ b = true := hab.2.trans hc
      apply Relation.ReflTransGen.tail ih
      refine ⟨?_, ?_, axisRotateStarAdj hab.1⟩
      · change σ (axisUnrotateCube i (axisRotateCube i a)) = true
        rw [axisUnrotateCube_axisRotateCube]
        exact ha
      · change σ (axisUnrotateCube i (axisRotateCube i b)) = true
        rw [axisUnrotateCube_axisRotateCube]
        exact hb

private theorem axisBubblePath_to_vacant {i : Fin 3} {σ : Cube → Bool}
    {c d : Cube} (p : Relation.ReflTransGen
      (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d)
    (hc : σ c = false) :
    VacantPath (axisRotatedConfig i σ) (axisRotateCube i c) (axisRotateCube i d) := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b p hab ih =>
      have ha : σ a = false := (axisBubblePath_endpointSpin p).trans hc
      have hb : σ b = false := hab.2.trans hc
      apply Relation.ReflTransGen.tail ih
      refine ⟨?_, ?_, axisRotateStarAdj hab.1⟩
      · change σ (axisUnrotateCube i (axisRotateCube i a)) = false
        rw [axisUnrotateCube_axisRotateCube]
        exact ha
      · change σ (axisUnrotateCube i (axisRotateCube i b)) = false
        rw [axisUnrotateCube_axisRotateCube]
        exact hb

private theorem axisBottomSlab_lowerMono {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {c : Cube} {i : Fin 3} (hc : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c)
    {z : ℤ} (hz : z ≤ cubeCoord c i) :
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (setCubeCoord c i z) := by
  fin_cases i
  · have hz0 : z ≤ c.1 := by simpa [cubeCoord] using hz
    have hzR : (z : ℝ) ≤ (c.1 : ℝ) := by exact_mod_cast hz0
    have hcoord : (z : ℝ) + 1 / 2 ≤ (c.1 : ℝ) + 1 / 2 := by linarith
    have hscale := mul_le_mul_of_nonneg_left hcoord (show 0 ≤ (Θ₁ : ℝ) by positivity)
    simp only [TiltedIsing.InBottomSlab, setCubeCoord] at hc ⊢
    exact lt_of_lt_of_le hc (by
      have hn : (0 : ℝ) < (n : ℕ) := by positivity
      have hratio :
          ((Θ₁ : ℝ) * ((z : ℝ) + 1 / 2) +
            (Θ₂ : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / (n : ℕ) ≤
          ((Θ₁ : ℝ) * ((c.1 : ℝ) + 1 / 2) +
            (Θ₂ : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / (n : ℕ) := by
        apply (div_le_div_iff_of_pos_right hn).2
        nlinarith [hscale]
      nlinarith [hratio])
  · have hz0 : z ≤ c.2.1 := by simpa [cubeCoord] using hz
    have hzR : (z : ℝ) ≤ (c.2.1 : ℝ) := by exact_mod_cast hz0
    have hcoord : (z : ℝ) + 1 / 2 ≤ (c.2.1 : ℝ) + 1 / 2 := by linarith
    have hscale := mul_le_mul_of_nonneg_left hcoord (show 0 ≤ (Θ₂ : ℝ) by positivity)
    simp only [TiltedIsing.InBottomSlab, setCubeCoord] at hc ⊢
    exact lt_of_lt_of_le hc (by
      have hn : (0 : ℝ) < (n : ℕ) := by positivity
      have hratio :
          ((Θ₁ : ℝ) * ((c.1 : ℝ) + 1 / 2) +
            (Θ₂ : ℝ) * ((z : ℝ) + 1 / 2)) / (n : ℕ) ≤
          ((Θ₁ : ℝ) * ((c.1 : ℝ) + 1 / 2) +
            (Θ₂ : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / (n : ℕ) := by
        apply (div_le_div_iff_of_pos_right hn).2
        nlinarith [hscale]
      nlinarith [hratio])
  · have hz0 : z ≤ c.2.2 := by simpa [cubeCoord] using hz
    have hzR : (z : ℝ) ≤ (c.2.2 : ℝ) := by exact_mod_cast hz0
    simp only [TiltedIsing.InBottomSlab, setCubeCoord] at hc ⊢
    exact lt_of_le_of_lt (by linarith) hc

private theorem axisTopSlab_upperMono {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {c : Cube} {i : Fin 3} (hc : TiltedIsing.InTopSlab n Θ₁ Θ₂ M c)
    {z : ℤ} (hz : cubeCoord c i ≤ z) :
    TiltedIsing.InTopSlab n Θ₁ Θ₂ M (setCubeCoord c i z) := by
  fin_cases i
  · have hz0 : c.1 ≤ z := by simpa [cubeCoord] using hz
    have hzR : (c.1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
    have hcoord : (c.1 : ℝ) + 1 / 2 ≤ (z : ℝ) + 1 / 2 := by linarith
    have hscale := mul_le_mul_of_nonneg_left hcoord (show 0 ≤ (Θ₁ : ℝ) by positivity)
    simp only [TiltedIsing.InTopSlab, setCubeCoord] at hc ⊢
    exact lt_of_le_of_lt (by
      have hn : (0 : ℝ) < (n : ℕ) := by positivity
      have hratio :
          ((Θ₁ : ℝ) * ((c.1 : ℝ) + 1 / 2) +
            (Θ₂ : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / (n : ℕ) ≤
          ((Θ₁ : ℝ) * ((z : ℝ) + 1 / 2) +
            (Θ₂ : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / (n : ℕ) := by
        apply (div_le_div_iff_of_pos_right hn).2
        nlinarith [hscale]
      nlinarith [hratio]) hc
  · have hz0 : c.2.1 ≤ z := by simpa [cubeCoord] using hz
    have hzR : (c.2.1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
    have hcoord : (c.2.1 : ℝ) + 1 / 2 ≤ (z : ℝ) + 1 / 2 := by linarith
    have hscale := mul_le_mul_of_nonneg_left hcoord (show 0 ≤ (Θ₂ : ℝ) by positivity)
    simp only [TiltedIsing.InTopSlab, setCubeCoord] at hc ⊢
    exact lt_of_le_of_lt (by
      have hn : (0 : ℝ) < (n : ℕ) := by positivity
      have hratio :
          ((Θ₁ : ℝ) * ((c.1 : ℝ) + 1 / 2) +
            (Θ₂ : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / (n : ℕ) ≤
          ((Θ₁ : ℝ) * ((c.1 : ℝ) + 1 / 2) +
            (Θ₂ : ℝ) * ((z : ℝ) + 1 / 2)) / (n : ℕ) := by
        apply (div_le_div_iff_of_pos_right hn).2
        nlinarith [hscale]
      nlinarith [hratio]) hc
  · have hz0 : c.2.2 ≤ z := by simpa [cubeCoord] using hz
    have hzR : (c.2.2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
    simp only [TiltedIsing.InTopSlab, setCubeCoord] at hc ⊢
    exact lt_of_lt_of_le hc (by linarith)

private theorem axisUnrotateCube_line (i : Fin 3) (v : Square) (z : ℤ) :
    axisUnrotateCube i (v.1, v.2, z) = setCubeCoord (axisSortingFiberBase i v) i z := by
  fin_cases i <;> rcases v with ⟨a, b⟩ <;> rfl

private theorem axisRotateCube_planeBase (i : Fin 3) (c : Cube) :
    axisSortingFiberBase i (axisPlanePoint i c) = setCubeCoord c i 0 := by
  fin_cases i <;> rfl

private theorem axisUnrotateCube_axisPlaneLine (i : Fin 3) (c : Cube) (z : ℤ) :
    axisUnrotateCube i ((axisPlanePoint i c).1, (axisPlanePoint i c).2, z) =
      setCubeCoord c i z := by
  fin_cases i <;> rfl

private theorem setCubeCoord_zero_then_axis (i : Fin 3) (c : Cube) (z : ℤ) :
    setCubeCoord (setCubeCoord c i 0) i z = setCubeCoord c i z := by
  fin_cases i <;> rfl

private theorem axisLineOccupiedPathDown (σ : Cube → Bool) (v : Square)
    (z : ℤ) (k : ℕ)
    (hline : ∀ j ≤ k, σ (v.1, v.2, z - (j : ℤ)) = true) :
    OccupiedPath σ (v.1, v.2, z) (v.1, v.2, z - (k : ℤ)) := by
  induction k with
  | zero =>
      simpa [OccupiedPath] using (Relation.ReflTransGen.refl : Relation.ReflTransGen
        (fun a b => σ a = true ∧ σ b = true ∧ TiltedIsing.StarAdj a b)
        (v.1, v.2, z) (v.1, v.2, z))
  | succ k ih =>
      have hpath := ih (fun j hj => hline j (Nat.le_trans hj (Nat.le_succ k)))
      have hstep : TiltedIsing.StarAdj
          (v.1, v.2, z - (k : ℤ)) (v.1, v.2, z - ((k + 1 : ℕ) : ℤ)) := by
        have hdiff : z - ((k + 1 : ℕ) : ℤ) = z - (k : ℤ) - 1 := by omega
        rw [hdiff]
        constructor
        · intro heq
          have hz := congrArg (fun x : Cube => x.2.2) heq
          simp at hz
          omega
        · simp [TiltedIsing.StarAdj]
      exact Relation.ReflTransGen.tail hpath
        ⟨hline k (Nat.le_succ k), hline (k + 1) (Nat.le_refl _), hstep⟩

private theorem axisLineVacantPathUp (σ : Cube → Bool) (v : Square)
    (z : ℤ) (k : ℕ)
    (hline : ∀ j ≤ k, σ (v.1, v.2, z + (j : ℤ)) = false) :
    VacantPath σ (v.1, v.2, z) (v.1, v.2, z + (k : ℤ)) := by
  induction k with
  | zero =>
      simpa [VacantPath] using (Relation.ReflTransGen.refl : Relation.ReflTransGen
        (fun a b => σ a = false ∧ σ b = false ∧ TiltedIsing.StarAdj a b)
        (v.1, v.2, z) (v.1, v.2, z))
  | succ k ih =>
      have hpath := ih (fun j hj => hline j (Nat.le_trans hj (Nat.le_succ k)))
      have hstep : TiltedIsing.StarAdj
          (v.1, v.2, z + (k : ℤ)) (v.1, v.2, z + ((k + 1 : ℕ) : ℤ)) := by
        have hdiff : z + ((k + 1 : ℕ) : ℤ) = z + (k : ℤ) + 1 := by omega
        rw [hdiff]
        constructor
        · intro heq
          have hz := congrArg (fun x : Cube => x.2.2) heq
          simp at hz
        · simp [TiltedIsing.StarAdj]
      exact Relation.ReflTransGen.tail hpath
        ⟨hline k (Nat.le_succ k), hline (k + 1) (Nat.le_refl _), hstep⟩

private theorem axisRotatedConfig_hasVerticalEnds {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {i : Fin 3} {σ : Cube → Bool}
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    HasVerticalEnds (axisRotatedConfig i σ) := by
  intro x
  rw [axisRotatedConfig_column]
  exact hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ i (axisSortingFiberBase i x)

private theorem axisRotatedConfig_planeNoBubble {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {i : Fin 3} {σ : Cube → Bool}
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ) :
    PlaneNoBubble (axisRotatedConfig i σ) := by
  let ρ := axisRotatedConfig i σ
  have hends : HasVerticalEnds ρ := axisRotatedConfig_hasVerticalEnds hσ
  refine ⟨hends, ?_, ?_⟩
  · intro c hc
    let c₀ := axisUnrotateCube i c
    obtain ⟨d₀, p, hd⟩ := hBubble c₀
    have hc₀ : σ c₀ = true := by simpa [ρ, axisRotatedConfig, c₀] using hc
    have hb : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d₀ := by
      simpa [hc₀] using hd
    let r := axisRotateCube i d₀
    let v : Square := (r.1, r.2.1)
    rcases hends v with ⟨⟨L, hL⟩, hU⟩
    let target : ℤ := min r.2.2 (L - 1)
    let k : ℕ := Int.toNat (r.2.2 - target)
    have hgap : 0 ≤ r.2.2 - target := by dsimp [target]; omega
    have htarget : r.2.2 - (k : ℤ) = target := by
      have hk : ((Int.toNat (r.2.2 - target) : ℕ) : ℤ) = r.2.2 - target :=
        Int.toNat_of_nonneg hgap
      dsimp [k]
      omega
    have hbelow : target < L := by dsimp [target]; omega
    have hrCoord : r.2.2 = cubeCoord d₀ i := by
      dsimp [r, axisRotateCube]
    have hline (j : ℕ) (hj : j ≤ k) : ρ (v.1, v.2, r.2.2 - (j : ℤ)) = true := by
      have hjR : (j : ℤ) ≤ (k : ℤ) := by exact_mod_cast hj
      have hcoord : r.2.2 - (j : ℤ) ≤ cubeCoord d₀ i := by rw [hrCoord]; omega
      have hslab := axisBottomSlab_lowerMono hb hcoord
      have hspin := hσ.2.1 (setCubeCoord d₀ i (r.2.2 - (j : ℤ))) hslab
      have hrotateLine : axisUnrotateCube i (v.1, v.2, r.2.2 - (j : ℤ)) =
          setCubeCoord d₀ i (r.2.2 - (j : ℤ)) := by
        dsimp [v, r]
        exact axisUnrotateCube_axisPlaneLine i d₀ _
      simpa [ρ, axisRotatedConfig, hrotateLine] using hspin
    have hdown := axisLineOccupiedPathDown ρ v r.2.2 k hline
    have hfirst : OccupiedPath ρ c r := by
      have hpath := axisBubblePath_to_occupied (i := i) p hc₀
      simpa [ρ, c₀, r, axisRotateCube_axisUnrotateCube] using hpath
    have hlast : OccupiedPath ρ r (v.1, v.2, target) := by
      simpa [htarget, r, v] using hdown
    have htailLine : ∀ z < L, ρ (v.1, v.2, z) = true := by
      intro z hz
      have hcol := hL z hz
      simpa [ρ, column, fiber, setCubeCoord] using hcol
    refine ⟨(v.1, v.2, target), Relation.ReflTransGen.trans hfirst hlast, ?_⟩
    exact ⟨v, L, rfl, rfl, hbelow, htailLine⟩
  · intro c hc
    let c₀ := axisUnrotateCube i c
    obtain ⟨d₀, p, hd⟩ := hBubble c₀
    have hc₀ : σ c₀ = false := by simpa [ρ, axisRotatedConfig, c₀] using hc
    have ht : TiltedIsing.InTopSlab n Θ₁ Θ₂ M d₀ := by
      simpa [hc₀] using hd
    let r := axisRotateCube i d₀
    let v : Square := (r.1, r.2.1)
    rcases hends v with ⟨hL, ⟨R, hR⟩⟩
    let target : ℤ := max r.2.2 R
    let k : ℕ := Int.toNat (target - r.2.2)
    have hgap : 0 ≤ target - r.2.2 := by dsimp [target]; omega
    have htarget : r.2.2 + (k : ℤ) = target := by
      have hk : ((Int.toNat (target - r.2.2) : ℕ) : ℤ) = target - r.2.2 :=
        Int.toNat_of_nonneg hgap
      dsimp [k]
      omega
    have habove : R ≤ target := by dsimp [target]; omega
    have hrCoord : r.2.2 = cubeCoord d₀ i := by
      dsimp [r, axisRotateCube]
    have hline (j : ℕ) (hj : j ≤ k) : ρ (v.1, v.2, r.2.2 + (j : ℤ)) = false := by
      have hjR : (j : ℤ) ≤ (k : ℤ) := by exact_mod_cast hj
      have hcoord : cubeCoord d₀ i ≤ r.2.2 + (j : ℤ) := by rw [hrCoord]; omega
      have hslab := axisTopSlab_upperMono ht hcoord
      have hspin := hσ.2.2 (setCubeCoord d₀ i (r.2.2 + (j : ℤ))) hslab
      have hrotateLine : axisUnrotateCube i (v.1, v.2, r.2.2 + (j : ℤ)) =
          setCubeCoord d₀ i (r.2.2 + (j : ℤ)) := by
        dsimp [v, r]
        exact axisUnrotateCube_axisPlaneLine i d₀ _
      simpa [ρ, axisRotatedConfig, hrotateLine] using hspin
    have hup := axisLineVacantPathUp ρ v r.2.2 k hline
    have hfirst : VacantPath ρ c r := by
      have hpath := axisBubblePath_to_vacant (i := i) p hc₀
      simpa [ρ, c₀, r, axisRotateCube_axisUnrotateCube] using hpath
    have hlast : VacantPath ρ r (v.1, v.2, target) := by
      simpa [htarget, r, v] using hup
    have htailLine : ∀ z ≥ R, ρ (v.1, v.2, z) = false := by
      intro z hz
      have hcol := hR z hz
      simpa [ρ, column, fiber, setCubeCoord] using hcol
    refine ⟨(v.1, v.2, target), Relation.ReflTransGen.trans hfirst hlast, ?_⟩
    exact ⟨v, R, rfl, rfl, habove, htailLine⟩

/-- The rotated one-step defect has exactly the quotient support as its changed-column set. -/
theorem axisRotatedConfig_support_eq {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    PlaneDiffSupport (axisRotatedConfig i d.configuration) (axisQuotientHeight d) =
      quotientSupportLift (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
        (axisDefectSupportQuotient d) := by
  ext x
  change column (axisRotatedConfig i d.configuration) x ≠
      column (sosSpin (axisQuotientHeight d)) x ↔
        QuotientAddGroup.mk x ∈ axisDefectSupportQuotient d
  rw [← axisRotatedImage_eq_quotientGraph d,
    axisRotatedConfig_column, axisRotatedConfig_column]
  change x ∈ axisDefectSupport i d.configuration _ ↔
    QuotientAddGroup.mk x ∈ axisDefectSupportQuotient d
  rw [d.supportLiftEq, axisSupportLift]
  exact (mem_axisDefectSupportQuotient d x).symm

/-- An axis defect, after rotating its sorting coordinate vertical, is a modification on the
generic finite transverse quotient. -/
theorem axisTorusDefect_quotientModification {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    IsQuotientModification (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
      (axisRotatedConfig i d.configuration) (axisQuotientPeriodicHeight d)
      (axisDefectSupportQuotient d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact axisRotatedConfig_periodic d
  · rcases d.periodicBubbleFree with ⟨M, hM, hb⟩
    exact axisRotatedConfig_planeNoBubble hM hb
  · intro x
    rw [axisRotatedConfig_column]
    rfl
  · exact axisRotatedConfig_support_eq d

/-- The axis quotient is finite because its period subgroup has finite index. -/
theorem axisSquareTorus_finite (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    Finite (AxisSquareTorus n Θ₁ Θ₂ i) := by
  change Finite (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
  exact transverseQuotientSites_finite (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)

/-- The finite support of an axis defect, now read on the generic quotient carrier. -/
noncomputable def axisDefectSupportFinset {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    Finset (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)) := by
  classical
  letI : Finite (AxisSquareTorus n Θ₁ Θ₂ i) := axisSquareTorus_finite n Θ₁ Θ₂ i
  exact (Set.toFinite d.support).toFinset

/-- Reindexing through the axis quotient preserves the defect support exactly. -/
theorem coe_axisDefectSupportFinset {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (axisDefectSupportFinset d : Set
      (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))) = d.support := by
  classical
  letI : Finite (AxisSquareTorus n Θ₁ Θ₂ i) := axisSquareTorus_finite n Θ₁ Θ₂ i
  ext q
  change q ∈ (Set.toFinite d.support).toFinset ↔ q ∈ d.support
  exact (Set.toFinite d.support).mem_toFinset

/-- The support cardinality is unchanged by viewing the axis torus as a quotient. -/
theorem axisDefectSupportFinset_card_eq_ncard {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (axisDefectSupportFinset d).card = d.support.ncard := by
  rw [← Set.ncard_coe_finset, coe_axisDefectSupportFinset]
  rfl

/-- Every supported transverse class contributes at least two units to the quotient excess.
This is the support-energy half of the axis bridge; the remaining equality with the frozen
per-cell Ising excess requires identifying the axis quotient orbit energy with that carrier. -/
theorem axisTorusDefect_quotientSupportEnergy {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    2 * d.support.ncard ≤ quotientPreimageExcessOn
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) (axisRotatedConfig i d.configuration)
      (axisDefectSupportQuotient d) := by
  classical
  let D := axisDefectSupportFinset d
  have hD : (D : Set (TransverseQuotientSites
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))) = axisDefectSupportQuotient d := by
    dsimp [axisDefectSupportQuotient]
    cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
    exact coe_axisDefectSupportFinset d
  have hmod := axisTorusDefect_quotientModification d
  have hmodD : IsQuotientModification (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
      (axisRotatedConfig i d.configuration) (axisQuotientPeriodicHeight d)
      (D : Set (TransverseQuotientSites
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))) := by
    rw [hD]
    exact hmod
  have hbound := quotientPreimageExcessOn_ge_two_card D hmodD
  calc
    2 * d.support.ncard = 2 * D.card := by
      rw [axisDefectSupportFinset_card_eq_ncard]
    _ ≤ quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
        (axisRotatedConfig i d.configuration) (D : Set _) := hbound
    _ = quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
        (axisRotatedConfig i d.configuration) (axisDefectSupportQuotient d) := by
      rw [hD]

private theorem axisOneFiniteQuotient_eq_innerQuotient (n Θ₁ Θ₂ : ℕ+) :
    axisFiniteTransverseQuotient n Θ₁ Θ₂ 1 = innerQuotientCarrier n Θ₁ Θ₂ := by
  -- The transverse period maps are the same after identifying the axis-1 plane with
  -- `innerTransverseProjection`; their offsets are both the removed x₂-coordinate.
  unfold axisFiniteTransverseQuotient innerQuotientCarrier
  rw [FiniteTransverseQuotient.mk.injEq]
  constructor
  · rfl
  · apply heq_of_eq
    apply AddMonoidHom.ext
    intro p
    have hp₁ : axisPeriodMap n Θ₁ Θ₂ 1
        ((axisPeriodRangeEquiv n Θ₁ Θ₂ 1).symm p) = p.1 := by
      exact congrArg Subtype.val
        ((axisPeriodRangeEquiv n Θ₁ Θ₂ 1).apply_symm_apply p)
    have hp₂ : innerPeriodMap n Θ₁ Θ₂ (innerPeriodLabel n Θ₁ Θ₂ p) = p.1 :=
      innerPeriodLabel_spec n Θ₁ Θ₂ p
    have hlabel : (axisPeriodRangeEquiv n Θ₁ Θ₂ 1).symm p =
        innerPeriodLabel n Θ₁ Θ₂ p := by
      apply axisPeriodMap_injective n Θ₁ Θ₂ 1
      simpa [innerPeriodMap, innerTransverseProjection,
        axisPeriodMap, axisProjection, axisPlanePoint] using hp₁.trans hp₂.symm
    change cubeCoord (physicalPeriods n Θ₁ Θ₂
      ((axisPeriodRangeEquiv n Θ₁ Θ₂ 1).symm p)) 1 =
        (n : ℤ) * (innerPeriodLabel n Θ₁ Θ₂ p).2
    rw [hlabel]
    simp [cubeCoord, physicalPeriods]
    ring

private def axisSwapXY (c : Cube) : Cube := (c.2.1, c.1, c.2.2)

private def axisSwapConfig (σ : Cube → Bool) : Cube → Bool := fun c => σ (axisSwapXY c)

private def axisSwapDirection : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem axisSwapXY_twice (c : Cube) : axisSwapXY (axisSwapXY c) = c := rfl

private theorem axisSwapDirection_twice (j : Fin 3) :
    axisSwapDirection (axisSwapDirection j) = j := by
  simp [axisSwapDirection]

private theorem axisSwapXY_step (c : Cube) (j : Fin 3) :
    axisSwapXY (stepCube c j) = stepCube (axisSwapXY c) (axisSwapDirection j) := by
  fin_cases j <;>
    simp [axisSwapXY, axisSwapDirection, stepCube, setCubeCoord, cubeCoord,
      Equiv.swap_apply_def]

private def axisEnergyBondsIn (D : Set Cube) (σ : Cube → Bool) :
    Set (Cube × Fin 3) := {p | p.1 ∈ D ∧ σ p.1 ≠ σ (stepCube p.1 p.2)}

private def axisEnergyCellDomain (n : ℕ+) : Set Cube :=
  {c | 0 ≤ c.1 ∧ c.1 < (n : ℤ) ∧ 0 ≤ c.2.1 ∧ c.2.1 < (n : ℤ)}

private theorem axisEnergy_eq_bondsIn (n : ℕ+) (σ : Cube → Bool) :
    TiltedIsing.isingEnergy n σ = (axisEnergyBondsIn (axisEnergyCellDomain n) σ).ncard := by
  unfold TiltedIsing.isingEnergy
  congr 1
  ext ⟨c, j⟩
  fin_cases j <;> simp [axisEnergyBondsIn, axisEnergyCellDomain,
    stepCube, cubeCoord, setCubeCoord, Prod.add_def, and_assoc]

private theorem axisSwapXY_isingEnergy (n : ℕ+) (σ : Cube → Bool) :
    TiltedIsing.isingEnergy n (fun c => σ (axisSwapXY c)) =
      TiltedIsing.isingEnergy n σ := by
  rw [axisEnergy_eq_bondsIn, axisEnergy_eq_bondsIn]
  apply Set.ncard_congr (fun p _ => (axisSwapXY p.1, axisSwapDirection p.2))
  · intro p hp
    refine ⟨⟨hp.1.2.2.1, hp.1.2.2.2, hp.1.1, hp.1.2.1⟩, ?_⟩
    simpa [axisSwapXY_step] using hp.2
  · intro p q hp hq heq
    have h := congrArg (fun r : Cube × Fin 3 =>
      (axisSwapXY r.1, axisSwapDirection r.2)) heq
    simpa [axisSwapXY_twice, axisSwapDirection_twice] using h
  · intro p hp
    refine ⟨(axisSwapXY p.1, axisSwapDirection p.2), ?_, ?_⟩
    · refine ⟨⟨hp.1.2.2.1, hp.1.2.2.2, hp.1.1, hp.1.2.1⟩, ?_⟩
      simpa [axisSwapXY_step, axisSwapXY_twice, axisSwapDirection_twice] using hp.2
    · simp [axisSwapXY_twice, axisSwapDirection_twice]

private theorem axisSwapXY_tiltedConfigs (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (fun c => σ (axisSwapXY c)) ∈ TiltedIsing.tiltedConfigs n Θ₂ Θ₁ M := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    exact ⟨(hσ.1 (axisSwapXY c)).2, (hσ.1 (axisSwapXY c)).1⟩
  · intro c hc
    apply hσ.2.1 (axisSwapXY c)
    simpa [TiltedIsing.InBottomSlab, axisSwapXY, add_comm] using hc
  · intro c hc
    apply hσ.2.2 (axisSwapXY c)
    simpa [TiltedIsing.InTopSlab, axisSwapXY, add_comm] using hc

private theorem axisInnerPeriodMap_injective (n A B : ℕ+) :
    Function.Injective (innerPeriodMap n A B) := by
  intro p q hpq
  have h₁ := congrArg Prod.fst hpq
  have h₂ := congrArg Prod.snd hpq
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hB : (B : ℤ) ≠ 0 := by exact_mod_cast B.ne_zero
  have hp₁ : p.1 = q.1 := by
    apply mul_left_cancel₀ hn
    simpa [innerPeriodMap_apply] using h₁
  have hp₂ : p.2 = q.2 := by
    have hcancel : -((A : ℤ) * p.1) - (B : ℤ) * p.2 =
        -((A : ℤ) * q.1) - (B : ℤ) * q.2 := by
      simpa [innerPeriodMap_apply, hp₁] using h₂
    have hcancel' := hcancel
    rw [hp₁] at hcancel'
    have hmul : (B : ℤ) * p.2 = (B : ℤ) * q.2 := by nlinarith
    exact mul_left_cancel₀ hB hmul
  exact Prod.ext hp₁ hp₂

private theorem axisZero_periodMap_eq_innerPeriodMap_swap
    (n Θ₁ Θ₂ : ℕ+) (p : Square) :
    axisPeriodMap n Θ₁ Θ₂ 0 p = innerPeriodMap n Θ₂ Θ₁ (p.2, p.1) := by
  rcases p with ⟨a, b⟩
  simp [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods,
    innerPeriodMap_apply]
  constructor <;> ring

private def axisSubgroupCast {S T : AddSubgroup Square} (h : S = T)
    (p : S) : T := cast (congrArg (fun U : AddSubgroup Square => (U : Type _)) h) p

private theorem axisSubgroupCast_val {S T : AddSubgroup Square} (h : S = T)
    (p : S) : (axisSubgroupCast h p : T).1 = p.1 := by
  cases h
  rfl

private theorem axisAddMonoidHom_heq {S T : AddSubgroup Square} (h : S = T)
    (f : S →+ ℤ) (g : T →+ ℤ)
    (hfg : ∀ p : S, f p = g (axisSubgroupCast h p)) : HEq f g := by
  cases h
  apply heq_of_eq
  ext p
  exact hfg p

private theorem axisZeroFiniteQuotient_eq_innerQuotient (n Θ₁ Θ₂ : ℕ+) :
    axisFiniteTransverseQuotient n Θ₁ Θ₂ 0 = innerQuotientCarrier n Θ₂ Θ₁ := by
  unfold axisFiniteTransverseQuotient innerQuotientCarrier
  have hperiods : (axisPeriodMap n Θ₁ Θ₂ 0).range = innerTransverseLattice n Θ₂ Θ₁ := by
    apply AddSubgroup.ext
    intro x
    change (∃ p, axisPeriodMap n Θ₁ Θ₂ 0 p = x) ↔
      ∃ q, innerPeriodMap n Θ₂ Θ₁ q = x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p.2, p.1), (axisZero_periodMap_eq_innerPeriodMap_swap n Θ₁ Θ₂ p).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q.2, q.1), axisZero_periodMap_eq_innerPeriodMap_swap n Θ₁ Θ₂ (q.2, q.1)⟩
  rw [FiniteTransverseQuotient.mk.injEq]
  constructor
  · exact hperiods
  · apply axisAddMonoidHom_heq hperiods
    intro p
    let q := (axisPeriodRangeEquiv n Θ₁ Θ₂ 0).symm p
    have hp : axisPeriodMap n Θ₁ Θ₂ 0 q = p.1 := by
      exact congrArg Subtype.val
        ((axisPeriodRangeEquiv n Θ₁ Θ₂ 0).apply_symm_apply p)
    have hlabel : innerPeriodLabel n Θ₂ Θ₁ (axisSubgroupCast hperiods p) =
        (q.2, q.1) := by
      apply axisInnerPeriodMap_injective n Θ₂ Θ₁
      calc
        innerPeriodMap n Θ₂ Θ₁
            (innerPeriodLabel n Θ₂ Θ₁ (axisSubgroupCast hperiods p)) = p.1 := by
          rw [innerPeriodLabel_spec, axisSubgroupCast_val]
        _ = axisPeriodMap n Θ₁ Θ₂ 0 q := hp.symm
        _ = innerPeriodMap n Θ₂ Θ₁ (q.2, q.1) :=
          axisZero_periodMap_eq_innerPeriodMap_swap n Θ₁ Θ₂ q
    change cubeCoord (physicalPeriods n Θ₁ Θ₂ q) 0 =
      (n : ℤ) * (innerPeriodLabel n Θ₂ Θ₁ (axisSubgroupCast hperiods p)).2
    rw [hlabel]
    rcases q with ⟨a, b⟩
    simp [cubeCoord, physicalPeriods]
    ring

private def quotientHeightCast {Q R : FiniteTransverseQuotient} (h : Q = R)
    (H : QuotientPeriodicHeight Q) : QuotientPeriodicHeight R :=
  cast (congrArg QuotientPeriodicHeight h) H

private def quotientSetCast {Q R : FiniteTransverseQuotient} (h : Q = R)
    (D : Set (TransverseQuotientSites Q)) : Set (TransverseQuotientSites R) :=
  cast (congrArg (fun S : FiniteTransverseQuotient =>
    Set (TransverseQuotientSites S)) h) D

private theorem quotientModification_cast {Q R : FiniteTransverseQuotient}
    (h : Q = R) (σ : Cube → Bool) (H : QuotientPeriodicHeight Q)
    (D : Set (TransverseQuotientSites Q))
    (hmod : IsQuotientModification Q σ H D) :
    IsQuotientModification R σ (quotientHeightCast h H) (quotientSetCast h D) := by
  cases h
  exact hmod

private theorem quotientIsingEnergy_cast {Q R : FiniteTransverseQuotient}
    (h : Q = R) (σ : Cube → Bool) :
    quotientIsingEnergy Q σ = quotientIsingEnergy R σ := by
  exact congrArg (fun S : FiniteTransverseQuotient => quotientIsingEnergy S σ) h

private theorem quotientHeightCast_val {Q R : FiniteTransverseQuotient}
    (h : Q = R) (H : QuotientPeriodicHeight Q) :
    (quotientHeightCast h H).1 = H.1 := by
  cases h
  rfl

/-- For the direction-1 axis quotient, the finite-index dot-and-arrow energy difference is the
frozen Ising energy difference of the original configuration. This reuses the canonical
`Fin n × Fin Θ₂` cell for the inner quotient and the source's bond reindexing
(the paper, eq. (2.4) [`eq:exact-excess`], §2.2 [`sec:enumeration`]). -/
theorem axisOne_quotientIsingEnergy_eq_isingEnergy_sub
    {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 φ) :
    quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (axisRotatedConfig 1 d.configuration) -
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (sosSpin (axisQuotientHeight d)) =
      TiltedIsing.isingEnergy n d.configuration - TiltedIsing.isingEnergy n φ := by
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 1
  let R := innerQuotientCarrier n Θ₁ Θ₂
  have hcarrier : Q = R := axisOneFiniteQuotient_eq_innerQuotient n Θ₁ Θ₂
  let H := axisQuotientPeriodicHeight d
  let D := axisDefectSupportQuotient d
  have hmodAxis : IsQuotientModification Q (axisRotatedConfig 1 d.configuration) H D := by
    simpa [Q, H, D] using axisTorusDefect_quotientModification d
  have hmodInner : IsQuotientModification R (innerGasCoordinateSwap d.configuration)
      (quotientHeightCast hcarrier H) (quotientSetCast hcarrier D) := by
    have hsigma : axisRotatedConfig 1 d.configuration =
        innerGasCoordinateSwap d.configuration := rfl
    apply quotientModification_cast hcarrier
    simpa only [hsigma] using hmodAxis
  have hquot := quotientPreimageExcessOn_eq_quotientIsingEnergy_sub
    R (quotientHeightCast hcarrier H) (innerGasCoordinateSwap d.configuration)
    (quotientSetCast hcarrier D) hmodInner
  have hgas := innerGas_quotientPreimageExcessOn_eq_orbitEnergy_sub
    n Θ₁ Θ₂ (quotientHeightCast hcarrier H)
    (innerGasCoordinateSwap d.configuration) (quotientSetCast hcarrier D) hmodInner
  have hgas' : quotientPreimageExcessOn R (innerGasCoordinateSwap d.configuration)
      (quotientSetCast hcarrier D) =
      innerGasOrbitEnergy n Θ₂ (innerGasCoordinateSwap d.configuration) -
        innerGasOrbitEnergy n Θ₂ (sosSpin (axisQuotientHeight d)) := by
    rw [quotientHeightCast_val hcarrier H] at hgas
    simpa [H, axisQuotientPeriodicHeight] using hgas
  have hquotGas :
      quotientIsingEnergy Q (axisRotatedConfig 1 d.configuration) -
        quotientIsingEnergy Q (sosSpin (axisQuotientHeight d)) =
        innerGasOrbitEnergy n Θ₂ (innerGasCoordinateSwap d.configuration) -
          innerGasOrbitEnergy n Θ₂ (sosSpin (axisQuotientHeight d)) :=
    by
      have hsigma : axisRotatedConfig 1 d.configuration =
          innerGasCoordinateSwap d.configuration := rfl
      have hσ : quotientIsingEnergy Q (axisRotatedConfig 1 d.configuration) =
          quotientIsingEnergy R (innerGasCoordinateSwap d.configuration) := by
        calc
          _ = quotientIsingEnergy R (axisRotatedConfig 1 d.configuration) :=
            quotientIsingEnergy_cast hcarrier _
          _ = quotientIsingEnergy R (innerGasCoordinateSwap d.configuration) :=
            congrArg (quotientIsingEnergy R) hsigma
      have hbase : quotientIsingEnergy Q (sosSpin (axisQuotientHeight d)) =
          quotientIsingEnergy R (sosSpin (quotientHeightCast hcarrier H).1) := by
        calc
          _ = quotientIsingEnergy R (sosSpin (axisQuotientHeight d)) :=
            quotientIsingEnergy_cast hcarrier _
          _ = quotientIsingEnergy R (sosSpin (quotientHeightCast hcarrier H).1) := by
            congr 1
            change sosSpin H.1 = sosSpin (quotientHeightCast hcarrier H).1
            exact congrArg sosSpin (quotientHeightCast_val hcarrier H).symm
      calc
        _ = quotientIsingEnergy R (innerGasCoordinateSwap d.configuration) -
            quotientIsingEnergy R (sosSpin (quotientHeightCast hcarrier H).1) := by
          rw [hσ, hbase]
        _ = innerGasOrbitEnergy n Θ₂ (innerGasCoordinateSwap d.configuration) -
            innerGasOrbitEnergy n Θ₂ (sosSpin (axisQuotientHeight d)) :=
          hquot.symm.trans hgas'
  rcases d.periodicBubbleFree with ⟨M, hM, _⟩
  have hφ : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    rw [← d.tetrisImage]
    exact tetris_mem_tiltedConfigs n Θ₁ Θ₂ M d.configuration hM 1
  have hEσ := isingEnergy_eq_innerGasOrbitEnergy n Θ₁ Θ₂ M d.configuration hM
  have hEφ := isingEnergy_eq_innerGasOrbitEnergy n Θ₁ Θ₂ M φ hφ
  have hφ' : innerGasCoordinateSwap φ = sosSpin (axisQuotientHeight d) := by
    change axisRotatedConfig 1 φ = sosSpin (axisQuotientHeight d)
    exact axisRotatedImage_eq_quotientGraph d
  rw [hφ'] at hEφ
  calc
    _ = innerGasOrbitEnergy n Θ₂ (innerGasCoordinateSwap d.configuration) -
        innerGasOrbitEnergy n Θ₂ (sosSpin (axisQuotientHeight d)) := hquotGas
    _ = TiltedIsing.isingEnergy n d.configuration - TiltedIsing.isingEnergy n φ := by
      rw [hEσ, hEφ]

/-- The direction-0 axis quotient has the same bond-energy difference as the frozen torus energy.
Swapping the two horizontal coordinates identifies this quotient with the inner gas at parameters
`(Θ₂, Θ₁)` (the paper, eq. (2.4) [`eq:exact-excess`], §2.2 [`sec:enumeration`]). -/
theorem axisZero_quotientIsingEnergy_eq_isingEnergy_sub
    {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 0 φ) :
    quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (axisRotatedConfig 0 d.configuration) -
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (sosSpin (axisQuotientHeight d)) =
      TiltedIsing.isingEnergy n d.configuration - TiltedIsing.isingEnergy n φ := by
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 0
  let R := innerQuotientCarrier n Θ₂ Θ₁
  have hcarrier : Q = R := axisZeroFiniteQuotient_eq_innerQuotient n Θ₁ Θ₂
  let H := axisQuotientPeriodicHeight d
  let D := axisDefectSupportQuotient d
  have hmodAxis : IsQuotientModification Q (axisRotatedConfig 0 d.configuration) H D := by
    simpa [Q, H, D] using axisTorusDefect_quotientModification d
  have hsigma : axisRotatedConfig 0 d.configuration =
      innerGasCoordinateSwap (axisSwapConfig d.configuration) := rfl
  have hmodInner : IsQuotientModification R (axisRotatedConfig 0 d.configuration)
      (quotientHeightCast hcarrier H) (quotientSetCast hcarrier D) := by
    exact quotientModification_cast hcarrier _ _ _ hmodAxis
  have hquot := quotientPreimageExcessOn_eq_quotientIsingEnergy_sub
    R (quotientHeightCast hcarrier H) (axisRotatedConfig 0 d.configuration)
    (quotientSetCast hcarrier D) hmodInner
  have hgas := innerGas_quotientPreimageExcessOn_eq_orbitEnergy_sub
    n Θ₂ Θ₁ (quotientHeightCast hcarrier H) (axisRotatedConfig 0 d.configuration)
    (quotientSetCast hcarrier D) hmodInner
  have hgas' : quotientPreimageExcessOn R (axisRotatedConfig 0 d.configuration)
      (quotientSetCast hcarrier D) =
      innerGasOrbitEnergy n Θ₁ (axisRotatedConfig 0 d.configuration) -
        innerGasOrbitEnergy n Θ₁ (sosSpin (axisQuotientHeight d)) := by
    rw [quotientHeightCast_val hcarrier H] at hgas
    simpa [H, axisQuotientPeriodicHeight] using hgas
  have hquotGas :
      quotientIsingEnergy Q (axisRotatedConfig 0 d.configuration) -
        quotientIsingEnergy Q (sosSpin (axisQuotientHeight d)) =
        innerGasOrbitEnergy n Θ₁ (axisRotatedConfig 0 d.configuration) -
          innerGasOrbitEnergy n Θ₁ (sosSpin (axisQuotientHeight d)) := by
    have hσ : quotientIsingEnergy Q (axisRotatedConfig 0 d.configuration) =
        quotientIsingEnergy R (axisRotatedConfig 0 d.configuration) :=
      quotientIsingEnergy_cast hcarrier _
    have hbase : quotientIsingEnergy Q (sosSpin (axisQuotientHeight d)) =
        quotientIsingEnergy R (sosSpin (quotientHeightCast hcarrier H).1) := by
      calc
        _ = quotientIsingEnergy R (sosSpin (axisQuotientHeight d)) :=
          quotientIsingEnergy_cast hcarrier _
        _ = quotientIsingEnergy R (sosSpin (quotientHeightCast hcarrier H).1) := by
          congr 1
          change sosSpin H.1 = sosSpin (quotientHeightCast hcarrier H).1
          exact congrArg sosSpin (quotientHeightCast_val hcarrier H).symm
    calc
      _ = quotientIsingEnergy R (axisRotatedConfig 0 d.configuration) -
          quotientIsingEnergy R (sosSpin (quotientHeightCast hcarrier H).1) := by
        rw [hσ, hbase]
      _ = innerGasOrbitEnergy n Θ₁ (axisRotatedConfig 0 d.configuration) -
          innerGasOrbitEnergy n Θ₁ (sosSpin (axisQuotientHeight d)) :=
        hquot.symm.trans hgas'
  rcases d.periodicBubbleFree with ⟨M, hM, _⟩
  have hσ : axisSwapConfig d.configuration ∈ TiltedIsing.tiltedConfigs n Θ₂ Θ₁ M :=
    axisSwapXY_tiltedConfigs n Θ₁ Θ₂ M d.configuration hM
  have hφ : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    rw [← d.tetrisImage]
    exact tetris_mem_tiltedConfigs n Θ₁ Θ₂ M d.configuration hM 0
  have hφ' : axisSwapConfig φ ∈ TiltedIsing.tiltedConfigs n Θ₂ Θ₁ M :=
    axisSwapXY_tiltedConfigs n Θ₁ Θ₂ M φ hφ
  have hEσ := isingEnergy_eq_innerGasOrbitEnergy n Θ₂ Θ₁ M
    (axisSwapConfig d.configuration) hσ
  have hEφ := isingEnergy_eq_innerGasOrbitEnergy n Θ₂ Θ₁ M (axisSwapConfig φ) hφ'
  have hgraph : innerGasCoordinateSwap (axisSwapConfig φ) =
      sosSpin (axisQuotientHeight d) := by
    change axisRotatedConfig 0 φ = sosSpin (axisQuotientHeight d)
    exact axisRotatedImage_eq_quotientGraph d
  have hconfigGraph : innerGasCoordinateSwap (axisSwapConfig d.configuration) =
      axisRotatedConfig 0 d.configuration := hsigma.symm
  rw [hconfigGraph] at hEσ
  rw [hgraph] at hEφ
  calc
    _ = innerGasOrbitEnergy n Θ₁ (axisRotatedConfig 0 d.configuration) -
        innerGasOrbitEnergy n Θ₁ (sosSpin (axisQuotientHeight d)) := hquotGas
    _ = TiltedIsing.isingEnergy n (axisSwapConfig d.configuration) -
        TiltedIsing.isingEnergy n (axisSwapConfig φ) := by
      rw [hEσ, hEφ]
    _ = TiltedIsing.isingEnergy n d.configuration - TiltedIsing.isingEnergy n φ := by
      change TiltedIsing.isingEnergy n (fun c => d.configuration (axisSwapXY c)) -
          TiltedIsing.isingEnergy n (fun c => φ (axisSwapXY c)) = _
      rw [axisSwapXY_isingEnergy n d.configuration, axisSwapXY_isingEnergy n φ]

/-- Real-valued axis-to-quotient energy identity for the direction-1 defect. -/
theorem axisOne_isingEnergy_eq_quotientIsingEnergy_sub
    {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 φ) :
    (TiltedIsing.isingEnergy n d.configuration : ℝ) -
        TiltedIsing.isingEnergy n φ =
      (quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (axisRotatedConfig 1 d.configuration) : ℝ) -
        quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
          (sosSpin (axisQuotientHeight d)) := by
  have hsub := axisOne_quotientIsingEnergy_eq_isingEnergy_sub d
  have hbaseLe : TiltedIsing.isingEnergy n φ ≤
      TiltedIsing.isingEnergy n d.configuration := by
    rcases d.periodicBubbleFree with ⟨M, hM, _⟩
    have hstep := (stepExcess n Θ₁ Θ₂ M d.configuration hM 1).2
    have himage : TiltedIsing.isingEnergy n (tetris 1 d.configuration) =
        TiltedIsing.isingEnergy n φ := congrArg (TiltedIsing.isingEnergy n) d.tetrisImage
    have hstep' : (stepExcess n Θ₁ Θ₂ M d.configuration hM 1).val +
        TiltedIsing.isingEnergy n φ = TiltedIsing.isingEnergy n d.configuration := by
      calc
        _ = (stepExcess n Θ₁ Θ₂ M d.configuration hM 1).val +
            TiltedIsing.isingEnergy n (tetris 1 d.configuration) :=
          congrArg (fun e : ℕ => (stepExcess n Θ₁ Θ₂ M d.configuration hM 1).val + e)
            himage.symm
        _ = TiltedIsing.isingEnergy n d.configuration := hstep
    have hnonneg : 0 ≤ (stepExcess n Θ₁ Θ₂ M d.configuration hM 1).val := Nat.zero_le _
    omega
  have hquotLe : quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (sosSpin (axisQuotientHeight d)) ≤
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (axisRotatedConfig 1 d.configuration) := by
    by_cases hne : d.support.Nonempty
    · obtain ⟨x, hx⟩ := hne
      letI : Finite (AxisSquareTorus n Θ₁ Θ₂ 1) :=
        axisSquareTorus_finite n Θ₁ Θ₂ 1
      have hcardNe : d.support.ncard ≠ 0 := Set.ncard_ne_zero_of_mem hx
      have hcard : 1 ≤ d.support.ncard := Nat.one_le_iff_ne_zero.mpr hcardNe
      have hsupport := axisTorusDefect_quotientSupportEnergy d
      have hpositive : 0 < quotientPreimageExcessOn
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
          (axisRotatedConfig 1 d.configuration) (axisDefectSupportQuotient d) := by
        omega
      have hquotient := quotientPreimageExcessOn_eq_quotientIsingEnergy_sub
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1) (axisQuotientPeriodicHeight d)
        (axisRotatedConfig 1 d.configuration) (axisDefectSupportQuotient d)
        (axisTorusDefect_quotientModification d)
      have hgap : 0 <
          quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
              (axisRotatedConfig 1 d.configuration) -
            quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
              (sosSpin (axisQuotientPeriodicHeight d).1) := by
        rw [← hquotient]
        exact hpositive
      have hstrict : quotientIsingEnergy
            (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
            (sosSpin (axisQuotientPeriodicHeight d).1) <
          quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
            (axisRotatedConfig 1 d.configuration) := by omega
      simpa [axisQuotientPeriodicHeight] using hstrict.le
    · have hsupportEmpty : d.support = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hfiberEmpty : axisDefectSupport 1 d.configuration φ = ∅ := by
        rw [d.supportLiftEq, hsupportEmpty]
        simp [axisSupportLift]
      have hconfig : d.configuration = φ := by
        funext c
        have hc : axisPlanePoint 1 c ∉ axisDefectSupport 1 d.configuration φ := by
          rw [hfiberEmpty]
          simp
        let p := axisPlanePoint 1 c
        have hfiber : axisDefectSupport.axisFiber 1 d.configuration p =
            axisDefectSupport.axisFiber 1 φ p := by
          simpa [p, axisDefectSupport] using not_ne_iff.mp hc
        have hpoint := congrFun hfiber (cubeCoord c 1)
        simpa [p, axisPlanePoint, axisDefectSupport.axisFiber,
          axisDefectSupport.axisFiberBase, fiber, setCubeCoord, cubeCoord] using hpoint
      have hrot : axisRotatedConfig 1 d.configuration =
          sosSpin (axisQuotientHeight d) := by
        rw [hconfig]
        exact axisRotatedImage_eq_quotientGraph d
      rw [hrot]
  have hcast := congrArg (fun k : ℕ => (k : ℝ)) hsub
  rw [Nat.cast_sub hquotLe, Nat.cast_sub hbaseLe] at hcast
  linarith

/-- Real-valued axis-to-quotient energy identity for the direction-0 defect. -/
theorem axisZero_isingEnergy_eq_quotientIsingEnergy_sub
    {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 0 φ) :
    (TiltedIsing.isingEnergy n d.configuration : ℝ) -
        TiltedIsing.isingEnergy n φ =
      (quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (axisRotatedConfig 0 d.configuration) : ℝ) -
        quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
          (sosSpin (axisQuotientHeight d)) := by
  have hsub := axisZero_quotientIsingEnergy_eq_isingEnergy_sub d
  have hbaseLe : TiltedIsing.isingEnergy n φ ≤
      TiltedIsing.isingEnergy n d.configuration := by
    rcases d.periodicBubbleFree with ⟨M, hM, _⟩
    have hstep := (stepExcess n Θ₁ Θ₂ M d.configuration hM 0).2
    have himage : TiltedIsing.isingEnergy n (tetris 0 d.configuration) =
        TiltedIsing.isingEnergy n φ := congrArg (TiltedIsing.isingEnergy n) d.tetrisImage
    have hstep' : (stepExcess n Θ₁ Θ₂ M d.configuration hM 0).val +
        TiltedIsing.isingEnergy n φ = TiltedIsing.isingEnergy n d.configuration := by
      calc
        _ = (stepExcess n Θ₁ Θ₂ M d.configuration hM 0).val +
            TiltedIsing.isingEnergy n (tetris 0 d.configuration) :=
          congrArg (fun e : ℕ => (stepExcess n Θ₁ Θ₂ M d.configuration hM 0).val + e)
            himage.symm
        _ = TiltedIsing.isingEnergy n d.configuration := hstep
    have hnonneg : 0 ≤ (stepExcess n Θ₁ Θ₂ M d.configuration hM 0).val := Nat.zero_le _
    omega
  have hquotLe : quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (sosSpin (axisQuotientHeight d)) ≤
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (axisRotatedConfig 0 d.configuration) := by
    by_cases hne : d.support.Nonempty
    · obtain ⟨x, hx⟩ := hne
      letI : Finite (AxisSquareTorus n Θ₁ Θ₂ 0) :=
        axisSquareTorus_finite n Θ₁ Θ₂ 0
      have hcardNe : d.support.ncard ≠ 0 := Set.ncard_ne_zero_of_mem hx
      have hcard : 1 ≤ d.support.ncard := Nat.one_le_iff_ne_zero.mpr hcardNe
      have hsupport := axisTorusDefect_quotientSupportEnergy d
      have hpositive : 0 < quotientPreimageExcessOn
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
          (axisRotatedConfig 0 d.configuration) (axisDefectSupportQuotient d) := by
        omega
      have hquotient := quotientPreimageExcessOn_eq_quotientIsingEnergy_sub
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0) (axisQuotientPeriodicHeight d)
        (axisRotatedConfig 0 d.configuration) (axisDefectSupportQuotient d)
        (axisTorusDefect_quotientModification d)
      have hgap : 0 <
          quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
              (axisRotatedConfig 0 d.configuration) -
            quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
              (sosSpin (axisQuotientPeriodicHeight d).1) := by
        rw [← hquotient]
        exact hpositive
      have hstrict : quotientIsingEnergy
            (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
            (sosSpin (axisQuotientPeriodicHeight d).1) <
          quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
            (axisRotatedConfig 0 d.configuration) := by omega
      simpa [axisQuotientPeriodicHeight] using hstrict.le
    · have hsupportEmpty : d.support = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hfiberEmpty : axisDefectSupport 0 d.configuration φ = ∅ := by
        rw [d.supportLiftEq, hsupportEmpty]
        simp [axisSupportLift]
      have hconfig : d.configuration = φ := by
        funext c
        have hc : axisPlanePoint 0 c ∉ axisDefectSupport 0 d.configuration φ := by
          rw [hfiberEmpty]
          simp
        let p := axisPlanePoint 0 c
        have hfiber : axisDefectSupport.axisFiber 0 d.configuration p =
            axisDefectSupport.axisFiber 0 φ p := by
          simpa [p, axisDefectSupport] using not_ne_iff.mp hc
        have hpoint := congrFun hfiber (cubeCoord c 0)
        simpa [p, axisPlanePoint, axisDefectSupport.axisFiber,
          axisDefectSupport.axisFiberBase, fiber, setCubeCoord, cubeCoord] using hpoint
      have hrot : axisRotatedConfig 0 d.configuration =
          sosSpin (axisQuotientHeight d) := by
        rw [hconfig]
        exact axisRotatedImage_eq_quotientGraph d
      rw [hrot]
  have hcast := congrArg (fun k : ℕ => (k : ℝ)) hsub
  rw [Nat.cast_sub hquotLe, Nat.cast_sub hbaseLe] at hcast
  linarith

end TiltedIsing.Impl.Sos

end

