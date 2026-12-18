-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ActualLayerQuotientBridge
public import TiltedIsing.Impl.Sos.AxisQuotientBridge
public import TiltedIsing.Impl.Sos.TwoStepHistory
public import TiltedIsing.Impl.Tetris.DotArrow
public import TiltedIsing.Impl.Tetris.FirstExit
public import TiltedIsing.Impl.Tetris.QuotientOneStep
public import TiltedIsing.Impl.Models.Basic

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris

/-- Read a quotient configuration in the original cube coordinates. -/
def axisUnrotatedConfig (i : Fin 3) (σ : Cube → Bool) : Cube → Bool :=
  fun c => σ (axisRotateCube i c)

@[simp] theorem axisRotatedConfig_axisUnrotatedConfig (i : Fin 3) (σ : Cube → Bool) :
    axisRotatedConfig i (axisUnrotatedConfig i σ) = σ := by
  funext c
  simp [axisRotatedConfig, axisUnrotatedConfig, axisRotateCube_axisUnrotateCube]

private theorem axisBubblePath_of_occupiedPath {σ : Cube → Bool} {c d : Cube}
    (p : OccupiedPath σ c d) (hc : σ c = true) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b p hab ih =>
      exact Relation.ReflTransGen.tail ih ⟨hab.2.2, hab.2.1.trans hc.symm⟩

private theorem axisBubblePath_of_vacantPath {σ : Cube → Bool} {c d : Cube}
    (p : VacantPath σ c d) (hc : σ c = false) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b p hab ih =>
      exact Relation.ReflTransGen.tail ih ⟨hab.2.2, hab.2.1.trans hc.symm⟩

private theorem axisStarVerticalSub (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y, z - 1) := by
  have hne : (x, y, z) ≠ (x, y, z - 1) := by
    intro h
    have hz : z = z - 1 := by simpa using congrArg (fun c : Cube => c.2.2) h
    omega
  refine ⟨hne, ?_⟩
  change (x - x) ^ 2 + (y - y) ^ 2 + (z - (z - 1)) ^ 2 ≤ 2
  have hz : z - (z - 1) = 1 := by omega
  rw [hz]
  norm_num

private theorem axisStarVerticalAdd (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y, z + 1) := by
  have hne : (x, y, z) ≠ (x, y, z + 1) := by
    intro h
    have hz : z = z + 1 := by simpa using congrArg (fun c : Cube => c.2.2) h
    omega
  refine ⟨hne, ?_⟩
  change (x - x) ^ 2 + (y - y) ^ 2 + (z - (z + 1)) ^ 2 ≤ 2
  have hz : z - (z + 1) = -1 := by omega
  rw [hz]
  norm_num

private theorem axisOccupiedPathDown (σ : Cube → Bool) (hmono : AntitoneIn 2 σ)
    (x y : ℤ) {z₀ z₁ : ℤ} (hle : z₀ ≤ z₁) (hstart : σ (x, y, z₁) = true) :
    OccupiedPath σ (x, y, z₁) (x, y, z₀) ∧ σ (x, y, z₀) = true := by
  exact Int.leInductionDown (m := z₁)
    (motive := fun z _ => OccupiedPath σ (x, y, z₁) (x, y, z) ∧ σ (x, y, z) = true)
    ⟨Relation.ReflTransGen.refl, hstart⟩
    (fun z _ ih => by
      have hstep : stepCube (x, y, z - 1) 2 = (x, y, z) := by
        simp [stepCube, setCubeCoord, cubeCoord]
      have hm : σ (x, y, z) ≤ σ (x, y, z - 1) := by
        have hh := hmono (x, y, z - 1)
        change σ (stepCube (x, y, z - 1) 2) ≤ σ (x, y, z - 1) at hh
        rw [hstep] at hh
        exact hh
      have hprev : σ (x, y, z - 1) = true := by
        by_cases h : σ (x, y, z - 1) = true
        · exact h
        · have hf : σ (x, y, z - 1) = false := Bool.eq_false_of_not_eq_true h
          have hbad : (true : Bool) ≤ false := by simpa [ih.2, hf] using hm
          exact False.elim
            ((not_le_of_gt (show (false : Bool) < true by decide)) hbad)
      exact ⟨ih.1.tail ⟨ih.2, hprev, axisStarVerticalSub x y z⟩, hprev⟩)
    z₀ hle

private theorem axisVacantPathUp (σ : Cube → Bool) (hmono : AntitoneIn 2 σ)
    (x y : ℤ) {z₀ z₁ : ℤ} (hle : z₀ ≤ z₁) (hstart : σ (x, y, z₀) = false) :
    VacantPath σ (x, y, z₀) (x, y, z₁) ∧ σ (x, y, z₁) = false := by
  exact Int.leInduction (m := z₀)
    (motive := fun z _ => VacantPath σ (x, y, z₀) (x, y, z) ∧ σ (x, y, z) = false)
    ⟨Relation.ReflTransGen.refl, hstart⟩
    (fun z _ ih => by
      have hstep : stepCube (x, y, z) 2 = (x, y, z + 1) := by
        simp [stepCube, setCubeCoord, cubeCoord]
      have hm : σ (x, y, z + 1) ≤ σ (x, y, z) := by
        have hh := hmono (x, y, z)
        change σ (stepCube (x, y, z) 2) ≤ σ (x, y, z) at hh
        rw [hstep] at hh
        exact hh
      have hnext : σ (x, y, z + 1) = false := by
        by_cases h : σ (x, y, z + 1) = false
        · exact h
        · have ht : σ (x, y, z + 1) = true := Bool.eq_true_of_not_eq_false h
          have hbad : (true : Bool) ≤ false := by simpa [ht, ih.2] using hm
          exact False.elim
            ((not_le_of_gt (show (false : Bool) < true by decide)) hbad)
      exact ⟨ih.1.tail ⟨ih.2, hnext, axisStarVerticalAdd x y z⟩, hnext⟩)
    z₁ hle

/-- Vertical monotonicity gives the frozen no-bubble paths to both tilted slabs for any cutoff. -/
theorem axisAntitoneIn2_isBubbleFree (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hmono : AntitoneIn 2 σ) : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ := by
  intro c
  by_cases hc : σ c = true
  · let b : ℝ := -(M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
    let L : ℤ := Int.floor (b - 1 / 2) - 1
    have hL : (L : ℝ) + 1 / 2 < b := by
      calc
        (L : ℝ) + 1 / 2 = (Int.floor (b - 1 / 2) : ℝ) - 1 / 2 := by
          dsimp [L]
          push_cast
          ring
        _ ≤ (b - 1 / 2) - 1 / 2 := by linarith [Int.floor_le (b - 1 / 2)]
        _ < b := by linarith
    let d : Cube := (c.1, c.2.1, min c.2.2 L)
    have hdzL : d.2.2 ≤ L := min_le_right _ _
    have hbottom : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d := by
      unfold TiltedIsing.InBottomSlab
      dsimp [d]
      simp only [Int.cast_min]
      have hcoord : min (c.2.2 : ℝ) (L : ℝ) ≤ (L : ℝ) := min_le_right _ _
      calc
        min (c.2.2 : ℝ) (L : ℝ) + 1 / 2 ≤ (L : ℝ) + 1 / 2 := by linarith
        _ < -(M : ℝ) -
          ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
            ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) := by
          simpa [b] using hL
    have hp := axisOccupiedPathDown σ hmono c.1 c.2.1
      (z₀ := min c.2.2 L) (z₁ := c.2.2) (min_le_left _ _) hc
    exact ⟨d, axisBubblePath_of_occupiedPath hp.1 hc,
      by simpa [hc] using hbottom⟩
  · have hcfalse : σ c = false := Bool.eq_false_of_not_eq_true hc
    let b : ℝ := (M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
    let R : ℤ := Int.ceil (b - 1 / 2) + 1
    have hR : b < (R : ℝ) + 1 / 2 := by
      calc
        b = (b - 1 / 2) + 1 / 2 := by ring
        _ ≤ (Int.ceil (b - 1 / 2) : ℝ) + 1 / 2 := by
          linarith [Int.le_ceil (b - 1 / 2)]
        _ < (R : ℝ) + 1 / 2 := by
          dsimp [R]
          push_cast
          linarith
    let d : Cube := (c.1, c.2.1, max c.2.2 R)
    have hdR : R ≤ d.2.2 := le_max_right _ _
    have htop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M d := by
      unfold TiltedIsing.InTopSlab
      dsimp [d]
      simp only [Int.cast_max]
      have hcoord : (R : ℝ) ≤ max (c.2.2 : ℝ) (R : ℝ) := le_max_right _ _
      calc
        (M : ℝ) -
          ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
            ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) <
            (R : ℝ) + 1 / 2 := by simpa [b] using hR
        _ ≤ max (c.2.2 : ℝ) (R : ℝ) + 1 / 2 := by linarith
    have hp := axisVacantPathUp σ hmono c.1 c.2.1
      (z₀ := c.2.2) (z₁ := max c.2.2 R) (le_max_left _ _) hcfalse
    exact ⟨d, axisBubblePath_of_vacantPath hp.1 hcfalse,
      by simpa [hcfalse] using htop⟩

/-- A quotient modification with the source transverse monotonicity and a finite tilted carrier
recovers an actual axis defect with exactly the prescribed quotient support. -/
noncomputable def axisQuotientModification_to_axisDefect
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (hi : i = 0 ∨ i = 1) (M : ℕ)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (href : axisRotatedConfig i φ = sosSpin h.1)
    (D : Set (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)))
    (σ : Cube → Bool)
    (hmod : IsQuotientModification
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) σ h D)
    (hmono : AntitoneIn 1 σ)
    (hsourceCarrier : axisUnrotatedConfig i σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hconnected : ((quotientSupportGraph
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)).induce D).Connected) :
    AxisTorusDefect n Θ₁ Θ₂ i φ := by
  classical
  let raw := axisUnrotatedConfig i σ
  have hmono2 : AntitoneIn 2 raw := by
    intro c
    have hstep : axisRotateCube i (stepCube c 2) =
        stepCube (axisRotateCube i c) 1 := by
      rcases hi with hi0 | hi1
      · rw [hi0]
        rfl
      · rw [hi1]
        rfl
    have h := hmono (axisRotateCube i c)
    change σ (axisRotateCube i (stepCube c 2)) ≤ σ (axisRotateCube i c)
    rw [hstep]
    exact h
  have hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M raw :=
    axisAntitoneIn2_isBubbleFree n Θ₁ Θ₂ M raw hmono2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M raw hsourceCarrier i
  have hrawRot : axisRotatedConfig i raw = σ := by
    simpa [raw] using axisRotatedConfig_axisUnrotatedConfig i σ
  have hcharge : axisConfigQuotientHeight i raw = h.1 := by
    funext v
    have hcol := hmod.2.2.1 v
    have hcol' : charge (fiber i raw (axisSortingFiberBase i v)) =
        charge (column σ v) := by
      have heq := congrArg (fun g : Cube → Bool => charge (column g v)) hrawRot
      rw [axisRotatedConfig_column] at heq
      exact heq
    change charge (fiber i raw (axisSortingFiberBase i v)) = h.1 v
    rw [hcol']
    exact hcol
  have hrotTetris : axisRotatedConfig i (tetris i raw) =
      sosSpin (axisConfigQuotientHeight i raw) := by
    funext c
    have hcoord : axisUnrotateCube i c =
        setCubeCoord (axisSortingFiberBase i (squareOfCube c)) i c.2.2 := by
      fin_cases i <;> rfl
    have hcoord' : cubeCoord
        (setCubeCoord (axisSortingFiberBase i (squareOfCube c)) i c.2.2) i = c.2.2 := by
      fin_cases i <;> rfl
    have hfiber : fiber i raw
        (setCubeCoord (axisSortingFiberBase i (squareOfCube c)) i c.2.2) =
          fiber i raw (axisSortingFiberBase i (squareOfCube c)) := by
      funext z
      fin_cases i <;> rfl
    rw [show axisRotatedConfig i (tetris i raw) c =
      tetris i raw (axisUnrotateCube i c) by rfl, tetris_apply i raw hends]
    rw [hcoord, hfiber]
    rw [hcoord']
    rfl
  have htetris : tetris i raw = φ := by
    have hrot : axisRotatedConfig i (tetris i raw) = axisRotatedConfig i φ := by
      rw [hrotTetris, hcharge, href]
    funext c
    have hvalue := congrFun hrot (axisRotateCube i c)
    change tetris i raw (axisUnrotateCube i (axisRotateCube i c)) =
      φ (axisUnrotateCube i (axisRotateCube i c)) at hvalue
    rw [axisUnrotateCube_axisRotateCube] at hvalue
    exact hvalue
  have hdiff : PlaneDiffSupport σ h.1 = quotientSupportLift
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) D := hmod.2.2.2
  let support : Set (AxisSquareTorus n Θ₁ Θ₂ i) :=
    {q | cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) q ∈ D}
  have hrotSupport : axisDefectSupport i raw φ =
      {v | QuotientAddGroup.mk v ∈ D} := by
    ext v
    change fiber i raw (axisSortingFiberBase i v) ≠
        fiber i φ (axisSortingFiberBase i v) ↔ QuotientAddGroup.mk v ∈ D
    have hcolσ : column σ v = fiber i raw (axisSortingFiberBase i v) := by
      rw [← hrawRot]
      exact axisRotatedConfig_column i raw v
    have hcolφ : column (sosSpin h.1) v = fiber i φ (axisSortingFiberBase i v) := by
      rw [← href]
      exact axisRotatedConfig_column i φ v
    rw [← hcolσ, ← hcolφ]
    change v ∈ PlaneDiffSupport σ h.1 ↔ QuotientAddGroup.mk v ∈ D
    rw [hdiff]
    simp [quotientSupportLift]
  have hsupportLift : axisDefectSupport i raw φ = axisSupportLift i support := by
    rw [hrotSupport]
    ext v
    change (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D ↔
      QuotientAddGroup.mk v ∈ support
    change (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D ↔
      cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i)
        (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D
    cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
    rfl
  have hconnectedAxis : AxisQuotientSqStarConnected i support := by
    have hs : axisSetToQuotient i support = D := by
      ext q
      simp [axisSetToQuotient, support]
    have hconn' : ((quotientSupportGraph
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)).induce
        (axisSetToQuotient i support)).Connected := by
      rw [hs]
      exact hconnected
    have hstar := axisSqStarConnected_of_quotientGraph
      (axisSetToQuotient i support) hconn'
    change AxisQuotientSqStarConnected i (axisSetToQuotient i support) at hstar
    rw [hs] at hstar
    exact hstar
  exact ⟨raw, support, ⟨M, hsourceCarrier, hBubble⟩, htetris,
    hsupportLift, hconnectedAxis⟩

/-- The inverse construction retains the exact quotient configuration and prescribed support,
so it can serve as the inverse on each member of an actual history layer. -/
theorem axisQuotientModification_to_axisDefect_roundTrip
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (hi : i = 0 ∨ i = 1) (M : ℕ)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (href : axisRotatedConfig i φ = sosSpin h.1)
    (D : Set (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)))
    (σ : Cube → Bool)
    (hmod : IsQuotientModification
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) σ h D)
    (hmono : AntitoneIn 1 σ)
    (hsourceCarrier : axisUnrotatedConfig i σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hconnected : ((quotientSupportGraph
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)).induce D).Connected) :
    let d := axisQuotientModification_to_axisDefect hi M h href D σ hmod hmono
      hsourceCarrier hconnected
    (axisDefectQuotientPreimage d).1 = σ ∧
    axisDefectSupportQuotient d = D ∧ axisQuotientHeight d = h.1 := by
  classical
  dsimp only
  let d := axisQuotientModification_to_axisDefect hi M h href D σ hmod hmono
    hsourceCarrier hconnected
  have hrawRot : axisRotatedConfig i d.configuration = σ := by
    simp [d, axisQuotientModification_to_axisDefect, axisUnrotatedConfig,
      axisRotatedConfig, axisRotateCube_axisUnrotateCube]
  have hheight : axisQuotientPeriodicHeight d = h := by
    apply Subtype.ext
    funext v
    change charge (fiber i d.configuration (axisSortingFiberBase i v)) = h.1 v
    have heq := congrArg (fun g : Cube → Bool => charge (column g v)) hrawRot
    rw [axisRotatedConfig_column] at heq
    rw [heq]
    exact hmod.2.2.1 v
  have hsupport : axisDefectSupportQuotient d = D := by
    ext q
    simp [axisDefectSupportQuotient, d, axisQuotientModification_to_axisDefect]
  refine ⟨?_, hsupport, ?_⟩
  · change axisRotatedConfig i d.configuration = σ
    exact hrawRot
  · change axisQuotientHeight d = h.1
    exact congrArg Subtype.val hheight

end TiltedIsing.Impl.Sos

end
