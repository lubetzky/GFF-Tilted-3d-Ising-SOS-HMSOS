-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.InnerGasGraph
public import TiltedIsing.Impl.Sos.InnerFootprint
public import TiltedIsing.Impl.Tetris.QuotientOneStepNode

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Quotient carrier for the inner SOS gas

The inner sorting plane is the quotient by the projection of the physical period lattice
along `x₂` (§3.2 [`sec:sos`]). Swapping `x₂` and `x₃` identifies this
with the generic one-step quotient carrier.
-/

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open scoped Classical

private theorem innerPeriodMap_injective (n Θ₁ Θ₂ : ℕ+):
    Function.Injective (innerPeriodMap n Θ₁ Θ₂) := by
  intro p q hpq
  have h₁ := congrArg Prod.fst hpq
  have h₂ := congrArg Prod.snd hpq
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hθ₂ : (Θ₂ : ℤ) ≠ 0 := by exact_mod_cast Θ₂.ne_zero
  have hp₁ : p.1 = q.1 := by
    apply mul_right_cancel₀ hn
    simpa [innerPeriodMap, innerTransverseProjection,
      TiltedIsing.Impl.Lozenge.physicalPeriods] using h₁
  have hp₂ : p.2 = q.2 := by
    have hcancel : -(p.2 * (Θ₂ : ℤ)) = -(q.2 * (Θ₂ : ℤ)) := by
      simpa [hp₁, innerPeriodMap, innerTransverseProjection,
        TiltedIsing.Impl.Lozenge.physicalPeriods,
        sub_eq_add_neg, add_assoc] using h₂
    apply mul_right_cancel₀ hθ₂
    exact neg_injective hcancel
  exact Prod.ext hp₁ hp₂

/-- Coordinates of a projected physical period in the inner sorting plane
(§3.2 [`sec:sos`]). -/
theorem innerPeriodMap_apply (n Θ₁ Θ₂ : ℕ+) (a : Square) :
    innerPeriodMap n Θ₁ Θ₂ a =
      (((n : ℕ) : ℤ) * a.1,
        -((Θ₁ : ℕ) : ℤ) * a.1 - ((Θ₂ : ℕ) : ℤ) * a.2) := by
  rcases a with ⟨a, b⟩
  simp [innerPeriodMap, innerTransverseProjection,
    TiltedIsing.Impl.Lozenge.physicalPeriods] <;> constructor <;> ring

noncomputable def innerPeriodLabel (n Θ₁ Θ₂ : ℕ+)
    (p : innerTransverseLattice n Θ₁ Θ₂) : Square :=
  Classical.choose p.2

theorem innerPeriodLabel_spec (n Θ₁ Θ₂ : ℕ+)
    (p : innerTransverseLattice n Θ₁ Θ₂) :
    innerPeriodMap n Θ₁ Θ₂ (innerPeriodLabel n Θ₁ Θ₂ p) = p.1 :=
  Classical.choose_spec p.2

private def innerInvariantPeriodSubgroup (σ : Cube → Bool) : AddSubgroup Cube where
  carrier := {v | ∀ c, σ (c + v) = σ c}
  zero_mem' := by intro c; simp
  add_mem' := by
    intro a b ha hb c
    change σ (c + (a + b)) = σ c
    rw [show c + (a + b) = (c + a) + b by abel, hb (c + a), ha c]
  neg_mem' := by
    intro a ha c
    have h := ha (c - a)
    simpa [sub_eq_add_neg] using h.symm

private theorem innerSpin_periodic_on_physicalLattice (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (a : TiltedIsing.Impl.Lozenge.HexCoord)
    (c : Cube) :
    σ (c + TiltedIsing.Impl.Lozenge.physicalPeriods n Θ₁ Θ₂ a) = σ c := by
  let P := innerInvariantPeriodSubgroup σ
  let p₁ : Cube := (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ))
  let p₂ : Cube := (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ))
  have hp₁ : p₁ ∈ P := by
    intro q
    change σ (q.1 + (n : ℤ), q.2.1 + 0, q.2.2 + -(Θ₁ : ℤ)) = σ q
    simpa [p₁, sub_eq_add_neg] using (hσ.1 q).1
  have hp₂ : p₂ ∈ P := by
    intro q
    change σ (q.1 + 0, q.2.1 + (n : ℤ), q.2.2 + -(Θ₂ : ℤ)) = σ q
    simpa [p₂, sub_eq_add_neg] using (hσ.1 q).2
  have hcomb :
      TiltedIsing.Impl.Lozenge.physicalPeriods n Θ₁ Θ₂ a = a.1 • p₁ + a.2 • p₂ := by
    rcases a with ⟨u, v⟩
    ext <;> simp [TiltedIsing.Impl.Lozenge.physicalPeriods, p₁, p₂,
      zsmul_eq_mul] <;> ring
  have hmem : TiltedIsing.Impl.Lozenge.physicalPeriods n Θ₁ Θ₂ a ∈ P := by
    rw [hcomb]
    exact P.add_mem (P.zsmul_mem hp₁ a.1) (P.zsmul_mem hp₂ a.2)
  exact hmem c

/-- The inner quotient's height offset: a period's `x₂` displacement after swapping the
sorting coordinate is `n` times its second period coordinate
(§3.2 [`sec:sos`]). -/
noncomputable def innerPeriodOffset (n Θ₁ Θ₂ : ℕ+) :
    innerTransverseLattice n Θ₁ Θ₂ →+ ℤ where
  toFun p := (n : ℤ) * (innerPeriodLabel n Θ₁ Θ₂ p).2
  map_zero' := by
    have hz : innerPeriodLabel n Θ₁ Θ₂ (0 : innerTransverseLattice n Θ₁ Θ₂) = 0 := by
      apply innerPeriodMap_injective
      calc
        innerPeriodMap n Θ₁ Θ₂
            (innerPeriodLabel n Θ₁ Θ₂ (0 : innerTransverseLattice n Θ₁ Θ₂)) = 0 :=
          innerPeriodLabel_spec n Θ₁ Θ₂ _
        _ = innerPeriodMap n Θ₁ Θ₂ 0 := by
          symm
          exact (innerPeriodMap n Θ₁ Θ₂).map_zero
    simp [hz]
  map_add' p q := by
    have hadd : innerPeriodLabel n Θ₁ Θ₂ (p + q) =
        innerPeriodLabel n Θ₁ Θ₂ p + innerPeriodLabel n Θ₁ Θ₂ q := by
      apply innerPeriodMap_injective
      calc
        innerPeriodMap n Θ₁ Θ₂ (innerPeriodLabel n Θ₁ Θ₂ (p + q)) = (p + q).1 :=
          innerPeriodLabel_spec n Θ₁ Θ₂ (p + q)
        _ = p.1 + q.1 := rfl
        _ = innerPeriodMap n Θ₁ Θ₂ (innerPeriodLabel n Θ₁ Θ₂ p) +
            innerPeriodMap n Θ₁ Θ₂ (innerPeriodLabel n Θ₁ Θ₂ q) := by
          rw [innerPeriodLabel_spec, innerPeriodLabel_spec]
        _ = innerPeriodMap n Θ₁ Θ₂
            (innerPeriodLabel n Θ₁ Θ₂ p + innerPeriodLabel n Θ₁ Θ₂ q) :=
          (innerPeriodMap n Θ₁ Θ₂).map_add _ _ |>.symm
    simp [hadd, mul_add]

/-- After swapping `x₂` and `x₃`, the inner transverse lattice and its height offsets form
the finite quotient carrier required (§3.2 [`sec:sos`]). -/
noncomputable def innerQuotientCarrier (n Θ₁ Θ₂ : ℕ+) : FiniteTransverseQuotient where
  periods := innerTransverseLattice n Θ₁ Θ₂
  finiteIndex := {
    index_ne_zero := by
      have hindex : (innerTransverseLattice n Θ₁ Θ₂).index =
          (n : ℕ) * (Θ₂ : ℕ) := by
        rw [AddSubgroup.index_eq_card, innerSquareTorus_card]
      rw [hindex]
      exact Nat.mul_ne_zero (by exact_mod_cast n.ne_zero)
        (by exact_mod_cast Θ₂.ne_zero)
  }
  heightOffset := innerPeriodOffset n Θ₁ Θ₂

/-- The inner HMSOS height obeys the projected period offsets after swapping `x₂` and `x₃`.
This is the quotient-height condition required to apply the one-step result
(§3.2 [`sec:sos`]). -/
theorem innerColumnMagnetization_periodic (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M)
    (v : Square) (p : innerTransverseLattice n Θ₁ Θ₂) :
    innerColumnMagnetization H.1 (v + p.1) =
      innerColumnMagnetization H.1 v + innerPeriodOffset n Θ₁ Θ₂ p := by
  let a := innerPeriodLabel n Θ₁ Θ₂ p
  have hmap : innerPeriodMap n Θ₁ Θ₂ a = p.1 := innerPeriodLabel_spec n Θ₁ Θ₂ p
  let ℓ : ℤ := ((n : ℕ) : ℤ) * a.2
  have hperiod : ∀ c : Cube,
      H.1 (c + TiltedIsing.Impl.Lozenge.physicalPeriods n Θ₁ Θ₂ a) = H.1 c :=
    innerSpin_periodic_on_physicalLattice n Θ₁ Θ₂ M H.1 H.2.1 a
  have hfiber (k : ℤ) :
      fiber 1 H.1 (v.1 + p.1.1, 0, v.2 + p.1.2) k =
        fiber 1 H.1 (v.1, 0, v.2) (k - ℓ) := by
    change H.1 (v.1 + p.1.1, k, v.2 + p.1.2) =
      H.1 (v.1, k - ℓ, v.2)
    have hper := hperiod (v.1, k - ℓ, v.2)
    have hfirst : p.1.1 = (n : ℤ) * a.1 := by
      have h := congrArg Prod.fst hmap
      simpa [innerPeriodMap_apply] using h.symm
    have hthird : p.1.2 = -((Θ₁ : ℕ) : ℤ) * a.1 -
        ((Θ₂ : ℕ) : ℤ) * a.2 := by
      have h := congrArg Prod.snd hmap
      simpa [innerPeriodMap_apply] using h.symm
    have hvec : TiltedIsing.Impl.Lozenge.physicalPeriods n Θ₁ Θ₂ a =
        (p.1.1, ℓ, p.1.2) := by
      ext
      · dsimp [TiltedIsing.Impl.Lozenge.physicalPeriods]
        rw [hfirst]
        ring
      · dsimp [TiltedIsing.Impl.Lozenge.physicalPeriods, ℓ]
        ring
      · dsimp [TiltedIsing.Impl.Lozenge.physicalPeriods]
        calc
          -(a.1 * ((Θ₁ : ℕ) : ℤ)) - a.2 * ((Θ₂ : ℕ) : ℤ) =
              -((Θ₁ : ℕ) : ℤ) * a.1 - ((Θ₂ : ℕ) : ℤ) * a.2 := by ring
          _ = p.1.2 := hthird.symm
    rw [hvec] at hper
    simpa [ℓ, Prod.mk_add_mk] using hper
  have hcharge := congrArg charge (funext hfiber)
  rw [charge_shift (fiber 1 H.1 (v.1, 0, v.2))
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M H.1 H.2.1 1 (v.1, 0, v.2)) ℓ] at hcharge
  have hoff : innerPeriodOffset n Θ₁ Θ₂ p = ℓ := rfl
  simpa [innerColumnMagnetization, hoff, ℓ] using hcharge

/-- The inner column magnetization is a periodic height on the quotient. -/
noncomputable def innerReferenceHeight (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :
    QuotientPeriodicHeight (innerQuotientCarrier n Θ₁ Θ₂) :=
  ⟨innerColumnMagnetization H.1,
    innerColumnMagnetization_periodic n Θ₁ Θ₂ M H⟩

/-- The coordinate permutation that presents the inner `x₂` sorting direction as the generic
vertical sorting direction. -/
def innerGasCubeSwap (c : Cube) : Cube := (c.1, c.2.2, c.2.1)

def innerGasCoordinateSwap (σ : Cube → Bool) : Cube → Bool :=
  fun c => σ (innerGasCubeSwap c)

@[simp] theorem innerGasCoordinateSwap_apply (σ : Cube → Bool) (x y z : ℤ) :
    innerGasCoordinateSwap σ (x, y, z) = σ (x, z, y) := rfl

/-- Swapping coordinates identifies inner quotient translations with the original physical
period translations (§3.2 [`sec:sos`]). -/
theorem innerGasCoordinateSwap_periodic
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (H : HmsosTorusSurface n Θ₁ Θ₂ M)
    (S : SosInnerFiber n Θ₁ Θ₂ M H)
    (p : (innerQuotientCarrier n Θ₁ Θ₂).periods) (c : Cube) :
    innerGasCoordinateSwap S.1.1
      (quotientTranslateCube (innerQuotientCarrier n Θ₁ Θ₂) p c) =
      innerGasCoordinateSwap S.1.1 c := by
  let a := innerPeriodLabel n Θ₁ Θ₂ p
  have hmap : innerPeriodMap n Θ₁ Θ₂ a = p.1 := innerPeriodLabel_spec n Θ₁ Θ₂ p
  have hfirst : p.1.1 = (n : ℤ) * a.1 := by
    have h := congrArg Prod.fst hmap
    simpa [innerPeriodMap_apply] using h.symm
  have hthird : p.1.2 = -((Θ₁ : ℕ) : ℤ) * a.1 -
      ((Θ₂ : ℕ) : ℤ) * a.2 := by
    have h := congrArg Prod.snd hmap
    simpa [innerPeriodMap_apply] using h.symm
  have htranslate :
      innerGasCubeSwap (quotientTranslateCube
        (innerQuotientCarrier n Θ₁ Θ₂) p c) =
        innerGasCubeSwap c +
          TiltedIsing.Impl.Lozenge.physicalPeriods n Θ₁ Θ₂ a := by
    rcases c with ⟨x, y, z⟩
    dsimp [innerGasCubeSwap, quotientTranslateCube, innerQuotientCarrier,
      TiltedIsing.Impl.Lozenge.physicalPeriods]
    apply Prod.ext
    · calc
        x + p.1.1 = x + ((n : ℤ) * a.1) := congrArg (fun t : ℤ => x + t) hfirst
        _ = x + (a.1 * (n : ℤ)) := by ring
    · apply Prod.ext
      · simp [innerPeriodOffset, a]
        <;> ring
      · calc
          y + p.1.2 = y + (-((Θ₁ : ℕ) : ℤ) * a.1 - ((Θ₂ : ℕ) : ℤ) * a.2) :=
            congrArg (fun t : ℤ => y + t) hthird
          _ = y + (-(a.1 * ((Θ₁ : ℕ) : ℤ)) - a.2 * ((Θ₂ : ℕ) : ℤ)) := by ring
  have hperiod := innerSpin_periodic_on_physicalLattice n Θ₁ Θ₂ M
    S.1.1 S.1.2.1 a (innerGasCubeSwap c)
  calc
    innerGasCoordinateSwap S.1.1
        (quotientTranslateCube (innerQuotientCarrier n Θ₁ Θ₂) p c) =
        S.1.1 (innerGasCubeSwap
          (quotientTranslateCube (innerQuotientCarrier n Θ₁ Θ₂) p c)) := rfl
    _ = S.1.1 (innerGasCubeSwap c +
        TiltedIsing.Impl.Lozenge.physicalPeriods n Θ₁ Θ₂ a) := by rw [htranslate]
    _ = S.1.1 (innerGasCubeSwap c) := hperiod
    _ = innerGasCoordinateSwap S.1.1 c := rfl

/-- The source graph of an HMSOS reference, written after swapping the inner sorting coordinate
(the proof of Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem innerH_coordinateSwap_eq_graph (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :
    innerGasCoordinateSwap H.1 =
      quotientGraphSpin (innerQuotientCarrier n Θ₁ Θ₂)
        (innerReferenceHeight n Θ₁ Θ₂ M H) := by
  funext c
  rcases c with ⟨x, y, z⟩
  change H.1 (x, z, y) =
    decide (z < innerColumnMagnetization H.1 (x, y))
  exact innerColumnMagnetization_graph n Θ₁ Θ₂ M H.1 H.2.2 H.2.1 x z y

private noncomputable def innerTiltPlane (n Θ₁ Θ₂ : ℕ+) (x y : ℤ) : ℝ :=
  ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
    ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))

private theorem innerStarAdj_second_sub (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y - 1, z) := by
  have hne : (x, y, z) ≠ (x, y - 1, z) := by
    intro h
    have hy : y = y - 1 := by simpa using congrArg (fun c : Cube => c.2.1) h
    omega
  refine ⟨hne, ?_⟩
  have hy : y - (y - 1) = 1 := by omega
  simp [TiltedIsing.StarAdj, hy]

private theorem innerStarAdj_second_add (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y + 1, z) := by
  have hne : (x, y, z) ≠ (x, y + 1, z) := by
    intro h
    have hy : y = y + 1 := by simpa using congrArg (fun c : Cube => c.2.1) h
    omega
  refine ⟨hne, ?_⟩
  have hy : y - (y + 1) = -1 := by omega
  simp [TiltedIsing.StarAdj, hy]

private theorem innerStarAdj_last_sub (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y, z - 1) := by
  have hne : (x, y, z) ≠ (x, y, z - 1) := by
    intro h
    have hz : z = z - 1 := by simpa using congrArg (fun c : Cube => c.2.2) h
    omega
  refine ⟨hne, ?_⟩
  have hz : z - (z - 1) = 1 := by omega
  simp [TiltedIsing.StarAdj, hz]

private theorem innerStarAdj_last_add (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y, z + 1) := by
  have hne : (x, y, z) ≠ (x, y, z + 1) := by
    intro h
    have hz : z = z + 1 := by simpa using congrArg (fun c : Cube => c.2.2) h
    omega
  refine ⟨hne, ?_⟩
  have hz : z - (z + 1) = -1 := by omega
  simp [TiltedIsing.StarAdj, hz]

private theorem innerOccupiedPath_last_down (σ : Cube → Bool)
    (hmono : AntitoneIn 2 σ) (x y : ℤ) {z₀ z₁ : ℤ}
    (hle : z₀ ≤ z₁) (hstart : σ (x, y, z₁) = true) :
    OccupiedPath σ (x, y, z₁) (x, y, z₀) ∧ σ (x, y, z₀) = true := by
  exact Int.leInductionDown (m := z₁)
    (motive := fun z _ =>
      OccupiedPath σ (x, y, z₁) (x, y, z) ∧ σ (x, y, z) = true)
    ⟨Relation.ReflTransGen.refl, hstart⟩
    (fun z _ ih => by
      have hstep : stepCube (x, y, z - 1) 2 = (x, y, z) := by
        simp [stepCube, setCubeCoord, cubeCoord]
      have hmono' : σ (x, y, z) ≤ σ (x, y, z - 1) := by
        have hh := hmono (x, y, z - 1)
        change σ (stepCube (x, y, z - 1) 2) ≤ σ (x, y, z - 1) at hh
        rw [hstep] at hh
        exact hh
      have hprev : σ (x, y, z - 1) = true := by
        by_cases h : σ (x, y, z - 1) = true
        · exact h
        · have hf : σ (x, y, z - 1) = false := Bool.eq_false_of_not_eq_true h
          have hbad : (true : Bool) ≤ false := by simpa [ih.2, hf] using hmono'
          exact False.elim
            ((not_le_of_gt (show (false : Bool) < true by decide)) hbad)
      refine ⟨ih.1.tail ⟨ih.2, hprev, innerStarAdj_last_sub x y z⟩, hprev⟩)
    z₀ hle

private theorem innerVacantPath_last_up (σ : Cube → Bool)
    (hmono : AntitoneIn 2 σ) (x y : ℤ) {z₀ z₁ : ℤ}
    (hle : z₀ ≤ z₁) (hstart : σ (x, y, z₀) = false) :
    VacantPath σ (x, y, z₀) (x, y, z₁) ∧ σ (x, y, z₁) = false := by
  exact Int.leInduction (m := z₀)
    (motive := fun z _ =>
      VacantPath σ (x, y, z₀) (x, y, z) ∧ σ (x, y, z) = false)
    ⟨Relation.ReflTransGen.refl, hstart⟩
    (fun z _ ih => by
      have hstep : stepCube (x, y, z) 2 = (x, y, z + 1) := by
        simp [stepCube, setCubeCoord, cubeCoord]
      have hmono' : σ (x, y, z + 1) ≤ σ (x, y, z) := by
        have hh := hmono (x, y, z)
        change σ (stepCube (x, y, z) 2) ≤ σ (x, y, z) at hh
        rw [hstep] at hh
        exact hh
      have hnext : σ (x, y, z + 1) = false := by
        by_cases h : σ (x, y, z + 1) = false
        · exact h
        · have ht : σ (x, y, z + 1) = true := Bool.eq_true_of_not_eq_false h
          have hbad : (true : Bool) ≤ false := by simpa [ht, ih.2] using hmono'
          exact False.elim
            ((not_le_of_gt (show (false : Bool) < true by decide)) hbad)
      refine ⟨ih.1.tail ⟨ih.2, hnext, innerStarAdj_last_add x y z⟩, hnext⟩)
    z₁ hle

private theorem innerOccupiedPath_second_down (σ : Cube → Bool) (x z : ℤ)
    {y₀ y₁ : ℤ} (hle : y₀ ≤ y₁)
    (hline : ∀ y, y₀ ≤ y → y ≤ y₁ → σ (x, y, z) = true) :
    OccupiedPath σ (x, y₁, z) (x, y₀, z) ∧ σ (x, y₀, z) = true := by
  exact Int.leInductionDown (m := y₁)
    (motive := fun y _ => y₀ ≤ y →
      OccupiedPath σ (x, y₁, z) (x, y, z) ∧ σ (x, y, z) = true)
    (fun _ => ⟨Relation.ReflTransGen.refl, hline y₁ hle le_rfl⟩)
    (fun y hy₁ ih hy₀ => by
      have hprev : σ (x, y - 1, z) = true := hline (y - 1) (by omega) (by omega)
      have ih' := ih (by omega)
      refine ⟨ih'.1.tail ⟨ih'.2, hprev, innerStarAdj_second_sub x y z⟩, hprev⟩)
    y₀ hle le_rfl

private theorem innerVacantPath_second_up (σ : Cube → Bool) (x z : ℤ)
    {y₀ y₁ : ℤ} (hle : y₀ ≤ y₁)
    (hline : ∀ y, y₀ ≤ y → y ≤ y₁ → σ (x, y, z) = false) :
    VacantPath σ (x, y₀, z) (x, y₁, z) ∧ σ (x, y₁, z) = false := by
  exact Int.leInduction (m := y₀)
    (motive := fun y _ => y ≤ y₁ →
      VacantPath σ (x, y₀, z) (x, y, z) ∧ σ (x, y, z) = false)
    (fun _ => ⟨Relation.ReflTransGen.refl, hline y₀ le_rfl hle⟩)
    (fun y hy₀ ih hy₁ => by
      have hnext : σ (x, y + 1, z) = false := hline (y + 1) (by omega) (by omega)
      have ih' := ih (by omega)
      refine ⟨ih'.1.tail ⟨ih'.2, hnext, innerStarAdj_second_add x y z⟩, hnext⟩)
    y₁ hle le_rfl

private theorem innerStarAdj_swap {a b : Cube} (hab : TiltedIsing.StarAdj a b) :
    TiltedIsing.StarAdj (innerGasCubeSwap a) (innerGasCubeSwap b) := by
  rcases hab with ⟨hne, hdist⟩
  refine ⟨?_, ?_⟩
  · intro h
    apply hne
    have := congrArg innerGasCubeSwap h
    simpa [innerGasCubeSwap] using this
  · simpa [TiltedIsing.StarAdj, innerGasCubeSwap,
      add_comm, add_left_comm, add_assoc] using hdist

private theorem innerOccupiedPath_swap {σ : Cube → Bool} {a b : Cube}
    (hab : OccupiedPath σ a b) :
    OccupiedPath (innerGasCoordinateSwap σ)
      (innerGasCubeSwap a) (innerGasCubeSwap b) := by
  change Relation.ReflTransGen
    (fun x y => innerGasCoordinateSwap σ x = true ∧
      innerGasCoordinateSwap σ y = true ∧ TiltedIsing.StarAdj x y)
    (innerGasCubeSwap a) (innerGasCubeSwap b)
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hab hstep ih =>
      exact ih.tail ⟨by simpa [innerGasCoordinateSwap, innerGasCubeSwap] using hstep.1,
        by simpa [innerGasCoordinateSwap, innerGasCubeSwap] using hstep.2.1,
        innerStarAdj_swap hstep.2.2⟩

private theorem innerVacantPath_swap {σ : Cube → Bool} {a b : Cube}
    (hab : VacantPath σ a b) :
    VacantPath (innerGasCoordinateSwap σ)
      (innerGasCubeSwap a) (innerGasCubeSwap b) := by
  change Relation.ReflTransGen
    (fun x y => innerGasCoordinateSwap σ x = false ∧
      innerGasCoordinateSwap σ y = false ∧ TiltedIsing.StarAdj x y)
    (innerGasCubeSwap a) (innerGasCubeSwap b)
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hab hstep ih =>
      exact ih.tail ⟨by simpa [innerGasCoordinateSwap, innerGasCubeSwap] using hstep.1,
        by simpa [innerGasCoordinateSwap, innerGasCubeSwap] using hstep.2.1,
        innerStarAdj_swap hstep.2.2⟩

/-- The actual inner sorting-direction no-bubble condition after swapping `x₂` and `x₃`.
The finite tilted slab provides the horizontal tails, while SOS monotonicity lets occupied and
vacant cubes descend or rise to a slab whose phase can be traversed horizontally
(the proof of Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem innerGasCoordinateSwap_planeNoBubble
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) (_hH : tetris 0 H.1 = φ)
    (S : SosInnerFiber n Θ₁ Θ₂ M H) :
    PlaneNoBubble (innerGasCoordinateSwap S.1.1) := by
  let σ := S.1.1
  have hmono : AntitoneIn 2 σ := S.1.2.2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ S.1.2.1
  have hends₂ : HasFiberEnds 1 σ := hends 1
  refine ⟨?_, ?_, ?_⟩
  · intro v
    change HasEnds (fiber 1 σ (v.1, 0, v.2))
    exact hends₂ (v.1, 0, v.2)
  · intro c hc
    rcases c with ⟨x, y, z⟩
    change σ (x, z, y) = true at hc
    let b : ℝ := -(M : ℝ) - innerTiltPlane n Θ₁ Θ₂ x z - 1 / 2
    let low : ℤ := min y (⌈b⌉ - 1)
    have hceil_lt : (⌈b⌉ : ℤ) - 1 < ⌈b⌉ := by omega
    have hceil_real : (((⌈b⌉ : ℤ) - 1 : ℤ) : ℝ) < b :=
      Int.lt_ceil.mp hceil_lt
    have hlow_real : (low : ℝ) < b := by
      dsimp [low]
      exact lt_of_le_of_lt (by exact_mod_cast min_le_right y (⌈b⌉ - 1)) hceil_real
    have hlow_bottom : (low : ℝ) + 1 / 2 <
        -(M : ℝ) - innerTiltPlane n Θ₁ Θ₂ x z := by
      dsimp [b] at hlow_real
      linarith
    have hlow_le : low ≤ y := by dsimp [low]; exact min_le_left _ _
    have htilt_mono (y' : ℤ) (hy' : y' ≤ z) :
        innerTiltPlane n Θ₁ Θ₂ x y' ≤ innerTiltPlane n Θ₁ Θ₂ x z := by
      unfold innerTiltPlane
      have hden : (0 : ℝ) < ((n : ℕ) : ℝ) := by positivity
      have hcast : (y' : ℝ) ≤ (z : ℝ) := by exact_mod_cast hy'
      apply (div_le_div_iff_of_pos_right hden).2
      have hθ : (0 : ℝ) ≤ (Θ₂ : ℕ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hcast hθ]
    have hbottom (y' : ℤ) (hy' : y' ≤ z) :
        TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (x, y', low) := by
      dsimp [TiltedIsing.InBottomSlab]
      have hplane : -(M : ℝ) - innerTiltPlane n Θ₁ Θ₂ x z ≤
          -(M : ℝ) - innerTiltPlane n Θ₁ Θ₂ x y' := by
        linarith [htilt_mono y' hy']
      exact lt_of_lt_of_le hlow_bottom hplane
    have hspin (y' : ℤ) (hy' : y' ≤ z) : σ (x, y', low) = true :=
      S.1.2.1.2.1 (x, y', low) (hbottom y' hy')
    rcases hends₂ (x, 0, low) with ⟨⟨L, hL⟩, _⟩
    have htail (k : ℤ) (hk : k < L) : σ (x, k, low) = true := by
      simpa [fiber, setCubeCoord, cubeCoord] using hL k hk
    let left : ℤ := min z (L - 1)
    have hleftL : left < L := by dsimp [left]; omega
    have hlowline (k : ℤ) (hk₀ : left ≤ k) (hk₁ : k ≤ z) :
        σ (x, k, low) = true := hspin k (by omega)
    have pdown := innerOccupiedPath_last_down σ hmono x z hlow_le hc
    have pleft := innerOccupiedPath_second_down σ x low (by
      dsimp [left]
      exact min_le_left _ _) hlowline
    have poriginal : OccupiedPath σ (x, z, y) (x, left, low) :=
      pdown.1.trans pleft.1
    have pswapped : OccupiedPath (innerGasCoordinateSwap σ)
        (x, y, z) (x, low, left) := by
      simpa [innerGasCoordinateSwap, innerGasCubeSwap] using innerOccupiedPath_swap poriginal
    have htail' : ∀ k : ℤ, k < L →
        innerGasCoordinateSwap σ (x, low, k) = true := by
      intro k hk
      simpa [innerGasCoordinateSwap, innerGasCubeSwap] using htail k hk
    refine ⟨(x, low, left), pswapped,
      ⟨(x, low), L, rfl, rfl, hleftL, htail'⟩⟩
  · intro c hc
    rcases c with ⟨x, y, z⟩
    change σ (x, z, y) = false at hc
    let b : ℝ := (M : ℝ) - innerTiltPlane n Θ₁ Θ₂ x z - 1 / 2
    let high : ℤ := max y (⌊b⌋ + 1)
    have hfloor_lt : b < ((⌊b⌋ + 1 : ℤ) : ℝ) := by
      have h := Int.floor_lt.mp (show ⌊b⌋ < ⌊b⌋ + 1 by omega)
      exact_mod_cast h
    have hhigh_real : b < (high : ℝ) := by
      dsimp [high]
      exact lt_of_lt_of_le hfloor_lt (by exact_mod_cast le_max_right y (⌊b⌋ + 1))
    have hhigh_above : (M : ℝ) - innerTiltPlane n Θ₁ Θ₂ x z <
        (high : ℝ) + 1 / 2 := by
      dsimp [b] at hhigh_real
      linarith
    have hhigh_le : y ≤ high := by dsimp [high]; exact le_max_left _ _
    have htilt_mono (z' : ℤ) (hz' : z ≤ z') :
        innerTiltPlane n Θ₁ Θ₂ x z ≤ innerTiltPlane n Θ₁ Θ₂ x z' := by
      unfold innerTiltPlane
      have hden : (0 : ℝ) < ((n : ℕ) : ℝ) := by positivity
      have hcast : (z : ℝ) ≤ (z' : ℝ) := by exact_mod_cast hz'
      apply (div_le_div_iff_of_pos_right hden).2
      have hθ : (0 : ℝ) ≤ (Θ₂ : ℕ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hcast hθ]
    have htop (z' : ℤ) (hz' : z ≤ z') :
        TiltedIsing.InTopSlab n Θ₁ Θ₂ M (x, z', high) := by
      dsimp [TiltedIsing.InTopSlab]
      have hplane : (M : ℝ) - innerTiltPlane n Θ₁ Θ₂ x z' ≤
          (M : ℝ) - innerTiltPlane n Θ₁ Θ₂ x z := by
        linarith [htilt_mono z' hz']
      exact lt_of_le_of_lt hplane hhigh_above
    have hspin (z' : ℤ) (hz' : z ≤ z') : σ (x, z', high) = false :=
      S.1.2.1.2.2 (x, z', high) (htop z' hz')
    rcases hends₂ (x, 0, high) with ⟨_, ⟨R, hR⟩⟩
    have htail (k : ℤ) (hk : R ≤ k) : σ (x, k, high) = false := by
      simpa [fiber, setCubeCoord, cubeCoord] using hR k hk
    let right : ℤ := max z R
    have hrightR : R ≤ right := by dsimp [right]; exact le_max_right _ _
    have hline (k : ℤ) (hk₀ : z ≤ k) (hk₁ : k ≤ right) :
        σ (x, k, high) = false := hspin k (by omega)
    have pup := innerVacantPath_last_up σ hmono x z hhigh_le hc
    have pright := innerVacantPath_second_up σ x high (by
      dsimp [right]
      exact le_max_left _ _) hline
    have poriginal : VacantPath σ (x, z, y) (x, right, high) :=
      pup.1.trans pright.1
    have pswapped : VacantPath (innerGasCoordinateSwap σ)
        (x, y, z) (x, high, right) := by
      simpa [innerGasCoordinateSwap, innerGasCubeSwap] using innerVacantPath_swap poriginal
    have htail' : ∀ k : ℤ, R ≤ k →
        innerGasCoordinateSwap σ (x, high, k) = false := by
      intro k hk
      simpa [innerGasCoordinateSwap, innerGasCubeSwap] using htail k hk
    refine ⟨(x, high, right), pswapped,
      ⟨(x, high), R, rfl, rfl, hrightR, htail'⟩⟩

/-- Every finite-volume inner SOS preimage gives an actual quotient-fiber state after
swapping `x₂` and `x₃`. The quotient height is the column charge of the HMSOS reference
(the proof of Lemma 3.15 [`lem:sos-inner-gas`]). -/
noncomputable def innerGasCoordinateSwap_toQuotientOneStepFiber
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) (hH : tetris 0 H.1 = φ)
    (S : SosInnerFiber n Θ₁ Θ₂ M H) :
    QuotientOneStepFiber (innerQuotientCarrier n Θ₁ Θ₂)
      (innerReferenceHeight n Θ₁ Θ₂ M H) := by
  refine ⟨innerGasCoordinateSwap S.1.1, ?_⟩
  change IsQuotientPeriodicConfig (innerQuotientCarrier n Θ₁ Θ₂)
      (innerGasCoordinateSwap S.1.1) ∧
    PlaneNoBubble (innerGasCoordinateSwap S.1.1) ∧
    (∀ x, charge (column (innerGasCoordinateSwap S.1.1) x) =
      (innerReferenceHeight n Θ₁ Θ₂ M H).1 x)
  refine ⟨?_, innerGasCoordinateSwap_planeNoBubble n Θ₁ Θ₂ M φ H hH S, ?_⟩
  · intro p c
    exact innerGasCoordinateSwap_periodic n Θ₁ Θ₂ M H S p c
  · intro x
    change charge (fiber 1 S.1.1 (x.1, 0, x.2)) =
      charge (fiber 1 H.1 (x.1, 0, x.2))
    exact (sosInnerGasFiber_column_graph n Θ₁ Θ₂ M φ H hH S).2.1 (x.1, 0, x.2)

/-- The coordinate-swapped SOS preimage retains the monotonicity of the HMSOS fiber in the
transverse coordinate, as required by the quotient polymer factorization with retained input
monotonicity (the proof of Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem innerGasCoordinateSwap_antitoneOne
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) (hH : tetris 0 H.1 = φ)
    (S : SosInnerFiber n Θ₁ Θ₂ M H) :
    AntitoneIn 1 (innerGasCoordinateSwap S.1.1) := by
  intro c
  rcases c with ⟨x, y, z⟩
  change S.1.1 (x, z, y + 1) ≤ S.1.1 (x, z, y)
  exact (sosInnerGasFiber_column_graph n Θ₁ Θ₂ M φ H hH S).2.2.1 (x, z, y)

/-- The finite SOS fiber embeds into the quotient one-step fiber while preserving its retained
transverse monotonicity. Injectivity follows because the coordinate swap is an involution
(the proof of Lemma 3.15 [`lem:sos-inner-gas`]). -/
noncomputable def innerGasCoordinateSwap_embedding
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) (hH : tetris 0 H.1 = φ) :
    SosInnerFiber n Θ₁ Θ₂ M H ↪
      {S : QuotientOneStepFiber (innerQuotientCarrier n Θ₁ Θ₂)
        (innerReferenceHeight n Θ₁ Θ₂ M H) // AntitoneIn 1 S.1} where
  toFun S :=
    ⟨innerGasCoordinateSwap_toQuotientOneStepFiber n Θ₁ Θ₂ M φ H hH S,
      innerGasCoordinateSwap_antitoneOne n Θ₁ Θ₂ M φ H hH S⟩
  inj' := by
    intro S T h
    apply Subtype.ext
    apply Subtype.ext
    have hcfg : innerGasCoordinateSwap S.1.1 = innerGasCoordinateSwap T.1.1 :=
      congrArg (fun z : {R : QuotientOneStepFiber (innerQuotientCarrier n Θ₁ Θ₂)
          (innerReferenceHeight n Θ₁ Θ₂ M H) // AntitoneIn 1 R.1} => z.1.1) h
    funext c
    have hc := congrFun hcfg (innerGasCubeSwap c)
    simpa [innerGasCoordinateSwap, innerGasCubeSwap] using hc

/-- The finite graph induced by a defect support on the inner transverse quotient.  Quotient
vertices, rather than representatives in a chosen fundamental domain, are the graph vertices;
this keeps wrapped and whole-torus supports intact (Lemma 3.15 [`lem:sos-inner-gas`]). -/
noncomputable def innerGasSupportGraph (n Θ₁ Θ₂ : ℕ+) (U : Finset
    (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂))) :
    SimpleGraph {v : TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂) // v ∈ U} :=
  (quotientSupportGraph (innerQuotientCarrier n Θ₁ Θ₂)).induce (U : Set _)

/-- The quotient vertices in one connected component of a finite inner defect support. -/
noncomputable def innerGasSupportComponent (n Θ₁ Θ₂ : ℕ+) (U : Finset
    (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)))
    (c : (innerGasSupportGraph n Θ₁ Θ₂ U).ConnectedComponent) :
    Finset (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)) := by
  classical
  exact (Finset.univ.filter fun v : {v : TransverseQuotientSites
      (innerQuotientCarrier n Θ₁ Θ₂) // v ∈ U} =>
    (innerGasSupportGraph n Θ₁ Θ₂ U).connectedComponentMk v = c).image Subtype.val

/-- Membership in an inner support component is its connected-component class in the induced
quotient graph. -/
theorem mem_innerGasSupportComponent (n Θ₁ Θ₂ : ℕ+) (U : Finset
    (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)))
    (c : (innerGasSupportGraph n Θ₁ Θ₂ U).ConnectedComponent) (v :
      TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)) :
    v ∈ innerGasSupportComponent n Θ₁ Θ₂ U c ↔
      ∃ hv : v ∈ U,
        (innerGasSupportGraph n Θ₁ Θ₂ U).connectedComponentMk ⟨v, hv⟩ = c := by
  classical
  simp [innerGasSupportComponent]

/-- Each connected component is a subset of the support being decomposed. -/
theorem innerGasSupportComponent_subset (n Θ₁ Θ₂ : ℕ+) (U : Finset
    (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)))
    (c : (innerGasSupportGraph n Θ₁ Θ₂ U).ConnectedComponent) :
    innerGasSupportComponent n Θ₁ Θ₂ U c ⊆ U := by
  intro v hv
  exact (mem_innerGasSupportComponent n Θ₁ Θ₂ U c v).mp hv |>.choose

/-- A connected component has at least one quotient vertex. -/
theorem innerGasSupportComponent_nonempty (n Θ₁ Θ₂ : ℕ+) (U : Finset
    (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)))
    (c : (innerGasSupportGraph n Θ₁ Θ₂ U).ConnectedComponent) :
    (innerGasSupportComponent n Θ₁ Θ₂ U c).Nonempty := by
  classical
  obtain ⟨v, hv⟩ := c.exists_rep
  refine ⟨v.1, (mem_innerGasSupportComponent n Θ₁ Θ₂ U c v.1).mpr ?_⟩
  change (innerGasSupportGraph n Θ₁ Θ₂ U).connectedComponentMk v = c at hv
  exact ⟨v.2, hv⟩

/-- The quotient support is the union of its connected components. -/
theorem innerGasSupportComponents_union (n Θ₁ Θ₂ : ℕ+) (U : Finset
    (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂))) :
    (Finset.univ.image (innerGasSupportComponent n Θ₁ Θ₂ U)).biUnion id = U := by
  classical
  ext v
  constructor
  · intro hv
    rcases Finset.mem_biUnion.mp hv with ⟨C, hC, hvC⟩
    rcases Finset.mem_image.mp hC with ⟨c, -, rfl⟩
    exact innerGasSupportComponent_subset n Θ₁ Θ₂ U c hvC
  · intro hv
    let c := (innerGasSupportGraph n Θ₁ Θ₂ U).connectedComponentMk ⟨v, hv⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨innerGasSupportComponent n Θ₁ Θ₂ U c, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    · exact (mem_innerGasSupportComponent n Θ₁ Θ₂ U c v).mpr ⟨hv, rfl⟩

/-- Distinct connected components have no quotient star adjacency between them, including a
quotient edge that closes to a loop. -/
theorem innerGasSupportComponents_separated (n Θ₁ Θ₂ : ℕ+) (U : Finset
    (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)))
    {c d : (innerGasSupportGraph n Θ₁ Θ₂ U).ConnectedComponent} (hcd : c ≠ d)
    {v w : TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)}
    (hv : v ∈ innerGasSupportComponent n Θ₁ Θ₂ U c)
    (hw : w ∈ innerGasSupportComponent n Θ₁ Θ₂ U d) :
    ¬ quotientSqStarAdj (innerQuotientCarrier n Θ₁ Θ₂) v w := by
  intro hadj
  obtain ⟨hvU, hcv⟩ := (mem_innerGasSupportComponent n Θ₁ Θ₂ U c v).mp hv
  obtain ⟨hwU, hdw⟩ := (mem_innerGasSupportComponent n Θ₁ Θ₂ U d w).mp hw
  have hcomponent_eq (hvw : v = w) : c = d := by
    have hsubtype : (⟨v, hvU⟩ : {v : TransverseQuotientSites
        (innerQuotientCarrier n Θ₁ Θ₂) // v ∈ U}) = ⟨w, hwU⟩ := Subtype.ext hvw
    have hclass : (innerGasSupportGraph n Θ₁ Θ₂ U).connectedComponentMk
          ⟨v, hvU⟩ =
        (innerGasSupportGraph n Θ₁ Θ₂ U).connectedComponentMk ⟨w, hwU⟩ :=
      congrArg (innerGasSupportGraph n Θ₁ Θ₂ U).connectedComponentMk hsubtype
    exact hcv.symm.trans (hclass.trans hdw)
  rcases hadj with heq | ⟨x, y, hx, hy, hxy⟩
  · exact hcd (hcomponent_eq heq)
  · have hne : v ≠ w := by
      intro h
      exact hcd (hcomponent_eq h)
    have hedge : (innerGasSupportGraph n Θ₁ Θ₂ U).Adj ⟨v, hvU⟩ ⟨w, hwU⟩ := by
      change v ≠ w ∧ quotientSqStarAdj (innerQuotientCarrier n Θ₁ Θ₂) v w
      exact ⟨hne, Or.inr ⟨x, y, hx, hy, hxy⟩⟩
    have hclass := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hedge
    exact hcd (hcv.symm.trans (hclass.trans hdw))

/-- The induced quotient graph is connected on each of its connected components. -/
theorem innerGasSupportComponent_connected (n Θ₁ Θ₂ : ℕ+) (U : Finset
    (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)))
    (c : (innerGasSupportGraph n Θ₁ Θ₂ U).ConnectedComponent) :
    ((quotientSupportGraph (innerQuotientCarrier n Θ₁ Θ₂)).induce
      (innerGasSupportComponent n Θ₁ Θ₂ U c : Set
        (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)))).Connected := by
  classical
  let G := innerGasSupportGraph n Θ₁ Θ₂ U
  let V := TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)
  let H := (quotientSupportGraph (innerQuotientCarrier n Θ₁ Θ₂)).induce
    (innerGasSupportComponent n Θ₁ Θ₂ U c : Set V)
  let f : c → {v : V // v ∈ innerGasSupportComponent n Θ₁ Θ₂ U c} := fun x =>
    ⟨x.1.1, (mem_innerGasSupportComponent n Θ₁ Θ₂ U c x.1.1).mpr
      ⟨x.1.2, by change x.1 ∈ c; exact x.2⟩⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
  obtain ⟨v, hv⟩ := innerGasSupportComponent_nonempty n Θ₁ Θ₂ U c
  refine ⟨⟨v, hv⟩, ?_⟩
  intro b
  obtain ⟨vu, hvc⟩ := (mem_innerGasSupportComponent n Θ₁ Θ₂ U c v).mp hv
  obtain ⟨vb, hvb⟩ := (mem_innerGasSupportComponent n Θ₁ Θ₂ U c b.1).mp b.2
  let a' : c := ⟨⟨v, vu⟩, by simpa [G, hvc]⟩
  let b' : c := ⟨⟨b.1, vb⟩, by simpa [G, hvb]⟩
  have hab' : c.toSimpleGraph.Reachable a' b' :=
    (SimpleGraph.ConnectedComponent.connected_toSimpleGraph c).preconnected a' b'
  obtain ⟨w⟩ := hab'
  have hwalk : ∀ {x y : c}, c.toSimpleGraph.Walk x y →
      Relation.ReflTransGen H.Adj (f x) (f y) := by
    intro x y p
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons x y z hxy p ih =>
      have hadj : H.Adj (f x) (f y) := by
        change (quotientSupportGraph (innerQuotientCarrier n Θ₁ Θ₂)).Adj
          (f x).1 (f y).1
        refine ⟨?_, hxy.2⟩
        intro heq
        apply hxy.1
        exact heq
      exact Relation.ReflTransGen.head hadj ih
  have hreach : H.Reachable (f a') (f b') :=
    (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hwalk w)
  have ha : f a' = ⟨v, hv⟩ := by
    apply Subtype.ext
    rfl
  have hb : f b' = b := by
    apply Subtype.ext
    rfl
  rw [← ha, ← hb]
  exact hreach

/-- Every inner quotient defect support has a finite hard-core decomposition into its connected
components. Each component is connected and distinct components are pairwise non-star-adjacent.
The quotient carrier is finite, so this includes noncontractible supports and the whole torus
(Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem innerGas_support_component_decomposition
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) (hH : tetris 0 H.1 = φ)
    (S : SosInnerFiber n Θ₁ Θ₂ M H) :
    let Q := innerQuotientCarrier n Θ₁ Θ₂
    let h := innerReferenceHeight n Θ₁ Θ₂ M H
    let x := innerGasCoordinateSwap_embedding n Θ₁ Θ₂ M φ H hH S
    let U := quotientFiberDefectSupportFinset Q h x.1
    ∃ k : ℕ, ∃ D : Fin k → Set (TransverseQuotientSites Q),
      (∀ i, (D i).Nonempty) ∧
      (∀ i, ((quotientSupportGraph Q).induce (D i)).Connected) ∧
      QuotientPairwiseSeparatedSupports Q D ∧
      (⋃ i, D i) = quotientFiberDefectSupport Q h x.1 := by
  classical
  let Q := innerQuotientCarrier n Θ₁ Θ₂
  let h := innerReferenceHeight n Θ₁ Θ₂ M H
  let x := innerGasCoordinateSwap_embedding n Θ₁ Θ₂ M φ H hH S
  let U := quotientFiberDefectSupportFinset Q h x.1
  let C := (innerGasSupportGraph n Θ₁ Θ₂ U).ConnectedComponent
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Finite {v : TransverseQuotientSites Q // v ∈ U} := inferInstance
  letI : Fintype {v : TransverseQuotientSites Q // v ∈ U} := Fintype.ofFinite _
  have hinj : Function.Injective (fun c : C => Classical.choose c.exists_rep) := by
    intro c d hcd
    calc
      c = (innerGasSupportGraph n Θ₁ Θ₂ U).connectedComponentMk
          (Classical.choose c.exists_rep) := (Classical.choose_spec c.exists_rep).symm
      _ = (innerGasSupportGraph n Θ₁ Θ₂ U).connectedComponentMk
          (Classical.choose d.exists_rep) := congrArg _ hcd
      _ = d := Classical.choose_spec d.exists_rep
  letI : Finite C := Finite.of_injective (fun c : C => Classical.choose c.exists_rep) hinj
  letI : Fintype C := Fintype.ofFinite C
  let k := Fintype.card C
  have hU : (U : Set (TransverseQuotientSites Q)) =
      quotientFiberDefectSupport Q h x.1 := by
    simp [U, quotientFiberDefectSupportFinset]
  by_cases hUempty : U = ∅
  · subst U
    have hSupportEmpty : quotientFiberDefectSupport Q h x.1 = ∅ := by
      have hcoe := congrArg (fun V : Finset (TransverseQuotientSites Q) =>
        (V : Set (TransverseQuotientSites Q))) hUempty
      simpa [quotientFiberDefectSupportFinset] using hcoe
    refine ⟨0, Fin.elim0, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i j
      exact Fin.elim0 i
    · simpa [Q, h, x] using hSupportEmpty.symm
  · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUempty
    letI : Nonempty C := by
      obtain ⟨v, hv⟩ := hUne
      exact ⟨(innerGasSupportGraph n Θ₁ Θ₂ U).connectedComponentMk ⟨v, hv⟩⟩
    let e : Fin k ≃ C := (Fintype.equivFin C).symm
    let D : Fin k → Set (TransverseQuotientSites Q) := fun i =>
      (innerGasSupportComponent n Θ₁ Θ₂ U (e i) : Set _)
    refine ⟨k, D, ?_, ?_, ?_, ?_⟩
    · intro i
      exact innerGasSupportComponent_nonempty n Θ₁ Θ₂ U (e i)
    · intro i
      simpa [D, Q, U, C, e] using innerGasSupportComponent_connected n Θ₁ Θ₂ U (e i)
    · intro i j hij v hv w hw
      apply innerGasSupportComponents_separated n Θ₁ Θ₂ U ?_ hv hw
      intro heq
      exact hij (e.injective heq)
    · ext v
      constructor
      · intro hv
        rcases Set.mem_iUnion.mp hv with ⟨i, hi⟩
        have hvU : v ∈ U := innerGasSupportComponent_subset n Θ₁ Θ₂ U (e i) hi
        change v ∈ quotientFiberDefectSupport Q h x.1
        rw [← hU]
        exact hvU
      · intro hv
        change v ∈ quotientFiberDefectSupport Q h x.1 at hv
        have hvU : v ∈ U := by
          change v ∈ (U : Set (TransverseQuotientSites Q))
          rw [hU]
          exact hv
        let c := (innerGasSupportGraph n Θ₁ Θ₂ U).connectedComponentMk ⟨v, hvU⟩
        refine Set.mem_iUnion.mpr ⟨e.symm c, ?_⟩
        change v ∈ innerGasSupportComponent n Θ₁ Θ₂ U (e (e.symm c))
        rw [e.apply_symm_apply]
        exact (mem_innerGasSupportComponent n Θ₁ Θ₂ U c v).mpr ⟨hvU, rfl⟩
      

/-- The connected quotient components of an inner SOS preimage carry its unique family of
one-step defects.  The retained monotonicity is inherited by deletion, and the quotient excess
adds over the components (Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem innerGas_supports_have_unique_quotient_defects
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) (hH : tetris 0 H.1 = φ)
    (S : SosInnerFiber n Θ₁ Θ₂ M H) :
    let Q := innerQuotientCarrier n Θ₁ Θ₂
    let h := innerReferenceHeight n Θ₁ Θ₂ M H
    let x := innerGasCoordinateSwap_embedding n Θ₁ Θ₂ M φ H hH S
    ∃ k : ℕ, ∃ D : Fin k → Set (TransverseQuotientSites Q),
      (∀ i, (D i).Nonempty) ∧
      (∀ i, ((quotientSupportGraph Q).induce (D i)).Connected) ∧
      QuotientPairwiseSeparatedSupports Q D ∧
      (⋃ i, D i) = quotientFiberDefectSupport Q h x.1 ∧
      ∃! I : Fin k → Cube → Bool,
        (∀ i, IsQuotientModification Q (I i) h (D i) ∧ AntitoneIn 1 (I i)) ∧
        combineQuotientPatches Q h D I = x.1 ∧
        quotientPreimageExcessOn Q x.1 (⋃ i, D i) =
          ∑ i, quotientPreimageExcessOn Q (I i) (D i) := by
  classical
  let Q := innerQuotientCarrier n Θ₁ Θ₂
  let h := innerReferenceHeight n Θ₁ Θ₂ M H
  let x := innerGasCoordinateSwap_embedding n Θ₁ Θ₂ M φ H hH S
  obtain ⟨k, D, hnonempty, hconnected, hsep, hunion⟩ :=
    innerGas_support_component_decomposition n Θ₁ Θ₂ M φ H hH S
  have hbase : AntitoneIn 1 (sosSpin h.1) := by
    have hgraph : innerGasCoordinateSwap H.1 = sosSpin h.1 := by
      rw [innerH_coordinateSwap_eq_graph n Θ₁ Θ₂ M H]
      rfl
    rw [← hgraph]
    intro c
    rcases c with ⟨x₁, x₂, x₃⟩
    change H.1 (x₁, x₃, x₂ + 1) ≤ H.1 (x₁, x₃, x₂)
    have hHgraph := H.2.2.1 (x₁, x₃)
    rw [hHgraph x₂, hHgraph (x₂ + 1)]
    by_cases hz : x₂ < TiltedIsing.columnHeight H.1 (x₁, x₃)
    · simp [hz]
    · have hz' : ¬ x₂ + 1 < TiltedIsing.columnHeight H.1 (x₁, x₃) := by omega
      simp [hz, hz']
  have hmod : IsQuotientModification Q x.1 h (⋃ i, D i) := by
    refine ⟨x.1.2.1, x.1.2.2.1, x.1.2.2.2, ?_⟩
    have hfinset : (quotientFiberDefectSupportFinset Q h x.1 : Set
        (TransverseQuotientSites Q)) = quotientFiberDefectSupport Q h x.1 := by
      simp [quotientFiberDefectSupportFinset]
    rw [hunion]
    rw [← hfinset]
    exact quotientFiberDefectSupport_lift Q h x.1
  have hfactor := quotientOneStep_injectivity_node Q h D hconnected hsep
  have hfactorMono := hfactor.1 1 hbase
  obtain ⟨I, hI, hIunique⟩ := hfactorMono.2 x.1.1 hmod x.2
  have hinsert := hfactorMono.1 I (fun i => (hI.1 i))
  have hExcess : quotientPreimageExcessOn Q x.1.1 (⋃ i, D i) =
      ∑ i, quotientPreimageExcessOn Q (I i) (D i) := by
    have hadd := hinsert.2.2
    rw [hI.2] at hadd
    exact hadd
  refine ⟨k, D, hnonempty, hconnected, hsep, hunion, I, ?_, ?_⟩
  · exact ⟨hI.1, hI.2, hExcess⟩
  · intro J hJ
    apply hIunique J
    exact ⟨hJ.1, hJ.2.1⟩

/-- The quotient one-step states representing the actual finite-volume inner SOS fiber. The
coordinate swap is reversed here: its inverse must satisfy the original tilted-torus cutoff
(Lemma 3.15 [`lem:sos-inner-gas`]). -/
abbrev InnerGasRestrictedQuotientFiber (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :=
  {q : {τ : QuotientOneStepFiber (innerQuotientCarrier n Θ₁ Θ₂)
      (innerReferenceHeight n Θ₁ Θ₂ M H) // AntitoneIn 1 τ.1} //
    innerGasCoordinateSwap q.1.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}

/-- After restricting to the physical finite-volume carrier, coordinate swapping identifies
the inner SOS fiber exactly with the quotient one-step states that retain its transverse
monotonicity (the proof of Lemma 3.15 [`lem:sos-inner-gas`]). -/
noncomputable def innerGasCoordinateSwap_equiv
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) (hH : tetris 0 H.1 = φ) :
    SosInnerFiber n Θ₁ Θ₂ M H ≃ InnerGasRestrictedQuotientFiber n Θ₁ Θ₂ M H where
  toFun S :=
    ⟨innerGasCoordinateSwap_embedding n Θ₁ Θ₂ M φ H hH S,
      by
        change innerGasCoordinateSwap (innerGasCoordinateSwap S.1.1) ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
        change S.1.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
        exact S.1.2.1⟩
  invFun q := by
    let τ : QuotientOneStepFiber (innerQuotientCarrier n Θ₁ Θ₂)
        (innerReferenceHeight n Θ₁ Θ₂ M H) := q.1.1
    let σ : Cube → Bool := innerGasCoordinateSwap τ.1
    have hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := q.2
    have hanti : AntitoneIn 2 σ := by
      intro c
      rcases c with ⟨x, y, z⟩
      change σ (x, y, z + 1) ≤ σ (x, y, z)
      have h := q.1.2 (x, z, y)
      change τ.1 (x, z + 1, y) ≤ τ.1 (x, z, y) at h
      simpa [σ, innerGasCoordinateSwap, innerGasCubeSwap] using h
    have hends : HasFiberEnds 1 σ :=
      hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ 1
    have hcharge (x : Square) :
        charge (fiber 1 σ (x.1, 0, x.2)) =
          charge (fiber 1 H.1 (x.1, 0, x.2)) := by
      have hτ := τ.2.2.2 x
      have hfiber : fiber 1 σ (x.1, 0, x.2) = column τ.1 x := by
        funext k
        rfl
      change charge (column τ.1 x) = charge (fiber 1 H.1 (x.1, 0, x.2)) at hτ
      rw [hfiber]
      exact hτ
    have himage : tetris 1 σ = H.1 := by
      funext c
      rcases c with ⟨x, y, z⟩
      rw [tetris_apply 1 σ hends (x, y, z)]
      have hfiber : fiber 1 σ (x, y, z) = fiber 1 σ (x, 0, z) := by
        funext k
        rfl
      calc
        decide (cubeCoord (x, y, z) 1 < charge (fiber 1 σ (x, y, z))) =
            decide (y < charge (fiber 1 σ (x, 0, z))) := by
              rw [hfiber]
              rfl
        _ = decide (y < charge (fiber 1 H.1 (x, 0, z))) := by
          exact congrArg (fun a : ℤ => decide (y < a)) (hcharge (x, z))
        _ = H.1 (x, y, z) :=
          (innerColumnMagnetization_graph n Θ₁ Θ₂ M H.1 H.2.2 H.2.1 x y z).symm
    refine ⟨⟨σ, ⟨hσ, hanti⟩⟩, himage⟩
  left_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    funext c
    simp [innerGasCoordinateSwap_embedding, innerGasCoordinateSwap_toQuotientOneStepFiber,
      innerGasCoordinateSwap, innerGasCubeSwap]
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext c
    simp [innerGasCoordinateSwap_embedding, innerGasCoordinateSwap_toQuotientOneStepFiber,
      innerGasCoordinateSwap, innerGasCubeSwap]

end TiltedIsing.Impl.Sos

end
