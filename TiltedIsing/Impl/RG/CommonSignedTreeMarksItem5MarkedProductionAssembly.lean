-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Contract
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffLimit

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ScalarBilinearHasSum
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RemainderMarkedHasSum

/-! # Assemble production sums from the finite marked comparison -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5PrescribedExpansion

variable {D : KernelChart}

/-- With no segments selected and all tags accepted, the weighted
chronological mass is the mass of the original finite expansion. -/
private theorem markedMass_emptyPath_eq (X Y : Item5PrescribedExpansion D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1)) (j : ℕ) (o : Item5Observation)
    (F : Item5Cutoff) (τ : ℝ) :
    (Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o).markedMass
        D F τ (fun _ => True) (fun _ => ∅) =
      (Item5Observation.expandChronological X.toPrimitive Y.toPrimitive F.1 F.2 hValid j o).mass := by
  let A := Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o
  have hmass : (A.restrict F).mass = _ := congrArg Item5FiniteExpansion.mass
    (Item5Observation.restrict_addressChronological X.toPrimitive Y.toPrimitive hValid j o F)
  refine Eq.trans ?_ hmass
  simp only [Item5AddressFamily.markedMass, A, Finset.filter_true, Finset.sum_empty,
    mul_zero, Real.exp_zero, mul_one]
  rfl

/-- The weighted contract yields its unsigned finite sector bounds
by choosing the empty connecting path and the full marked family.
Every sector still uses the original chronological expansion. -/
theorem finiteMarkedBounds_of_weighted (X Y : Item5PrescribedExpansion D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (κ κWide b bWide τ C η : ℝ) (m j : ℕ) (aIn : ℝ) (a : ℕ → ℝ)
    (h : X.WeightedMarkedBounds Y κ κWide b bWide τ C η m j aIn a) :
    X.FiniteMarkedBounds Y hValid κ b C η m j aIn a := by
  intro F P
  have hF := (h ⟨F, P⟩ (fun _ _ => ∅)).1
  unfold WeightedMarkedBoundsAt at hF
  dsimp only at hF
  simp only [markedMass_emptyPath_eq X Y hValid j _ ⟨F, P⟩ τ, one_mul] at hF
  exact hF

/-- Once the finite marked bounds and the one-sided production limits
hold on the same exhaustion, all four signed comparisons in item 5
use the original supported chronological occurrences. -/
theorem markedHasSum_of_finiteMarkedBounds_and_limits
    (X Y : Item5PrescribedExpansion D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (κ b C η : ℝ) (m j : ℕ) (aIn : ℝ) (a : ℕ → ℝ) (hb : 0 < b)
    (hfinite : X.FiniteMarkedBounds Y hValid κ b C η (m + 1) j aIn a)
    (hlimit : ∀ o : Item5Observation, o.atOrder (m + 1) j →
      ∀ B ∈ ({X.toPrimitive, Y.toPrimitive} : Set (Item5PrimitivePrefix D)),
        Tendsto (fun F : Item5Cutoff => Item5Observation.finite B F.1 F.2 j o)
          Item5Cutoff.exhaustion (𝓝 (Item5Observation.production B j o))) :
    X.MarkedHasSum Y (m + 1) j := by
  intro o ho
  let cap := ENNReal.ofReal (C * (2 : ℝ) ^ ((↑(m + 1) : ℝ) * η * (j : ℝ)) *
    activities j (1 / 4) aIn a)
  have hcap : cap < ⊤ := ENNReal.ofReal_lt_top
  have hX := hlimit o ho X.toPrimitive (Set.mem_insert _ _)
  have hY := hlimit o ho Y.toPrimitive (Set.mem_insert_of_mem _ rfl)
  cases o with
  | scalar e =>
    obtain ⟨e, es⟩ := e
    have he : es.length = m := Nat.add_right_cancel ho
    subst m
    let p : Fin (es.length + 1) → CoefficientRgEdge := Fin.cons e es.get
    have hp : (p 0, List.ofFn (p ∘ Fin.succ)) = (e, es) := by simp [p, Function.comp_def]
    rw [← hp] at hX hY ⊢
    exact Item5Observation.hasSum_scalar_of_finiteMass_and_sideLimits X.toPrimitive Y.toPrimitive
      hValid j es.length p κ b hb hcap (fun F => (hfinite F.1 F.2).1) hX hY
  | remainder e n l x =>
    obtain ⟨e, es⟩ := e
    have he : es.length = m := Nat.add_right_cancel ho
    subst m
    let p : Fin (es.length + 1) → CoefficientRgEdge := Fin.cons e es.get
    have hp : (p 0, List.ofFn (p ∘ Fin.succ)) = (e, es) := by simp [p, Function.comp_def]
    rw [← hp] at hX hY ⊢
    exact Item5Observation.hasSum_remainder_of_finiteMass_and_limits X.toPrimitive Y.toPrimitive
      hValid j es.length n p l x κ b hb hcap (fun F => (hfinite F.1 F.2).2.1) (hY.sub hX)
  | bilinear e v w =>
    have hm : m = 0 := Nat.add_right_cancel ho
    subst m
    exact Item5Observation.hasSum_bilinear_of_finiteMass_and_sideLimits X.toPrimitive Y.toPrimitive
      hValid j e v w κ b hb hcap (fun F => (hfinite F.1 F.2).2.2.1) hX hY
  | unit k e v w v' w' =>
    have h : m + 1 = 1 ∧ k ≤ j := ho
    exact Item5Observation.hasSum_unit_of_finiteMass_and_bilinearLimits
      X.toPrimitive Y.toPrimitive hValid j k e v w v' w'
      (fun F => (hfinite F.1 F.2).2.2.2 h.1 k h.2 e v w v' w') hX hY

end Item5PrescribedExpansion

end TiltedIsing.Impl.RG.Packet3
