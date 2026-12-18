-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteMarkedStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationLimits

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Bilinear
import Mathlib.Tactic

/-! # Production scalar, local bilinear and unit-column series -/

public section

open Filter Topology
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

variable {D : KernelChart}

private theorem chronologicalMass_le_of_sectorMass
    (X Y : Item5PrimitivePrefix D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (o : Item5Observation) (c : Fin 3)
    (F : Item5Cutoff) (κ b : ℝ) (hb : 0 < b)
    {m n : ℕ} (p : Fin (m + 1) → CoefficientRgEdge) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {cap : ENNReal} (hcap : cap < ⊤) :
    let s := infraredScale D.shell (j + 1)
    let mass := finiteMassKernel X Y F.1 F.2 hValid j c
    let E := expandChronological X Y F.1 F.2 hValid j o
    mass (List.ofFn p) n l x = (E.mass : ℂ) →
    jointSectorMass mass κ b s n m ≤ cap →
    E.mass ≤ cap.toReal /
      ((b ^ n / n.factorial) * s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder l *
        Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ p)))) := by
  intro s mass E he hmass
  let y := anchor (p 0)
  let Q (u : Pt) := {v : Fin (m + 1) → CoefficientRgEdge // anchor (v 0) = u}
  let e : Q y := ⟨p, rfl⟩
  let weight {u : Pt} (v : Q u) (a : Fin n → JetLeg) (z : Fin n → Pt) :=
    (b ^ n / n.factorial) * s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a *
      Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append z (anchor ∘ v.val)))
  let row {u : Pt} (v : Q u) (a : Fin n → JetLeg) (z : Fin n → Pt) :=
    ENNReal.ofReal (‖mass (List.ofFn v.val) n a z‖ *
      (b ^ n / n.factorial) * s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a *
      Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append z (anchor ∘ v.val))))
  have hrow : row e l x ≤ cap := by
    calc
      _ ≤ ∑' z, row e l z := ENNReal.le_tsum (f := row e l) x
      _ ≤ ∑' a, ∑' z, row e a z := ENNReal.le_tsum (f := fun a => ∑' z, row e a z) l
      _ ≤ ∑' v : Q y, ∑' a, ∑' z, row v a z :=
        ENNReal.le_tsum (f := fun v : Q y => ∑' a, ∑' z, row v a z) e
      _ ≤ jointSectorMass mass κ b s n m :=
        le_iSup (fun u => ∑' v : Q u, ∑' a, ∑' z, row v a z) y
      _ ≤ cap := hmass
  have hE : 0 ≤ E.mass := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hw : 0 < weight e l x := by dsimp only [weight]; positivity
  have hval : row e l x = ENNReal.ofReal (E.mass * weight e l x) := by
    unfold row e
    rw [he, Complex.norm_real, Real.norm_of_nonneg hE]
    simp only [weight, mul_assoc]
  rw [hval] at hrow
  have hle := ENNReal.toReal_mono hcap.ne hrow
  rw [ENNReal.toReal_ofReal (mul_nonneg hE hw.le)] at hle
  exact (le_div_iff₀ hw).mpr hle

/-- A finite scalar sector bound controls each original ordered scalar
query. The two one-sided limits then identify the signed chronological
series with the production connected scalar difference. -/
theorem hasSum_scalar_of_finiteMass_and_sideLimits
    (X Y : Item5PrimitivePrefix D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j m : ℕ) (p : Fin (m + 1) → CoefficientRgEdge)
    (κ b : ℝ) (hb : 0 < b) {cap : ENNReal} (hcap : cap < ⊤) :
    let s := infraredScale D.shell (j + 1)
    let o := Item5Observation.scalar (p 0, List.ofFn (p ∘ Fin.succ))
    (∀ F : Item5Cutoff, jointSectorMass (finiteMassKernel X Y F.1 F.2 hValid j 0)
      κ b s 0 m ≤ cap) →
    Tendsto (fun F : Item5Cutoff => finite X F.1 F.2 j o) Item5Cutoff.exhaustion
      (𝓝 (production X j o)) →
    Tendsto (fun F : Item5Cutoff => finite Y F.1 F.2 j o) Item5Cutoff.exhaustion
      (𝓝 (production Y j o)) →
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro s o hcapF hX hY A
  let l : Fin 0 → JetLeg := Fin.elim0
  let x : Fin 0 → Pt := Fin.elim0
  refine hasSum_chronological_of_sideLimits X Y hValid j o
    (C := cap.toReal / ((b ^ 0 / (0 : ℕ).factorial) * s ^ (-engineeringDimension 0 (m + 1)) *
      s ^ jetWordOrder l * Real.exp (κ * conditionalRGPositionTreeLength s
        (Fin.append x (anchor ∘ p))))) ?_ hX hY
  intro F
  let E := expandChronological X Y F.1 F.2 hValid j o
  have he : finiteMassKernel X Y F.1 F.2 hValid j 0 (List.ofFn p) 0 l x = (E.mass : ℂ) := by
    rw [List.ofFn_succ]
    rfl
  have hm := chronologicalMass_le_of_sectorMass X Y hValid j o 0 F κ b hb p l x hcap he (hcapF F)
  change (A.restrict F).mass ≤ _
  rw [restrict_addressChronological X Y hValid j o F]
  exact hm

/-- The singleton local sector contains the individual flavor entry at
its on-site black–white zero-jet query. The finite sector cap therefore
bounds the chronological address sum at that query. -/
theorem hasSum_bilinear_of_finiteMass_and_sideLimits
    (X Y : Item5PrimitivePrefix D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
    (κ b : ℝ) (hb : 0 < b) {cap : ENNReal} (hcap : cap < ⊤) :
    let s := infraredScale D.shell (j + 1)
    let o := Item5Observation.bilinear e v w
    (∀ F : Item5Cutoff, jointSectorMass (finiteMassKernel X Y F.1 F.2 hValid j 2)
      κ b s 2 0 ≤ cap) →
    Tendsto (fun F : Item5Cutoff => finite X F.1 F.2 j o) Item5Cutoff.exhaustion
      (𝓝 (production X j o)) →
    Tendsto (fun F : Item5Cutoff => finite Y F.1 F.2 j o) Item5Cutoff.exhaustion
      (𝓝 (production Y j o)) →
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro s o hcapF hX hY A
  let p : Fin (0 + 1) → CoefficientRgEdge := fun _ => e
  let l : Fin 2 → JetLeg := fun i =>
    ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i, JetMultiIndex.zero)
  let x : Fin 2 → Pt := fun _ => anchor e
  refine hasSum_chronological_of_sideLimits X Y hValid j o
    (C := cap.toReal / ((b ^ 2 / (2 : ℕ).factorial) * s ^ (-engineeringDimension 2 (0 + 1)) *
      s ^ jetWordOrder l * Real.exp (κ * conditionalRGPositionTreeLength s
        (Fin.append x (anchor ∘ p))))) ?_ hX hY
  intro F
  let E := expandChronological X Y F.1 F.2 hValid j o
  have he : finiteMassKernel X Y F.1 F.2 hValid j 2 (List.ofFn p) 2 l x = (E.mass : ℂ) := by
    rw [show List.ofFn p = [e] from List.ofFn_succ]
    change sourceLocal e (fun v w =>
      ((expandChronological X Y F.1 F.2 hValid j (.bilinear e v w)).mass : ℂ)) 2 l x = _
    simpa only [l, x, Pi.zero_apply, zero_add, ite_eq_left rfl, ite_true] using
      item5_sourceLocal_coefficient e (fun v w =>
        ((expandChronological X Y F.1 F.2 hValid j (.bilinear e v w)).mass : ℂ)) v w
        (0 : Fin 2 → Pt)
  have hm := chronologicalMass_le_of_sectorMass X Y hValid j o 2 F κ b hb p l x hcap he (hcapF F)
  change (A.restrict F).mass ≤ _
  rw [restrict_addressChronological X Y hValid j o F]
  exact hm

/-- The finite unit-column bound and the bilinear limits of the two
unit-inserted prefixes identify the signed series for that same column. -/
theorem hasSum_unit_of_finiteMass_and_bilinearLimits
    (X Y : Item5PrimitivePrefix D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j k : ℕ) (e : CoefficientRgEdge) (v w v' w' : Fin 2) {cap : ℝ} :
    let o := Item5Observation.unit k e v w v' w'
    let p := Item5Observation.bilinear e v' w'
    let U := X.withUnitSource k e v w
    let V := Y.withUnitSource k e v w
    (∀ F : Item5Cutoff, (expandChronological X Y F.1 F.2 hValid j o).mass ≤ cap) →
    Tendsto (fun F : Item5Cutoff => finite U F.1 F.2 j p) Item5Cutoff.exhaustion
      (𝓝 (production U j p)) →
    Tendsto (fun F : Item5Cutoff => finite V F.1 F.2 j p) Item5Cutoff.exhaustion
      (𝓝 (production V j p)) →
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro o p U V hC hX hY A
  refine hasSum_chronological_of_sideLimits X Y hValid j o (C := cap) ?_ hX hY
  intro F
  change (A.restrict F).mass ≤ cap
  rw [restrict_addressChronological X Y hValid j o F]
  exact hC F

end TiltedIsing.Impl.RG.Packet3.Item5Observation
