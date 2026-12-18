-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteMarkedStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffLimit

import Mathlib.Tactic

/-! # Recover the signed production remainder series from its finite mass -/

public section

open Filter Topology
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

/-- The all-degree finite absolute estimate bounds the chronological
mass at each fixed retained query. The addresses use the original
ordered word, and the positive degree, jet and spatial weights give a
finite coefficientwise cap on the common cutoff. -/
theorem hasSum_remainder_of_finiteMass_and_limits
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j m n : ℕ) (p : Fin (m + 1) → CoefficientRgEdge) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (κ b : ℝ) (hb : 0 < b) {cap : ENNReal} (hcap : cap < ⊤) :
    let s := infraredScale D.shell (j + 1)
    let o := Item5Observation.remainder (p 0, List.ofFn (p ∘ Fin.succ)) n l x
    (∀ F : Item5Cutoff, (∑' k, jointSectorMass
      (finiteMassKernel X Y F.1 F.2 hValid j 1) κ b s k m) ≤ cap) →
    Tendsto (fun F : Item5Cutoff => finite Y F.1 F.2 j o - finite X F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (production Y j o - production X j o)) →
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro s o hfinite hlim A
  let weight := (b ^ n / (n.factorial : ℝ)) * s ^ (-engineeringDimension n (m + 1)) *
    s ^ jetWordOrder l * Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ p)))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hw : 0 < weight := by dsimp only [weight]; positivity
  refine hasSum_chronological_of_finiteLimit X Y hValid j o (C := cap.toReal / weight) ?_ hlim
  intro F
  let E := expandChronological X Y F.1 F.2 hValid j o
  let mass := finiteMassKernel X Y F.1 F.2 hValid j 1
  let y := anchor (p 0)
  let Q (u : Pt) := {v : Fin (m + 1) → CoefficientRgEdge // anchor (v 0) = u}
  let e : Q y := ⟨p, rfl⟩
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
      _ ≤ ∑' k, jointSectorMass mass κ b s k m :=
        ENNReal.le_tsum (f := fun k => jointSectorMass mass κ b s k m) n
      _ ≤ cap := hfinite F
  have hEval : mass (List.ofFn p) n l x = (E.mass : ℂ) := by
    calc
      _ = mass (p 0 :: List.ofFn (p ∘ Fin.succ)) n l x :=
        congrArg (fun e => mass e n l x) (show List.ofFn p = p 0 :: List.ofFn (p ∘ Fin.succ) from List.ofFn_succ)
      _ = _ := rfl
  have hM : 0 ≤ E.mass := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have he : row e l x = ENNReal.ofReal (E.mass * weight) := by
    unfold row e
    rw [hEval, Complex.norm_real, Real.norm_of_nonneg hM]
    simp only [weight, mul_assoc]
  have hm := ENNReal.toReal_mono hcap.ne (he.ge.trans hrow)
  rw [ENNReal.toReal_ofReal (mul_nonneg hM hw.le)] at hm
  have hA : (A.restrict F).mass = E.mass :=
    congrArg Item5FiniteExpansion.mass (restrict_addressChronological X Y hValid j o F)
  change (A.restrict F).mass ≤ cap.toReal / weight
  rw [hA]
  exact (le_div_iff₀ hw).mpr hm

end TiltedIsing.Impl.RG.Packet3.Item5Observation
