-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum

import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
import Mathlib.Tactic

/-! # The inherited parent Wick channel of the connected scalar -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

private theorem norm_integratedChild_eq_bbf {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (k : Fin (r + 1)) :
    ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h t C C' (.inl k)‖ =
        ‖renormalizedVertexBBFChannel a C h.1.val h.2.val‖ := by
  simp only [item5WickMarkCovarianceFactor]
  rw [integral_const_mul, ← jetKernelOneStep_history_covariance_prod]
  let I := ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C t h.2.val).det
  let F := contractionCovarianceProduct C h.2.val * I
  let sign := a.wickSign * (contractionHistorySign h.2.val : ℂ)
  let ext := (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
    (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
  change ‖F‖ = ‖(sign * contractionCovarianceProduct C h.2.val * I) * ext‖
  have hsign : ‖sign * ext‖ = 1 := norm_sourceRGWickHistorySign a h
  rw [show (sign * contractionCovarianceProduct C h.2.val * I) * ext = (sign * ext) * F by
    unfold F
    ac_rfl, norm_mul (sign * ext) F, hsign, one_mul]

/-- At a fixed complete relative vacuum label, integrate the inherited
Wick parent over every free child pivot. The original ordered scalar
normalizer and both types of shell weight remain explicit. -/
theorem parentMass_inherited_tsum_le_of_shell {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    {κ c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (u : Pt) :
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let q := vacuumPairs d
    let s := infraredScale D.shell j
    let L := parentOrientations X j d owner z c
    let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
    let B (i : Fin q) := Fin.castAdd _ (Fin.castAdd q i)
    let W (i : Fin q) := Fin.castAdd _ (Fin.natAdd q i)
    (D.loc = .sine ∧ 0 < j ∨ ∀ i, L i = none) →
    (∑' x : P, parentMass X Y j d u ⟨owner, ⟨h, c, .inl k⟩, z, x⟩ κ) ≤
      ‖parentNormalizer d owner‖ₑ *
        ENNReal.ofReal ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
          ((∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))) *
            ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i)))) := by
  intro P q s L α B W hor
  have haxes : D.loc = .sine ∧ 0 < j ∨
      (∀ i : Fin q, (wickSineAxis L ∘ B) i = none) ∧
      (∀ i : Fin q, (wickSineAxis L ∘ W) i = none) :=
    hor.imp_right fun hn => ⟨fun i => by simp only [Function.comp_apply, wickSineAxis, hn, Option.bind_none],
      fun i => by simp only [Function.comp_apply, wickSineAxis, hn, Option.bind_none]⟩
  have hsum := item5_rootedCenteredChannel_sum_le_of_shell j (X.paired j) hκ hΓ hM hg
    d.family h (owner 0) d.vacuumPivot (fun i => (z i).1)
    (wickSineAxis L ∘ B) (wickSineAxis L ∘ W) (α ∘ B) (α ∘ W) haxes
  let pos (x : P) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt)
    d.family (owner 0) d.vacuumPivot).symm (fun i => (z i).1, x)).val
  let Cov (g : JetKernelOneStepPairingData D.p) (x : P) : Matrix (Fin q) (Fin q) ℂ :=
    fun i k => sineWickCovariance g.value (wickSineAxis L (B i)) (wickSineAxis L (W k))
      (α (B i), (pos x (B i)).2) (α (W k), (pos x (W k)).2)
  let price (x : P) := ∏ i, Real.exp (κ * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val (Prod.snd ∘ pos x) i).1 (wickLineSites h.2.val (Prod.snd ∘ pos x) i).2)
  let row (x : P) := ‖renormalizedVertexBBFChannel d.family (Cov (X.paired j) x)
    h.1.val h.2.val‖ * price x
  have hpoint (x : P) :
      parentMass X Y j d u ⟨owner, ⟨h, c, .inl k⟩, z, x⟩ κ =
        ‖parentNormalizer d owner‖ₑ * ENNReal.ofReal (row x) := by
    have he := parentMass_eq_integrated X Y j d u ⟨owner, ⟨h, c, .inl k⟩, z, x⟩ κ
    change _ = ‖parentNormalizer d owner‖ₑ * ENNReal.ofReal
      (‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor d.family h t (Cov (X.paired j) x)
          (Cov (Y.paired j) x) (.inl k)‖ * price x) at he
    rw [norm_integratedChild_eq_bbf] at he
    exact he
  change Summable row ∧ _ at hsum
  have hnonneg (x : P) : 0 ≤ row x :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  simp_rw [hpoint, ENNReal.tsum_mul_left]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.1]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hsum.2) _

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
