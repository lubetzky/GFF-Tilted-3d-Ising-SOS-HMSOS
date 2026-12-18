-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildLowForm
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketNormalization
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildProbe
import Mathlib.Tactic

/-! # Balanced packet transport for a prepared inherited tree -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The signed original child words paired on the incoming packets,
before any restriction to balanced labels. The same placement majorant
justifies the exterior, anchor and relative-placement sums. -/
theorem printedPreparedInheritedPointSum_eq_printedFibre {j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0) (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (τ : ShellTree j) (w z : ℝ)
    (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))) :
    let P := PrintedPreparedChildSector a j s w z (.inr τ) (2 * d + 1) × Position
    let leg (p : P) (i : Fin (2 * (d + 1))) :=
      branchPointLeg p.1.val (Fin.cast p.1.property.symm i)
    let g (π : Equiv.Perm (Fin (2 * (d + 1)))) (p : P) :=
      p.1.val.2.coefficient * ∏ i,
        preparedParentRestoredCellFieldTest D q p.2 i (planeFieldAt (leg p (π.symm i)))
    ((2 * (d + 1)).factorial : ℂ)⁻¹ *
      (∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) * ∑' p, g π p) =
      printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) d γ) := by
  classical
  intro P leg g
  let F (p : τ.Positions j) := (τ.words a j s 0 p).flatMap (prepareWord z)
  let φ := preparedParentCellProbe D q
  have hφ : φ.SummableFirst := preparedParentCellProbe_summableFirst D (by omega) q
  have hg (π : Equiv.Perm (Fin (2 * (d + 1)))) : Summable (g π) := by
    have H := (printedPreparedInheritedChild_ordered_hasSum D a j s hZ hD w z τ
      (2 * d + 1) q.color φ hφ π.symm).2
    exact H.summable.congr fun p => by
      simp only [g, φ, preparedParentCellPointTest_cellProbe, ite_true]
      rfl
  change ((2 * (d + 1)).factorial : ℂ)⁻¹ * _ = ((2 * (d + 1)).factorial : ℂ)⁻¹ * _
  congr 1
  let I (p : τ.Positions j) := {v : TreeWordPointIndex (F p) // ((F p).get v.1).1 = d}
  let Q := Σ p : τ.Positions j × Position, I p.1
  let e : Q ≃ P :=
    { toFun := fun ⟨⟨p, t⟩, v⟩ => (⟨⟨p, v.val⟩, by
        change 2 * (((F p).get v.val.1).1 + 1) = (2 * d + 1) + 1
        rw [v.property]
        rfl⟩, t)
      invFun := fun ⟨⟨⟨p, v⟩, h⟩, t⟩ => ⟨(p, t), ⟨v, by
        change 2 * (((F p).get v.1).1 + 1) = (2 * d + 1) + 1 at h
        change ((F p).get v.1).1 = d
        omega⟩⟩
      left_inv := by rintro ⟨⟨p, t⟩, v⟩; rfl
      right_inv := by rintro ⟨⟨⟨p, v⟩, h⟩, t⟩; rfl }
  let f (π : Equiv.Perm (Fin (2 * (d + 1)))) (p : Q) := (Equiv.Perm.sign π : ℂ) * g π (e p)
  have hf (π) : Summable (f π) := ((hg π).comp_injective e.injective).mul_left _
  have hm : Summable fun p => TreeWords.symbolMass (F p) d :=
    ((τ.preparedPointMass_summable a j s hZ hD z 0).mul_left
      ((2 * (d + 1)).factorial : ℝ)).of_nonneg_of_le
      (fun p => TreeWords.symbolMass_nonneg (F p) d) fun p =>
        pointMass_mul_factorial_ge_symbolMass (F p) d
  let G (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions j × Position) :=
    TreeWords.anchorTest (F p.1) (preparedParentChargeProbe q γ) p.2
  have hG (γ) : Summable (G γ) :=
    (TreeWords.summable_joint_anchorTest_of_symbolMass F (preparedParentChargeProbe q γ) hm).of_norm
  have hrow (p : τ.Positions j × Position) : (∑ π, ∑ v : I p.1, f π ⟨p, v⟩) = ∑ γ, G γ p := by
    rw [TreeWords.anchorTest_chargeSum_eq_pointSector D (F p.1) (by omega : 1 ≤ j + 1) q p.2]
    exact Finset.sum_congr rfl fun π _ => by rw [Finset.mul_sum]; rfl
  calc
    _ = ∑ π, ∑' p : Q, f π p := by
      apply Finset.sum_congr rfl
      intro π _
      rw [← e.tsum_eq (g π), ← tsum_mul_left]
    _ = ∑' p : τ.Positions j × Position, ∑ γ, G γ p := by
      have hπ (π) : (∑' p : Q, f π p) = ∑' p : τ.Positions j × Position,
          ∑ v : I p.1, f π ⟨p, v⟩ :=
        (hf π).tsum_sigma.trans (tsum_congr fun _ => tsum_fintype _)
      have hπs (π) : Summable (fun p : τ.Positions j × Position =>
          ∑ v : I p.1, f π ⟨p, v⟩) :=
        (hf π).sigma.congr (fun _ => tsum_fintype _)
      simp_rw [hπ]
      rw [← Summable.tsum_finsetSum (fun π _ => hπs π)]
      exact tsum_congr hrow
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun γ _ => hG γ)]
      apply Finset.sum_congr rfl
      intro γ _
      rw [(hG γ).tsum_prod]
      exact tsum_congr fun p =>
        (TreeWords.hasSum_anchorTest (F p) (preparedParentChargeProbe q γ)).tsum_eq

/-- The sampled inherited tree agrees with the signed printed placement
sum on every balanced packet. The proof uses the fixed-tree placement
majorant and keeps the outgoing external factorial. -/
theorem printedPreparedSampledInherited_lowForm_eq_printedFibre_onIncomingProbe_of_balanced {j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0) (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (τ : ShellTree j) (w z : ℝ)
    (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))) (hq : InfraredBalancedLabels q.color) :
    (printedPreparedSampledChildKernel D a j s w z (.inr τ)).lowForm (2 * d)
      (preparedParentCellProbe D q) =
      printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) d γ) := by
  classical
  rw [printedPreparedSampledChildKernel_lowForm_cellProbe_inherited D a j s hZ hD w z τ
    (2 * d) q, ite_eq_left hq]
  exact printedPreparedInheritedPointSum_eq_printedFibre D a s hZ hD τ w z d q

/-- The sampled inherited tree agrees with the signed printed placement
sum on every balanced packet. The proof uses the fixed-tree placement
majorant and keeps the outgoing external factorial. -/
theorem printedPreparedSampledInherited_lowForm_eq_printedFibre_of_balanced {j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (τ : ShellTree (j + 1)) (w z : ℝ)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) (hq : InfraredBalancedLabels q.color) :
    (printedPreparedSampledChildKernel D a (j + 1) s w z (.inr τ)).lowForm (2 * d)
      (preparedParentCellProbe D q) =
      printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions (j + 1), torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a (j + 1) s 0 p).flatMap (prepareWord z)) d γ) := by
  exact printedPreparedSampledInherited_lowForm_eq_printedFibre_onIncomingProbe_of_balanced
    D a s hZ hD τ w z d q hq

end TiltedIsing.Impl.Reference.GMT17Printed
