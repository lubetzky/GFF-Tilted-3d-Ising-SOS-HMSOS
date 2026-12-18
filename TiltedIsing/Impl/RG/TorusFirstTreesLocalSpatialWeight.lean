-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkLocalPieces
public import TiltedIsing.Impl.RG.TorusFirstTreesQuotientGeometry
public import TiltedIsing.Impl.RG.DefsGeometry
import Mathlib.Tactic

/-! # Local equality of torus and planar spatial weights -/

public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

private def complexPosition (x : ℤ × ℤ) : ℂ := ⟨x.1,x.2⟩

private theorem complexPosition_norm (x : ℤ × ℤ) :
    ‖complexPosition x‖ = momentumNorm (x.1,x.2) := by
  simp [complexPosition,Complex.norm_def,Complex.normSq_apply,momentumNorm,pow_two]

/-- Once a nonzero period is longer than twice the fixed displacement,
that displacement already realizes the quotient distance. -/
theorem torusFirstTrees_eventually_distance_eq (T : FirstStepTorusFamily) (x : ℤ × ℤ) :
    ∀ᶠ n : ℕ in atTop, infraredTorusDistance (T.lattice n)
      (↑x : (ℤ × ℤ) ⧸ T.lattice n) = momentumNorm (x.1,x.2) := by
  obtain ⟨N,hN⟩ := T.periodsEscape (2*momentumNorm (x.1,x.2)+1)
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨y,hy,hd⟩ := infraredTorusDistance_attained (T.lattice n) (↑x)
  have hle := infraredTorusDistance_le_lift (T.lattice n) x
  rw [hd] at hle
  rw [hd]
  by_contra hne
  let γ : T.lattice n := ⟨y-x,QuotientAddGroup.eq_iff_sub_mem.mp hy⟩
  have hγ : γ ≠ 0 := by
    intro h0
    have hv : y-x = 0 := congrArg Subtype.val h0
    exact hne (by rw [sub_eq_zero.mp hv])
  have hf : complexPosition (y-x) = complexPosition y-complexPosition x := by
    apply Complex.ext <;> simp [complexPosition]
  have ht := norm_sub_le (complexPosition y) (complexPosition x)
  rw [← hf,complexPosition_norm,complexPosition_norm,complexPosition_norm] at ht
  have hp := hN n hn γ hγ
  change 2*momentumNorm (x.1,x.2)+1 ≤ momentumNorm ((y-x).1,(y-x).2) at hp
  linarith

/-- The planar and quotient tree weights agree on every fixed finite
output chart for all sufficiently large periods. Tree minimization
retains the same finite occurrence labels. -/
theorem torusFirstTrees_eventually_chartTreeLength_eq (T : FirstStepTorusFamily)
    (S : Finset FieldOccurrence) :
    ∀ᶠ n : ℕ in atTop,
      torusFirstTreesQuotientTreeLength (T.lattice n)
        (fun x : FieldOccurrence => (↑x.2 : (ℤ × ℤ) ⧸ T.lattice n)) S =
      anchoredTreeLength S := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ∀ y ∈ S,
      torusFirstTreesQuotientEdgeCost (T.lattice n) (↑x.2) (↑y.2) =
        occurrenceEdgeCost x y :=
    S.eventually_all.mpr fun x _ => S.eventually_all.mpr fun y _ =>
      (torusFirstTrees_eventually_distance_eq T (x.2-y.2)).mono fun n h => by
        unfold torusFirstTreesQuotientEdgeCost occurrenceEdgeCost
        rw [← QuotientAddGroup.mk_sub,h]
        rfl
  filter_upwards [he] with n hn
  have hcost (G : SimpleGraph {x // x ∈ S}) :
      torusFirstTreesQuotientTreeCost (T.lattice n)
        (fun x : FieldOccurrence => (↑x.2 : (ℤ × ℤ) ⧸ T.lattice n)) S G =
      supportTreeCost S G := by
    unfold torusFirstTreesQuotientTreeCost supportTreeCost
    apply Finset.sum_congr rfl
    intro a _
    induction a using Sym2.inductionOn with
    | hf x y => exact hn x.val x.property y.val y.property
  unfold torusFirstTreesQuotientTreeLength anchoredTreeLength
  congr 1
  ext r
  simp only [Set.mem_setOf_eq,hcost]

end TiltedIsing.Impl.RG
