-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ClusterExpansionInterface
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationRootedAnchoring
import TiltedIsing.Impl.Ising.RestrictedGasTransport
import Mathlib.Tactic

/-!
# Countable polymer cluster expansion from finite estimates

Finite partial sums of the rooted series are bounded by restricting to the polymers that occur
in those tuples together with the root. The resulting rooted estimates give joint and
degree-grouped absolute summability. Restriction to a finite subtype also transports the
finite-volume exponential identity.
-/

public section

noncomputable section

namespace TiltedIsing.Impl.ClusterExpansion

open RGExternalDraft
open scoped BigOperators

/-- Multiplication by the tuple size changes the normalization from `(n + 1)!` to `n!`. -/
private theorem tupleSize_mul_clusterSummandAbs {P : Type} (I : PolymerRel P)
    (w : P → ℂ) (p : Σ n, Fin (n + 1) → P) :
    ((p.1 : ℝ) + 1) * clusterSummandAbs I w p =
      ‖w (p.2 0)‖ * rootedSummand I w (p.2 0) p := by
  classical
  obtain ⟨n, x⟩ := p
  simp [clusterSummandAbs, rootedSummand, Nat.factorial_succ, Fin.prod_univ_succ]
  field_simp

/-- Sum the rooted estimates against the absolute activity of each root. -/
private theorem summable_clusterSummandAbs_of_rootedClusterBound {P : Type}
    (I : PolymerRel P) (w : P → ℂ) (a : P → ℝ)
    (hw : Summable (fun r => ‖w r‖ * Real.exp (a r))) (hr : rootedClusterBound I w a) :
    Summable (clusterSummandAbs I w) := by
  classical
  let c := clusterSummandAbs I w
  let f := rootedSummand I w
  have hc (p) : 0 ≤ c p := by
    dsimp [c, clusterSummandAbs]
    positivity
  have hf (r p) : 0 ≤ f r p := by
    dsimp [f, rootedSummand]
    split_ifs <;> positivity
  refine summable_of_sum_le (c := ∑' r, ‖w r‖ * Real.exp (a r)) hc ?_
  intro s
  let t := s.image fun p => p.2 0
  calc
    ∑ p ∈ s, c p ≤ ∑ p ∈ s, ∑ r ∈ t, ‖w r‖ * f r p := by
      refine Finset.sum_le_sum fun p hp => ?_
      calc
        c p ≤ ((p.1 : ℝ) + 1) * c p := by
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.1) (hc p)]
        _ = ‖w (p.2 0)‖ * f (p.2 0) p := tupleSize_mul_clusterSummandAbs I w p
        _ ≤ _ := Finset.single_le_sum (fun r _ => mul_nonneg (norm_nonneg _) (hf r p))
          (Finset.mem_image_of_mem (fun q : Σ n, Fin (n + 1) → P => q.2 0) hp)
    _ = ∑ r ∈ t, ‖w r‖ * ∑ p ∈ s, f r p := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ r ∈ t, ‖w r‖ * Real.exp (a r) := by
      refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact ((hr r).1.sum_le_tsum s (fun p _ => hf r p)).trans (hr r).2
    _ ≤ _ := hw.sum_le_tsum t (fun r _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

/-- Restricting to a finite subset preserves the Kotecký–Preiss condition. -/
private theorem rootedKPCondition_subtype {P : Type} (I : PolymerRel P) (w : P → ℂ) (a : P → ℝ)
    (hw : Summable (fun r => ‖w r‖ * Real.exp (a r))) (hk : rootedKPCondition I w a)
    (s : Finset P) : rootedKPCondition (fun x y : s => I x y) (fun x => w x) (fun x => a x) := by
  classical
  intro r
  let f (x : P) := if I x r.val then ‖w x‖ * Real.exp (a x) else 0
  have h : Summable f := hw.indicator {x | I x r.val}
  have hpos (x : P) : 0 ≤ f x := by
    dsimp [f]
    split_ifs <;> positivity
  exact (Summable.tsum_subtype_le f (↑s : Set P) hpos h).trans (hk r.val)

/-- Bound each finite partial sum on the carrier of its tuples and root. -/
private theorem rootedClusterBound_of_finiteKoteckyPreiss (fin : FiniteKoteckyPreiss)
    {P : Type} (I : PolymerRel P) (w : P → ℂ) (a : P → ℝ)
    (hI : HardCore I) (ha : ∀ x, 0 < a x) (hw : Summable (fun r => ‖w r‖ * Real.exp (a r)))
    (hk : rootedKPCondition I w a) : rootedClusterBound I w a := by
  classical
  intro r
  have pos {Q : Type} (i : PolymerRel Q) (v : Q → ℂ) (g : Q) (p) :
      0 ≤ rootedSummand i v g p := by
    dsimp [rootedSummand]
    split_ifs <;> positivity
  have h (F : Finset (Σ k : ℕ, Fin (k + 1) → P)) :
      ∑ p ∈ F, rootedSummand I w r p ≤ Real.exp (a r) := by
    let s : Finset P := insert r (F.biUnion fun X => Finset.univ.image X.2)
    let J : PolymerRel s := fun x y => I x y
    let v : s → ℂ := fun x => w x
    let r' : s := ⟨r, Finset.mem_insert_self ..⟩
    have hs := (fin s J v (fun x => a x) ⟨fun x => hI.1 x, fun x y => hI.2 x y⟩
      (fun x => ha x) (rootedKPCondition_subtype I w a hw hk s)).1 r'
    let liftF (X : {X // X ∈ F}) : Σ k : ℕ, Fin (k + 1) → s :=
      ⟨X.1.1, fun i => ⟨X.1.2 i, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨X.1, X.2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)⟩⟩
    let unlift (y : Σ k : ℕ, Fin (k + 1) → s) : Σ k : ℕ, Fin (k + 1) → P :=
      ⟨y.1, fun i => y.2 i⟩
    have inj : Function.Injective liftF := fun _ _ e => Subtype.ext (congrArg unlift e)
    have hv (X : {X // X ∈ F}) :
        rootedSummand I w r X.val = rootedSummand J v r' (liftF X) := by
      unfold rootedSummand
      dsimp only [liftF, r', v]
      split_ifs with h₁ h₂ h₃
      · rfl
      · exact (h₂ (Subtype.ext h₁)).elim
      · exact (h₁ (congrArg Subtype.val h₃)).elim
      · rfl
    calc
      _ = ∑ X ∈ F.attach, rootedSummand I w r X.val := (Finset.sum_attach F _).symm
      _ = ∑ X ∈ F.attach.image liftF, rootedSummand J v r' X := by
        rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
        exact Finset.sum_congr rfl (fun X _ => hv X)
      _ ≤ _ := (hs.1.sum_le_tsum _ (fun x _ => pos J v r' x)).trans hs.2
  exact ⟨summable_of_sum_le (pos I w r) h, Real.tsum_le_of_sum_le (pos I w r) h⟩

/-- The masked series equals the series over tuples in the finite subtype. -/
private theorem finiteClusterSeries_subtype {P : Type} (I : PolymerRel P)
    (w : P → ℂ) (s : Finset P) :
    finiteClusterSeries (fun x y : s => I x y) (fun x => w x) Finset.univ =
    finiteClusterSeries I w s := by
  classical
  apply tsum_congr
  intro n
  let g (y : Fin (n + 1) → s) : Fin (n + 1) → P := fun i => y i
  let f (y : Fin (n + 1) → P) := finiteClusterSummand I w s ⟨n, y⟩
  have inj : Function.Injective g := fun x y e => funext fun i => Subtype.ext (congrFun e i)
  have hs : Function.support f ⊆ Set.range g := by
    intro y hy
    by_cases h : ∀ i, y i ∈ s
    · exact ⟨fun i => ⟨y i, h i⟩, rfl⟩
    · exact (hy (by simp [f, finiteClusterSummand, h])).elim
  rw [finiteClusterTerm, finiteClusterTerm, ← inj.tsum_eq (f := f) hs]
  apply tsum_congr
  intro y
  simp [f, g, finiteClusterSummand]
  have hU : ursellCoefficient (fun x z : s => I x z) y =
      ursellCoefficient I (fun i => (y i : P)) :=
    Ising.ursellCoefficient_comp I (Subtype.val : s → P) y
  simp only [clusterSummand, hU]

/-- The partition sum over the finite subtype reindexes along the subtype inclusion. -/
private theorem finitePolymerPartition_subtype {P : Type} (I : PolymerRel P)
    (w : P → ℂ) (s : Finset P) :
    finitePolymerPartition (fun x y : s => I x y) (fun x => w x) Finset.univ =
    finitePolymerPartition I w s := by
  classical
  let e : s ↪ P := Function.Embedding.subtype _
  have hs : Finset.univ.image e = s := by
    ext
    simp [e]
  have hi : Function.Injective (Finset.image e) := Finset.image_injective e.injective
  have hpow : s.powerset = (Finset.univ : Finset s).powerset.image (Finset.image e) :=
    (congrArg Finset.powerset hs.symm).trans
      (Finset.powerset_image (s := (Finset.univ : Finset s)) (f := ⇑e))
  unfold finitePolymerPartition
  rw [hpow, Finset.sum_image (fun _ _ _ _ h => hi h)]
  apply Finset.sum_congr rfl
  intro t _
  have hc : compatibleFamily I (t.image e) ↔ compatibleFamily (fun x y : s => I x y) t := by
    simp [compatibleFamily, e]
  rw [hc, Finset.prod_image (fun _ _ _ _ h => e.injective h)]
  rfl

/-- The finite Kotecký–Preiss bound and exponential identity imply the sealed
countable convergence input (Friedli–Velenik, Theorem 5.4 and Remark 5.5). -/
theorem rootedPolymerConvergenceInput_of_finiteKoteckyPreiss (fin : FiniteKoteckyPreiss) :
    RootedPolymerConvergenceInput := by
  classical
  intro P _ I w a hre hsy ha hw hk
  have hr := rootedClusterBound_of_finiteKoteckyPreiss fin I w a ⟨hre, hsy⟩ ha hw hk
  have hg := summable_clusterSummandAbs_of_rootedClusterBound I w a hw hr
  have hn (p) : 0 ≤ clusterSummandAbs I w p := by
    dsimp [clusterSummandAbs]
    positivity
  have grouped := ((summable_sigma_of_nonneg hn).mp hg).2
  refine ⟨hg, grouped, ?_, hr⟩
  intro s
  let f := finiteClusterSummand I w s
  have hnorm (p) : ‖f p‖ ≤ clusterSummandAbs I w p := by
    dsimp [f, finiteClusterSummand]
    split_ifs
    · exact (Ising.clusterSummandAbs_eq_norm I w p).ge
    · simpa using hn p
  have hsum : Summable (fun p => ‖f p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hg
  have hσ := (summable_sigma_of_nonneg (fun p => norm_nonneg (f p))).mp hsum
  refine ⟨hg.of_norm_bounded hnorm, Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_tsum_le_tsum_norm (hσ.1 n)) hσ.2, ?_⟩
  rw [← finiteClusterSeries_subtype I w s, ← finitePolymerPartition_subtype I w s]
  exact (fin s _ _ (fun x => a x) ⟨fun x => hre x, fun x y => hsy x y⟩
    (fun x => ha x) (rootedKPCondition_subtype I w a hw hk s)).2

/-- Assemble the countable convergence input from the alternating sign,
marked-component convolution and finite Kotecký–Preiss reduction. -/
theorem rootedPolymerConvergenceInput_of_finitePackets
    (sign : UrsellAlternatingSign) (marked : MarkedComponentConvolution)
    (finite : UrsellAlternatingSign → MarkedComponentConvolution → FiniteKoteckyPreiss) :
    RootedPolymerConvergenceInput :=
  rootedPolymerConvergenceInput_of_finiteKoteckyPreiss (finite sign marked)

end TiltedIsing.Impl.ClusterExpansion
