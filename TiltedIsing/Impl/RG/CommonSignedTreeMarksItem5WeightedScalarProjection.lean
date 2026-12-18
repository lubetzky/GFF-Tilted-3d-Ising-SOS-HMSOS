-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPathMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SpatialWord
import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import all TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Tactic

/-! # Project the chronological vacuum mass to the scalar sector -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

variable {D : KernelChart}

/-- Degree-zero engineering and joined spatial weight at the two scales
of the vacuum shell. The source configuration is ordered and nonempty. -/
@[expose] noncomputable def vacuumWeight {m : ℕ} (κ s t : ℝ)
    (e : Fin (m + 1) → CoefficientRgEdge) : ENNReal :=
  ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)) *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (anchor ∘ e))))

/-- A vacuum row has no extra spatial terminal from its empty field word. -/
theorem vacuumSites_append {n m : ℕ} (hn : n = 0) (s : ℝ)
    (x : Fin n → Pt) (z : Fin m → Pt) :
    wickSpatialSites s (Fin.append x z) = wickSpatialSites s z := by
  classical
  subst n
  ext y
  simp only [wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun k => Fin.elim0 k) (fun k => ?_) i
    exact ⟨k, by rw [Fin.append_right]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.natAdd 0 i, by rw [Fin.append_right]⟩

/-- At field degree zero the source tuple supplies all the terminals.
The outgoing position tree is dominated by the incoming joined cover. -/
theorem scalarSector_le_of_pinnedMass (read : Item5Observation → ℂ) (m : ℕ)
    {κ b s t : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (ht : 0 < t) (hts : t ≤ s)
    (cap : ENNReal)
    (h : ∀ u : Pt, (∑' e : Item5PinnedSources m u,
      vacuumWeight (12 * κ) s t e.val *
        ‖read (.scalar (e.val 0, List.ofFn (e.val ∘ Fin.succ)))‖ₑ) ≤ cap) :
    jointSectorMass (kernel read 0) κ b t 0 m ≤ cap := by
  unfold jointSectorMass
  refine iSup_le fun u => (ENNReal.tsum_le_tsum fun e => ?_).trans (h u)
  let a : Fin 0 → JetLeg := Fin.elim0
  let x : Fin 0 → Pt := Fin.elim0
  let z := anchor ∘ e.val
  have ha : (∑ i : Fin 0, (a i).2.order) = 0 := Finset.sum_of_isEmpty _
  have htree : conditionalRGPositionTreeLength t (Fin.append x z) ≤
      12 * wickSpatialLength (wickSpatialSites s z) := by
    exact (conditionalRGPositionTreeLength_mono hts (Fin.append x z)).trans
      (by rw [← vacuumSites_append rfl s x z]
          exact item5_jointPositionTreeLength_le_cover (by omega) s hs (Fin.append x z))
  have hC : 0 ≤ t ^ (-engineeringDimension 0 (m + 1)) :=
    Real.rpow_nonneg ht.le _
  have hread : kernel read 0 (List.ofFn e.val) 0 a x =
      read (.scalar (e.val 0, List.ofFn (e.val ∘ Fin.succ))) := by
    rw [List.ofFn_succ]
    simp only [kernel, sourceRGRawSector, dite_true, Function.comp_def]
  rw [tsum_eq_single a, tsum_eq_single x]
  · simp only [hread, jetWordOrder, ha, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one]
    rw [← ofReal_norm, vacuumWeight,
      ← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm (t ^ (-engineeringDimension 0 (m + 1)) *
      Real.exp (12 * κ * wickSpatialLength (wickSpatialSites s z))), ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) hC)
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left htree hκ).trans_eq (by ring))
  · intro x' hx'
    exact (hx' (Subsingleton.elim _ _)).elim
  · intro a' ha'
    exact (ha' (Subsingleton.elim _ _)).elim

/-- Sum a bound per birth on the original vacuum cutoff and retain any
selected connecting path and any surviving endpoint restriction. -/
theorem weightedScalar_le_of_pinnedSwitchBounds
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
    {κ b τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (tag : List (Option ℕ) → Prop)
    (keep : ∀ o : Item5Observation, (addressChronological X Y j o).Ix → Prop)
    (path : ∀ o : Item5Observation, (addressChronological X Y j o).ConnectingSegments)
    (hkeep : ∀ o i, keep o i → tag ((addressChronological X Y j o).ordinaryEndpoints i))
    (cap : Option (Fin (j + 1)) → ENNReal) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let old (i : Option (Fin (j + 1))) := i.elim X (fun k => X.replaceBefore Y k.val)
    let new (i : Option (Fin (j + 1))) := X.replaceBefore Y (i.elim 0 (fun k => k.val + 1))
    let w := Item5AddressFamily.allSegmentsWeight D τ tag
    (∀ i u, (∑' e : Item5PinnedSources m u,
      vacuumWeight (12 * κ) s t e.val *
        (addressScalar (old i) (new i) j (e.val 0, List.ofFn (e.val ∘ Fin.succ))).cutoffMass F w)
        ≤ cap i) →
    jointSectorMass (kernel (fun o => ((addressChronological X Y j o).markedMass
      D F τ (keep o) (path o) : ℂ)) 0) κ b t 0 m ≤ ∑ i, cap i := by
  classical
  intro s t old new w h
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hts : t ≤ s := by
    change infraredScale D.shell (j + 1) ≤ s
    rw [infraredScale_succ]
    linarith
  apply scalarSector_le_of_pinnedMass _ m hκ hs ht hts
  intro u
  let A (e : Item5PinnedSources m u) :=
    addressChronological X Y j (.scalar (e.val 0, List.ofFn (e.val ∘ Fin.succ)))
  let mass (e : Item5PinnedSources m u) :=
    (A e).markedMass D F τ (keep _) (path _)
  have hmass (e : Item5PinnedSources m u) : ‖(mass e : ℂ)‖ₑ ≤ (A e).cutoffMass F w := by
    have hn : 0 ≤ mass e := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hn]
    exact (A e).ofReal_markedMass_le_cutoffMass D F hτ tag (keep _) (path _) (hkeep _)
  have hsplit (e : Item5PinnedSources m u) :
      (A e).cutoffMass F w = ∑ i,
        (addressScalar (old i) (new i) j (e.val 0, List.ofFn (e.val ∘ Fin.succ))).cutoffMass F w := by
    unfold A addressChronological
    rw [Item5AddressFamily.cutoffMass_bind]
    apply Finset.sum_congr rfl
    intro i _
    cases i <;> rfl
  change (∑' e : Item5PinnedSources m u, vacuumWeight (12 * κ) s t e.val *
    ‖(mass e : ℂ)‖ₑ) ≤ _
  calc
    _ ≤ ∑' e : Item5PinnedSources m u, vacuumWeight (12 * κ) s t e.val * (A e).cutoffMass F w :=
      ENNReal.tsum_le_tsum fun e => mul_le_mul_right (hmass e) _
    _ ≤ _ := by
      simp_rw [hsplit, Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      exact Finset.sum_le_sum fun i _ => h i u

end TiltedIsing.Impl.RG.Packet3.Item5Observation
