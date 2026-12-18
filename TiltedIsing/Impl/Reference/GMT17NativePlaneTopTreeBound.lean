-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectionTree
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectionLimit
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import TiltedIsing.Impl.Reference.GMT17NativeLinePower
import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import all TiltedIsing.Impl.Reference.GMT17NativeFiniteStep
import Mathlib.Tactic

/-! # The top-shell support-tree bound on the plane

Use the period-independent Gram bound before taking the limit of an
individual connected Pfaffian. For a fixed word, all its displacements
are eventually centered, so the tree edges admit a common summable
majorant with one displacement moment.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical Filter TiltedIsing.Impl.RG
open scoped ENNReal Topology

/-- A symmetric displacement envelope keeps a factor of the distance
on each tree line. -/
noncomputable def planeTopTreeLine (M : Position → ℝ) (a b : Leg) : ℝ≥0∞ :=
  ENNReal.ofReal ((M (a.1 - b.1) + M (b.1 - a.1)) /
    (2 * (1 + ‖realPosition (a.1 - b.1)‖)))

private theorem planeTopTreeLine_symm (M : Position → ℝ) (a b : Leg) :
    planeTopTreeLine M a b = planeTopTreeLine M b a := by
  rw [planeTopTreeLine, planeTopTreeLine, add_comm]
  congr 3
  have he : realPosition (a.1 - b.1) = -realPosition (b.1 - a.1) := by
    ext <;> simp [realPosition, Int.cast_sub, neg_sub]
  rw [he, norm_neg]

private theorem finiteCovariance_top_displacement (n : ℕ) (a b : Leg) :
    finiteCovariance n 0 0 a b = finiteCovariance n 0 0 (0, a.2) (-(a.1 - b.1), b.2) := by
  simp only [finiteCovariance, sub_neg_eq_add, zero_add]

/-- The grouped Pfaffian at each nonzero bare datum is bounded by its
labelled support trees with one fixed exponential field reserve and
one common displacement envelope. -/
theorem planeTopConnectedPfaffian_tree_bound :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ M : Position → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ {s m : ℕ} (D : PlaneWickDatum (s + 1) m) (w : Fin (2 * (m + 1)) → Leg),
        planeWickTerm (planeCovariance 0 0) planeBareUnit w D ≠ 0 →
        let S (i : Fin (s + 1)) :=
          Finset.univ.image fun j : Fin (2 * (D.degree i + 1)) => planeDatumLeg D w ⟨i, j⟩
        ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance 0 0) D w‖ ≤
          ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) *
            ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
              ∏ j : Fin s, firstTreeSupportEdge (fun x y => 2 * planeTopTreeLine M x y)
                (S (firstTreeLabelledParent T j)) (S j.succ) := by
  obtain ⟨γ, _, hgram⟩ := finiteTopCovariance_lifted_gram
  obtain ⟨M, hM, hM₀, hline⟩ :=
    covariance_powerMoment_common_majorant 0 1 (ρ := 0) le_rfl zero_lt_one
  refine ⟨2 * max 1 γ, by linarith [le_max_left (1 : ℝ) γ], M, hM, hM₀,
    fun D w hW => ?_⟩
  let N := Fintype.card (PlaneSlot D.degree)
  let index : PlaneSlot D.degree ≃ Fin N := Fintype.equivFin _
  let L := planeDatumLeg D w
  have hinj : Function.Injective (fun b : PlaneSlot D.degree => (b.1, L b)) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have h' := congrArg Prod.fst h
    change i = j at h'
    subst j
    have hv := planeBareUnit_injective_positions (planeBareUnit_vertex_ne_zero_of_wickTerm hW i)
    have hy := hv (congrArg (fun u => u.2.1) h)
    subst y
    rfl
  have hclose : ∀ᶠ n : ℕ in atTop, ∀ b c : PlaneSlot D.degree,
      (L b).1 - (L c).1 ∈ relativePositions n := by
    exact eventually_all.mpr fun b => eventually_all.mpr fun c =>
      (relativePositions_eventually_interior ((L b).1 - (L c).1)).mono fun _ h => h.1
  apply le_of_tendsto
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((planeConnectedPfaffian_top_tendsto D w).norm))
  filter_upwards [hclose] with n hn
  obtain ⟨u, v, huv, hu, hv⟩ := hgram n
  refine planeConnectedPfaffian_norm_le_tree_of_gram D w index _ ?_ u v γ huv hu hv
    (planeTopTreeLine M) (planeTopTreeLine_symm M) ?_ hinj
  · intro a b
    exact finiteCovariance_skew n 0 0 b a
  · intro b c
    let x := (L b).1 - (L c).1
    have hc := (hline 0 (by simp) (L b).2 (L c).2 x).2 n (hn b c)
    rw [pow_one, ← finiteCovariance_top_displacement n (L b) (L c)] at hc
    unfold planeTopTreeLine
    apply ENNReal.ofReal_le_ofReal
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (le_div_iff₀ (by positivity)).mpr (calc
      _ = (1 + ‖realPosition x‖) * ‖finiteCovariance n 0 0 (L b) (L c)‖ := by
        dsimp only [x, L]
        ring
      _ ≤ _ := hc.trans (le_add_of_nonneg_right (hM₀ _)))

end TiltedIsing.Impl.Reference.GMT17Native
