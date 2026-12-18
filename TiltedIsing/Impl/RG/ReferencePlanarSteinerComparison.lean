-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSelectionTails
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # Planar Steiner weights are dominated by torus Steiner weights on balls

 B(5) passes weighted bounds from the torus of side `L` to the plane. The weight is the
spatial weight `(1 + diam X)² e^{2κ ℓ(X)}`, where `ℓ` is the monotone (Steiner)
square-root tree length. On the ball of radius `R` the planar weight of a configuration is at
most the torus weight of its projection once `L > 8 (|I| + 1)² R`:

* the diameter does not change, since the projection is isometric on differences of sup norm
 at most `L/2`;
* the Steiner length does not decrease. Fix a torus extension `Y ⊇ π(X)` with a spanning tree
 `T` of cost `c`. If `c ≥ c₀ = |I| √(2R)`, the planar star at one point of `X` costs at most
 `c₀`. Otherwise every vertex of `Y` lies within torus distance `c² < c₀²` of the root `π p`,
 so `u ↦ p + δ(u - π p)` (`δ` the centred representative) is injective, does not increase
 distances on `Y` and fixes every point of `X`; it carries `T` to a planar tree of cost at
 most `c` on a superset of `X`.

Main results: `referencePlanar_steinerTupleWeight_le_torus`,
`referencePlanar_steinerWeight_eventually_le` (the premise `hcmp` of
`referencePlanar_coefficient_lintegral_le`), and
`referencePlanar_coefficient_steinerWeight_lintegral_le` (that theorem with its weight premises
`hW`, `hbdd`, `hcmp` discharged for the Steiner weight).
-/

public section

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open SimpleGraph

/-! ### Trees on finite extensions -/

/-- Every pair of vertices of a spanning tree pays its square-root distance. -/
theorem referenceUV_sqrt_dist_le_steinerTreeCost {G : Type*} [PseudoMetricSpace G]
    (Y : Finset G) {T : SimpleGraph {x // x ∈ Y}} (hT : T.IsTree) (a b : {x // x ∈ Y}) :
    Real.sqrt (dist a.val b.val) ≤ referenceUV_steinerTreeCost Y T := by
  classical
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a b
  refine (steinerWalk_dist_le Y p).trans ?_
  have he : p.edges.toFinset ⊆ treeEdges Y T := by
    intro e h
    change e ∈ (treeEdges Y T : Set _)
    rw [coe_treeEdges]
    exact p.edges_subset_edgeSet (List.mem_toFinset.mp h)
  rw [← List.sum_toFinset _ hp.isTrail.edges_nodup]
  exact Finset.sum_le_sum_of_subset_of_nonneg he (fun e _ _ => steinerEdge_nonneg Y e)

theorem referenceUV_steinerTreeCost_nonneg {G : Type*} [PseudoMetricSpace G]
    (Y : Finset G) (T : SimpleGraph {x // x ∈ Y}) : 0 ≤ referenceUV_steinerTreeCost Y T :=
  Finset.sum_nonneg fun e _ => steinerEdge_nonneg Y e

/-- A spanning tree is carried along an injective map that does not increase distances on
the extension, and its cost does not increase. -/
theorem referenceUV_steinerTreeCost_embedding_le {G H : Type*} [PseudoMetricSpace G]
    [PseudoMetricSpace H] (f : G ↪ H) (Y : Finset G) {T : SimpleGraph {x // x ∈ Y}}
    (hT : T.IsTree) (hf : ∀ a ∈ Y, ∀ b ∈ Y, dist (f a) (f b) ≤ dist a b) :
    ∃ U : SimpleGraph {x // x ∈ Y.map f}, U.IsTree ∧
      referenceUV_steinerTreeCost (Y.map f) U ≤ referenceUV_steinerTreeCost Y T := by
  classical
  let F := Y.equivMap f
  let U := T.map F.toEmbedding
  refine ⟨U, (SimpleGraph.Iso.map F T).isTree_iff.mp hT, ?_⟩
  have hE : treeEdges (Y.map f) U = (treeEdges Y T).map (F.toEmbedding.sym2Map) := by
    apply Finset.coe_injective
    rw [coe_treeEdges, Finset.coe_map, coe_treeEdges]
    exact SimpleGraph.edgeSet_map _ _
  unfold referenceUV_steinerTreeCost
  rw [hE, Finset.sum_map]
  apply Finset.sum_le_sum
  intro z _
  induction z using Sym2.inductionOn with
  | _ x y =>
    change Real.sqrt (dist (f x.val) (f y.val)) ≤ Real.sqrt (dist x.val y.val)
    exact Real.sqrt_le_sqrt (hf _ x.property _ y.property)

/-! ### Centred representatives on the square torus -/

/-- The centred representative, in `[-L/2, L/2)`, of a point of the circle of length `L`. -/
@[expose] noncomputable def referencePlanar_circleRep (L : ℝ) [Fact (0 < L)]
    (z : AddCircle L) : ℝ :=
  (AddCircle.equivIco L (-(L / 2)) z : ℝ)

theorem referencePlanar_circleRep_mem (L : ℝ) [Fact (0 < L)] (z : AddCircle L) :
    referencePlanar_circleRep L z ∈ Set.Ico (-(L / 2)) (-(L / 2) + L) :=
  (AddCircle.equivIco L (-(L / 2)) z).2

theorem referencePlanar_coe_circleRep (L : ℝ) [Fact (0 < L)] (z : AddCircle L) :
    ((referencePlanar_circleRep L z : ℝ) : AddCircle L) = z := by
  apply (AddCircle.equivIco L (-(L / 2))).injective
  rw [AddCircle.equivIco_coe_eq (referencePlanar_circleRep_mem L z)]
  rfl

theorem referencePlanar_circleRep_coe (L : ℝ) [Fact (0 < L)] {w : ℝ} (hw : |w| < L / 2) :
    referencePlanar_circleRep L (w : AddCircle L) = w := by
  have hw' : w ∈ Set.Ico (-(L / 2)) (-(L / 2) + L) := by
    rw [abs_lt] at hw
    constructor <;> linarith
  unfold referencePlanar_circleRep
  rw [AddCircle.equivIco_coe_eq hw']

theorem referencePlanar_abs_circleRep (L : ℝ) [Fact (0 < L)] (z : AddCircle L) :
    |referencePlanar_circleRep L z| = ‖z‖ := by
  have hL : 0 < L := Fact.out
  obtain ⟨h1, h2⟩ := referencePlanar_circleRep_mem L z
  have habs : |referencePlanar_circleRep L z| ≤ |L| / 2 := by
    rw [abs_of_pos hL, abs_le]
    constructor <;> linarith
  conv_rhs => rw [← referencePlanar_coe_circleRep L z]
  exact ((AddCircle.norm_coe_eq_abs_iff L hL.ne').2 habs).symm

/-- The centred representative of a point of the square torus. -/
@[expose] noncomputable def referencePlanar_torusRep (L : ℝ) [Fact (0 < L)]
    (z : ReferenceUVSquareTorus L) : ℝ × ℝ :=
  (referencePlanar_circleRep L z.1, referencePlanar_circleRep L z.2)

theorem referencePlanar_toSquareTorus_sub (L : ℝ) (a b : ℝ × ℝ) :
    referenceUV_toSquareTorus L (a - b) =
      referenceUV_toSquareTorus L a - referenceUV_toSquareTorus L b :=
  rfl

theorem referencePlanar_toSquareTorus_torusRep (L : ℝ) [Fact (0 < L)]
    (z : ReferenceUVSquareTorus L) :
    referenceUV_toSquareTorus L (referencePlanar_torusRep L z) = z :=
  Prod.ext (referencePlanar_coe_circleRep L z.1) (referencePlanar_coe_circleRep L z.2)

theorem referencePlanar_norm_torusRep (L : ℝ) [Fact (0 < L)] (z : ReferenceUVSquareTorus L) :
    ‖referencePlanar_torusRep L z‖ = ‖z‖ := by
  simp only [referencePlanar_torusRep, Prod.norm_def, Real.norm_eq_abs,
    referencePlanar_abs_circleRep]

theorem referencePlanar_torusRep_toSquareTorus (L : ℝ) [Fact (0 < L)] {w : ℝ × ℝ}
    (hw : ‖w‖ < L / 2) : referencePlanar_torusRep L (referenceUV_toSquareTorus L w) = w := by
  have h1 : |w.1| < L / 2 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le w) hw
  have h2 : |w.2| < L / 2 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le w) hw
  exact Prod.ext (referencePlanar_circleRep_coe L h1) (referencePlanar_circleRep_coe L h2)

/-- The projection is isometric on vectors of sup norm at most `L/2`. -/
theorem referencePlanar_norm_toSquareTorus (L : ℝ) (hL : 0 < L) {w : ℝ × ℝ}
    (hw : ‖w‖ ≤ L / 2) : ‖referenceUV_toSquareTorus L w‖ = ‖w‖ := by
  have h1 : |w.1| ≤ |L| / 2 := by
    rw [abs_of_pos hL]
    exact (by simpa [Real.norm_eq_abs] using norm_fst_le w : |w.1| ≤ ‖w‖).trans hw
  have h2 : |w.2| ≤ |L| / 2 := by
    rw [abs_of_pos hL]
    exact (by simpa [Real.norm_eq_abs] using norm_snd_le w : |w.2| ≤ ‖w‖).trans hw
  simp only [Prod.norm_def, referenceUV_toSquareTorus, Real.norm_eq_abs]
  rw [(AddCircle.norm_coe_eq_abs_iff L hL.ne').2 h1, (AddCircle.norm_coe_eq_abs_iff L hL.ne').2 h2]

/-! ### The comparison -/

/-- The near case: if every vertex of a torus extension lies within distance `D ≤ L/4` of the
projection of `p`, and the planar set `X` lies within `L/2` of `p` and projects into the
extension, then the planar Steiner length of `X` is at most the cost of any spanning tree of
the extension. -/
theorem referencePlanar_steinerLength_le_treeCost_of_near (L : ℝ) [Fact (0 < L)]
    (X : Finset (ℝ × ℝ)) (p : ℝ × ℝ) (hX : ∀ x ∈ X, ‖x - p‖ < L / 2)
    (Y : Finset (ReferenceUVSquareTorus L))
    (hXY : ∀ x ∈ X, referenceUV_toSquareTorus L x ∈ Y)
    {T : SimpleGraph {x // x ∈ Y}} (hT : T.IsTree) (D : ℝ) (hD : 4 * D ≤ L)
    (hnear : ∀ u ∈ Y, dist u (referenceUV_toSquareTorus L p) ≤ D) :
    referenceUV_steinerLength X ≤ referenceUV_steinerTreeCost Y T := by
  have hL : 0 < L := Fact.out
  let ρ := referenceUV_toSquareTorus L p
  let f : ReferenceUVSquareTorus L ↪ ℝ × ℝ :=
    ⟨fun u => p + referencePlanar_torusRep L (u - ρ), fun u v huv => by
      have h' : referencePlanar_torusRep L (u - ρ) = referencePlanar_torusRep L (v - ρ) :=
        add_left_cancel huv
      have h'' := congrArg (referenceUV_toSquareTorus L) h'
      rw [referencePlanar_toSquareTorus_torusRep, referencePlanar_toSquareTorus_torusRep] at h''
      exact sub_left_inj.mp h''⟩
  have hf : ∀ u ∈ Y, ∀ v ∈ Y, dist (f u) (f v) ≤ dist u v := by
    intro u hu v hv
    change dist (p + referencePlanar_torusRep L (u - ρ))
      (p + referencePlanar_torusRep L (v - ρ)) ≤ dist u v
    rw [dist_add_left, dist_eq_norm, dist_eq_norm u v]
    have hw : ‖referencePlanar_torusRep L (u - ρ) - referencePlanar_torusRep L (v - ρ)‖
        ≤ L / 2 := by
      have h := norm_sub_le (referencePlanar_torusRep L (u - ρ))
        (referencePlanar_torusRep L (v - ρ))
      rw [referencePlanar_norm_torusRep, referencePlanar_norm_torusRep, ← dist_eq_norm u ρ,
        ← dist_eq_norm v ρ] at h
      have hu' : dist u ρ ≤ D := hnear u hu
      have hv' : dist v ρ ≤ D := hnear v hv
      linarith
    have hπ : referenceUV_toSquareTorus L
        (referencePlanar_torusRep L (u - ρ) - referencePlanar_torusRep L (v - ρ)) = u - v := by
      rw [referencePlanar_toSquareTorus_sub, referencePlanar_toSquareTorus_torusRep,
        referencePlanar_toSquareTorus_torusRep, sub_sub_sub_cancel_right]
    rw [← hπ, referencePlanar_norm_toSquareTorus L hL hw]
  have hfix : ∀ x ∈ X, f (referenceUV_toSquareTorus L x) = x := by
    intro x hx
    change p + referencePlanar_torusRep L (referenceUV_toSquareTorus L x - ρ) = x
    rw [← referencePlanar_toSquareTorus_sub, referencePlanar_torusRep_toSquareTorus L (hX x hx)]
    abel
  obtain ⟨U, hU, hcost⟩ := referenceUV_steinerTreeCost_embedding_le f Y hT hf
  have hsub : X ⊆ Y.map f := by
    intro x hx
    rw [Finset.mem_map]
    exact ⟨_, hXY x hx, hfix x hx⟩
  unfold referenceUV_steinerLength
  exact (csInf_le (steinerCosts_bddBelow X) ⟨Y.map f, hsub, U, hU, rfl⟩).trans hcost

/-- **The Steiner length on balls.** For a configuration in the ball of radius `R` and a
torus side `L > 8 (|I| + 1)² R`, the planar Steiner length is at most the torus Steiner
length of the projected configuration. -/
theorem referencePlanar_steinerLength_le_torus {I : Type*} [Fintype I] [Nonempty I]
    [DecidableEq (ℝ × ℝ)] (L : ℝ) [Fact (0 < L)] [DecidableEq (ReferenceUVSquareTorus L)]
    (R : ℝ) (hL : 8 * ((Fintype.card I : ℝ) + 1) ^ 2 * R < L)
    (y : I → ℝ × ℝ) (hy : ∀ i, ‖y i‖ ≤ R) :
    referenceUV_steinerLength (Finset.univ.image y) ≤
      referenceUV_steinerLength
        (Finset.univ.image fun i => referenceUV_toSquareTorus L (y i)) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
  have hR : 0 ≤ R := (norm_nonneg _).trans (hy i₀)
  have hn : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  have hdist : ∀ i j, ‖y i - y j‖ ≤ 2 * R := fun i j => by
    linarith [norm_sub_le (y i) (y j), hy i, hy j]
  have hc0sq : ((Fintype.card I : ℝ) * Real.sqrt (2 * R)) ^ 2 =
      (Fintype.card I : ℝ) ^ 2 * (2 * R) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hmarg1 : 4 * ((Fintype.card I : ℝ) * Real.sqrt (2 * R)) ^ 2 ≤ L := by
    rw [hc0sq]; nlinarith [mul_nonneg hn hR]
  have hmarg2 : 2 * R < L / 2 := by
    nlinarith [mul_nonneg hn hR, mul_nonneg (mul_nonneg hn hn) hR]
  -- the planar star at `y i₀`
  have hstar : referenceUV_steinerLength (Finset.univ.image y) ≤
      (Fintype.card I : ℝ) * Real.sqrt (2 * R) := by
    have h := referenceUV_steinerLength_tuple_dist_le y (fun _ => y i₀)
    rw [Finset.image_const Finset.univ_nonempty, referenceUV_steinerLength_singleton,
      Real.dist_eq, abs_le] at h
    have hs : ∑ i, Real.sqrt (dist (y i) (y i₀)) ≤ (Fintype.card I : ℝ) * Real.sqrt (2 * R) := by
      calc ∑ i, Real.sqrt (dist (y i) (y i₀)) ≤ ∑ _i : I, Real.sqrt (2 * R) :=
            Finset.sum_le_sum fun i _ =>
              Real.sqrt_le_sqrt ((dist_eq_norm (y i) (y i₀)).le.trans (hdist i i₀))
        _ = (Fintype.card I : ℝ) * Real.sqrt (2 * R) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [h.2]
  have hX' : (Finset.univ.image fun i => referenceUV_toSquareTorus L (y i)).Nonempty :=
    Finset.univ_nonempty.image _
  apply le_csInf (steinerCosts_nonempty _ hX')
  rintro _ ⟨Y, hY, T, hT, rfl⟩
  by_cases hc : (Fintype.card I : ℝ) * Real.sqrt (2 * R) ≤ referenceUV_steinerTreeCost Y T
  · exact hstar.trans hc
  rw [not_le] at hc
  have hρ : referenceUV_toSquareTorus L (y i₀) ∈ Y :=
    hY (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
  have hnear : ∀ u ∈ Y, dist u (referenceUV_toSquareTorus L (y i₀)) ≤
      ((Fintype.card I : ℝ) * Real.sqrt (2 * R)) ^ 2 := by
    intro u hu
    have h := (referenceUV_sqrt_dist_le_steinerTreeCost Y hT ⟨u, hu⟩ ⟨_, hρ⟩).trans hc.le
    have hsq := Real.sq_sqrt (dist_nonneg (x := u) (y := referenceUV_toSquareTorus L (y i₀)))
    rw [← hsq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  refine referencePlanar_steinerLength_le_treeCost_of_near L _ (y i₀) ?_ Y ?_ hT _ hmarg1 hnear
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hdist i i₀).trans_lt hmarg2
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hY (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- **The diameter on balls.** For a configuration in the ball of radius `R` and `4R ≤ L`,
the planar diameter is at most the torus diameter of the projected configuration. -/
theorem referencePlanar_diam_le_torus {I : Type*} [Fintype I] [DecidableEq (ℝ × ℝ)]
    (L : ℝ) [DecidableEq (ReferenceUVSquareTorus L)] (hL : 0 < L) (R : ℝ) (hR : 4 * R ≤ L)
    (y : I → ℝ × ℝ) (hy : ∀ i, ‖y i‖ ≤ R) :
    Metric.diam ((Finset.univ.image y : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ≤
      Metric.diam ((Finset.univ.image fun i => referenceUV_toSquareTorus L (y i) :
        Finset (ReferenceUVSquareTorus L)) : Set (ReferenceUVSquareTorus L)) := by
  apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
  intro a ha b hb
  rw [Finset.mem_coe, Finset.mem_image] at ha hb
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  have hij : ‖y i - y j‖ ≤ L / 2 := by linarith [norm_sub_le (y i) (y j), hy i, hy j]
  rw [dist_eq_norm, ← referencePlanar_norm_toSquareTorus L hL hij,
    referencePlanar_toSquareTorus_sub, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (Finset.finite_toSet _).isBounded
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- **Statement (the Steiner comparison, B(5)).**
* The weighted bounds pass to the plane on the set of
 configurations lifting isometrically; the weight is the spatial weight
 `(1 + diam X)² e^{2κ ℓ(X)}` (`referenceUV_steinerWeight`).
* Lean: for `0 ≤ κ`, every `R`, every side `L > 8 (|I| + 1)² R` and every configuration `y`
 with `‖y i‖ ≤ R`, the planar weight of `y` is at most the torus weight of its projection.
* Quantifiers: `κ, R` first, then `L`, then `y`. The threshold depends only on `|I|` and `R`.
* Premises: `0 ≤ κ` (the exponential factor is monotone only for nonnegative `κ`; the source
 weight has `κ > 0`); `I` nonempty. -/
theorem referencePlanar_steinerTupleWeight_le_torus {I : Type*} [Fintype I] [Nonempty I]
    [DecidableEq (ℝ × ℝ)] (L : ℝ) [Fact (0 < L)] [DecidableEq (ReferenceUVSquareTorus L)]
    (κ : ℝ) (hκ : 0 ≤ κ) (R : ℝ) (hL : 8 * ((Fintype.card I : ℝ) + 1) ^ 2 * R < L)
    (y : I → ℝ × ℝ) (hy : ∀ i, ‖y i‖ ≤ R) :
    referenceUV_steinerTupleWeight κ y ≤
      referenceUV_steinerTupleWeight κ (fun i => referenceUV_toSquareTorus L (y i)) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
  have hR : 0 ≤ R := (norm_nonneg _).trans (hy i₀)
  have hn : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  have h4 : 4 * R ≤ L := by nlinarith [mul_nonneg hn hR, mul_nonneg (mul_nonneg hn hn) hR]
  have hd := referencePlanar_diam_le_torus L Fact.out R h4 y hy
  have hl := referencePlanar_steinerLength_le_torus L R hL y hy
  unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight
  gcongr

/-- The planar Steiner weight, as an extended nonnegative test. -/
@[expose] noncomputable def referencePlanar_steinerWeight {I : Type*} [Fintype I] (κ : ℝ)
    (y : I → ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (referenceUV_steinerTupleWeight κ y)

/-- The torus Steiner weight along the sides `L_k = k + 1`. -/
@[expose] noncomputable def referencePlanar_torusSteinerWeight {I : Type*} [Fintype I]
    (k : ℕ) (κ : ℝ) (y : I → ℝ × ℝ) : ℝ≥0∞ :=
  haveI : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
  referenceUV_torusSteinerWeight (referencePlanar_side k) κ y

theorem referencePlanar_steinerWeight_measurable {I : Type*} [Fintype I] [Nonempty I]
    (κ : ℝ) : Measurable (referencePlanar_steinerWeight (I := I) κ) :=
  (referenceUV_steinerTupleWeight_continuous κ).measurable.ennreal_ofReal

theorem referencePlanar_steinerWeight_bdd {I : Type*} [Fintype I] [Nonempty I] (κ : ℝ)
    (R : ℕ) : ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ y ∈ Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) R),
        referencePlanar_steinerWeight κ y ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : I =>
    isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
      (referenceUV_steinerTupleWeight_continuous (I := I) (G := ℝ × ℝ) κ).continuousOn
  exact ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun y hy =>
    ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC y hy))⟩

/-- **Statement (`hcmp` of `referencePlanar_coefficient_lintegral_le`).**
* Source: B(5), the comparison of the planar and torus weights on a fixed ball.
* Lean: for `0 ≤ κ` and every radius `R`, eventually in `k`, the planar Steiner weight is at
 most the torus Steiner weight at side `L_k = k + 1` on the ball of radius `R`.
* Premises: `0 ≤ κ`; `I` nonempty. -/
theorem referencePlanar_steinerWeight_eventually_le {I : Type*} [Fintype I] [Nonempty I]
    (κ : ℝ) (hκ : 0 ≤ κ) (R : ℕ) :
    ∀ᶠ k in atTop, ∀ y ∈ Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) R),
      referencePlanar_steinerWeight κ y ≤ referencePlanar_torusSteinerWeight k κ y := by
  filter_upwards [referencePlanar_side_tendsto.eventually_gt_atTop
    (8 * ((Fintype.card I : ℝ) + 1) ^ 2 * R)] with k hk y hy
  have : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
  unfold referencePlanar_steinerWeight referencePlanar_torusSteinerWeight
    referenceUV_torusSteinerWeight
  apply ENNReal.ofReal_le_ofReal
  exact referencePlanar_steinerTupleWeight_le_torus _ κ hκ R hk y fun i =>
    mem_closedBall_zero_iff.mp (Set.mem_pi.mp hy i (Set.mem_univ i))

/-- **Statement (Steiner-weighted bounds pass to the plane, B(5)).**
* Argument: lower semicontinuity of the weighted variation under
 the torus-to-plane convergence at fixed order and cutoff.
* Lean: at cutoff data `0 ≤ h`, `h + n ≤ M`, if the Steiner-weighted variations of the torus
 coefficients at the periodized Gaussian are eventually at most `b`, so is the
 Steiner-weighted variation of the planar coefficient.
* Quantifiers: `(r, q, f, M, h, n, χ, α, j, κ, b)` fixed; `hb` along `L_k = k + 1`.
* Premises: `0 ≤ κ`; `hb` (the torus bound, supplied by the torus reference bounds). The tails, the
 weight measurability, the local boundedness and the comparison `hcmp` are discharged. -/
theorem referencePlanar_coefficient_steinerWeight_lintegral_le {r q f : ℕ}
    [Nonempty (Fin (r+q))] (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) (κ : ℝ) (hκ : 0 ≤ κ)
    (b : ℝ≥0∞) (hb : ∀ᶠ k in atTop, ∫⁻ y, referencePlanar_torusSteinerWeight k κ y
      ∂(referenceUV_torusCoefficient (r := r) (referencePlanar_side k)
        (referencePlanar_side_pos k) (referenceUV_gaussianTorusPotential (referencePlanar_side k))
        χ α M h n j).variation ≤ b) :
    ∫⁻ y, referencePlanar_steinerWeight κ y
      ∂(referencePlanar_coefficient (r := r) χ α h n j).variation ≤ b := by
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  exact referencePlanar_coefficient_lintegral_le M h n hh hM χ α j _
    (referencePlanar_steinerWeight_measurable κ) _ (referencePlanar_steinerWeight_bdd κ)
    (referencePlanar_steinerWeight_eventually_le κ hκ) b hb

end TiltedIsing.Impl.RG
