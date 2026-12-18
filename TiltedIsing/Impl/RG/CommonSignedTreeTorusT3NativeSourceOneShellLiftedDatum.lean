-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedGluing
import Mathlib.Tactic

/-! # One-shell periodization, part 2: the sourced torus-vs-plane datum defect

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Lift the contraction tree together with the internal
trees of its endpoints. On a lift the torus and the plane contraction share
the tree lines (an exact image sum) and differ only in the residual Gram
block. On a short lift the two residual determinants differ by `n²` times an
entry error `e^{-c√(N s)}` (`finiteVolumeGram_det_sub_le` through
`wickResidualIntegral_lift_defect_le`, the entry error from the image bound
`torusPropagatorImage_norm_le_finiteSize`-type estimate
`sourceRGShellBounds_unitPairing_short_le`); a long lift pays from its
reserved spatial exponent. This module is the SOURCED (unpinned) analogue of
`JetKernelFiniteVolumeBBFLiftedWeight.lean` and
`JetKernelFiniteVolumeBBFLiftedMass.lean`.

Contents:
* `planarTupleDiameter_eq_diam`: the planar tuple diameter is the metric
  diameter of its range;
* `sourcedLifted_weight_mul_reserve`: the torus output weight of the
  projected sources and retained positions, times the reserved exponent
  `e^{cL}`, is at most the product of the PLANAR sourced child weights and
  of the selected line weights, all in the enlarged exponent `κ + c`;
* `sourceRGShellBounds_sourcedSelectedLift_defect_le_of_quotientGram`: the
  per-lift residual defect with the sourced output weight;
* `sourcedLiftedHistoryMass` and `sourcedLiftedHistoryMass_sum_le`: the
  positive lifted integrand with sourced child weights, summed over ALL
  lifted occurrence configurations (no pin), bounded by the counted
  assignment carrier, the child masses and `B ^ r` (root child: absolute
  mass; other children: dominated uniformly in their anchor);
* `sourceRGShellBounds_sourcedLiftedDatum_weighted_defect_le`: the summed
  sourced datum defect: at most `W · count · ∏ Nm · Λ ^ r` with
  `W = max (250 K c₁/cGram) 2 · e^{-c√(s · bN/(4√2))}`.

No translation covariance of the inputs is used. The output sources are any
tuple of child sources (`hOut`).
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-! ### The sourced reserve weight on one lift -/

/-- The planar tuple diameter is the metric diameter of the range of the
displacements. -/
theorem planarTupleDiameter_eq_diam {ι : Type*} [Fintype ι] (z : ι → ℤ × ℤ) :
    planarTupleDiameter z =
      Metric.diam (Set.range (fun i => rgIntegerDisplacement (z i))) := by
  have he (i j : ι) :
      dist (rgIntegerDisplacement (z i)) (rgIntegerDisplacement (z j)) =
        ‖rgIntegerDisplacement (z i - z j)‖ := by
    rw [dist_eq_norm]
    congr 1
    ext <;> simp [rgIntegerDisplacement]
  apply le_antisymm
  · unfold planarTupleDiameter
    rw [← Real.coe_toNNReal _ Metric.diam_nonneg, NNReal.coe_le_coe]
    apply Finset.sup_le
    rintro ⟨i, j⟩ _
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ Metric.diam_nonneg, ← he]
    exact Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded
      (Set.mem_range_self _) (Set.mem_range_self _)
  · apply Metric.diam_le_of_forall_dist_le (planarTupleDiameter_nonneg z)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [he]
    exact norm_sub_le_planarTupleDiameter z i j

/-- The planar diameter of a concatenated tuple is the metric diameter of the
union of the two ranges. -/
theorem planarTupleDiameter_sum_elim_eq_diam {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℤ × ℤ) (g : β → ℤ × ℤ) :
    planarTupleDiameter (Sum.elim f g) =
      Metric.diam (Set.range (fun j => rgIntegerDisplacement (f j)) ∪
        Set.range (fun j => rgIntegerDisplacement (g j))) := by
  rw [planarTupleDiameter_eq_diam, ← Set.Sum.elim_range]
  congr 2
  funext k
  rcases k with k | k <;> rfl

/-- The sourced analogue of
`finiteVolumeBBF_lifted_weight_mul_reserve`. `z` is a lifted occurrence
configuration, `e i` the planar sources of child `i`, `eOut` the output
sources (any tuple of child sources, `hOut`). The torus output weight of the
projected sources and retained positions, times `e^{cL}` with `L` the
reserved length of the residual estimate (child diameters without sources
plus selected line lengths), is at most the planar sourced child weights and
the selected line weights, all in the exponent `κ + c`. -/
theorem sourcedLifted_weight_mul_reserve
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    {ι : Type*} [Fintype ι] (eOut : ι → ℤ × ℤ)
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (κ c s : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    let child := fun i (j : Fin (a.words i).length) => z ((a.words i).get j)
    let l := fun j : Fin h.1.val.toList.length =>
      z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))
    let w := fun j : Fin h.1.val.toList.length =>
      z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))
    let L := (∑ i, Real.sqrt (s * Metric.diam (Set.range (fun j =>
      rgIntegerDisplacement (child i j))))) +
      ∑ j, Real.sqrt (s * dist (rgIntegerDisplacement (l j)) (rgIntegerDisplacement (w j)))
    Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (z (Fin.natAdd (q + q) i) : Q[Γ]))))) *
        Real.exp (c * L) ≤
      (∏ i, Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (child i))))) *
        ∏ j, jetKernelOneStepLineWeight (κ + c) s (l j - w j) := by
  intro child l w L
  let D : ℤ × ℤ → ℝ × ℝ := rgIntegerDisplacement
  let ret : Fin n → ℤ × ℤ := fun i => z (Fin.natAdd (q + q) i)
  -- the quotient diameter is at most the planar diameter of the lift
  have hq : quotientTupleDiameter Γ
      (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (z (Fin.natAdd (q + q) i) : Q[Γ]))) ≤
      planarTupleDiameter (Sum.elim eOut ret) := by
    have hfun : Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (z (Fin.natAdd (q + q) i) : Q[Γ])) =
        fun k => ((Sum.elim eOut ret k : ℤ × ℤ) : Q[Γ]) := by
      funext k
      rcases k with k | k <;> rfl
    rw [hfun]
    exact quotientTupleDiameter_le_lift Γ _
  -- planar diameters as metric diameters
  let E : Fin (r + 1) → Set (ℝ × ℝ) := fun i => Set.range (fun j => D (e i j))
  have hY : Set.range (fun j => D (eOut j)) ∪ Set.range (fun j => D (ret j)) ⊆
      Set.range (fun j => D (z j)) ∪ ⋃ i, E i := by
    refine Set.union_subset ?_ ?_
    · rintro _ ⟨k, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hOut ⟨k, rfl⟩)
      obtain ⟨j, hj⟩ := hi
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨j, by simp only [hj]⟩⟩)
    · rintro _ ⟨k, rfl⟩
      exact Or.inl ⟨_, rfl⟩
  have hh := sourcedJetBBF_metric_weight_history a h root (fun j => D (z j)) E
    (fun i => Set.finite_range _) _ hY κ s hκ hs
  -- child diameters with sources
  have hchild (i : Fin (r + 1)) :
      Metric.diam (E i ∪ Set.range (fun j => D (z ((a.words i).get j)))) =
        planarTupleDiameter (Sum.elim (e i) (child i)) := by
    rw [planarTupleDiameter_sum_elim_eq_diam]
  simp_rw [hchild] at hh
  have hdist (u v : ℤ × ℤ) : dist (D u) (D v) = ‖rgIntegerDisplacement (u - v)‖ := by
    rw [dist_eq_norm]
    congr 1
    ext <;> simp [D, rgIntegerDisplacement]
  -- the reserved length
  let A : Fin (r + 1) → ℝ := fun i =>
    Real.sqrt (s * planarTupleDiameter (Sum.elim (e i) (child i)))
  let A0 : Fin (r + 1) → ℝ := fun i =>
    Real.sqrt (s * Metric.diam (Set.range (fun j => D (child i j))))
  let Bl : Fin h.1.val.toList.length → ℝ := fun j => Real.sqrt (s * dist (D (l j)) (D (w j)))
  have hA0 (i : Fin (r + 1)) : A0 i ≤ A i := by
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hs
    rw [planarTupleDiameter_sum_elim_eq_diam]
    exact Metric.diam_mono Set.subset_union_right
      ((Set.finite_range _).union (Set.finite_range _)).isBounded
  have hL : Real.exp (c * L) = (∏ i, Real.exp (c * A0 i)) * ∏ j, Real.exp (c * Bl j) := by
    simp only [L, A0, Bl, D, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
  have hcpart : Real.exp (c * L) ≤ (∏ i, Real.exp (c * A i)) * ∏ j, Real.exp (c * Bl j) := by
    rw [hL]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun i _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hA0 i) hc))
  have hkpart : Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
      (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (z (Fin.natAdd (q + q) i) : Q[Γ]))))) ≤
      (∏ i, Real.exp (κ * A i)) * ∏ j, Real.exp (κ * Bl j) := by
    refine le_trans ?_ hh
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hκ
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hs
    refine hq.trans (le_of_eq ?_)
    exact planarTupleDiameter_sum_elim_eq_diam eOut ret
  have hRHS : (∏ i, Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (child i))))) *
        ∏ j, jetKernelOneStepLineWeight (κ + c) s (l j - w j) =
      ((∏ i, Real.exp (κ * A i)) * ∏ j, Real.exp (κ * Bl j)) *
        ((∏ i, Real.exp (c * A i)) * ∏ j, Real.exp (c * Bl j)) := by
    simp only [jetKernelOneStepLineWeight, Bl, hdist, A, add_mul, Real.exp_add,
      Finset.prod_mul_distrib]
    ring
  rw [hRHS]
  exact mul_le_mul hkpart hcpart (Real.exp_pos _).le
    (mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))

/-! ### The per-lift residual defect with the sourced output weight -/

/-- The sourced analogue of
`sourceRGShellBounds_weighted_selectedLift_defect_le_of_quotientGram`. The
constants `K, c` are those of the pinned residual estimate and are chosen
before the torus, the scale and the configuration. On one lift `z` with
planar child sources `e` and output sources `eOut` (`hOut`), the torus output
weight of the projected sources and retained positions times the signed
residual defect is at most the defect rate times the positive tree integrand
with the PLANAR sourced child weights in the exponent `κ + c`. -/
theorem sourceRGShellBounds_sourcedSelectedLift_defect_le_of_quotientGram
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cΓ ≤ cGram →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (A B : JetLeg × Q[Γ] → H),
        let s := infraredScale D.shell k
        let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (coeff : ℂ)
          {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
          {ι : Type} [Fintype ι] (eOut : ι → ℤ × ℤ),
        Set.range eOut ⊆ ⋃ i, Set.range (e i) →
        let proj := fun v : JetLeg × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))
        let G := fun l m : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
        let C := jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
          (fun j => z (Fin.castAdd n j))
        let C₀ := jetKernelOneStepCovariance G (fun j => z (Fin.castAdd n j))
        let I (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let R := Real.sqrt (s * (b * N / (4 * Real.sqrt 2)))
        let W := (∏ i, Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (e i) (fun j => (z ((a.words i).get j)).2))))) *
          ∏ j : Fin h.1.val.toList.length, jetKernelOneStepLineWeight (κ + c) s
            ((z (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2 -
            (z (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2)
        let QW := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
          (Sum.elim (fun i => (eOut i : Q[Γ]))
            (fun i => ((z (Fin.natAdd (q + q) i)).2 : Q[Γ])))))
        (4 / 5 : ℝ) ^ (q + q + n) * QW *
          ‖coeff * (contractionCovarianceProduct C₀ h.2.val * (I C - I C₀))‖ ≤
          (max (250 * (K * c₁ / cGram)) 2 * Real.exp (-c * R)) *
            (‖coeff‖ * ‖contractionCovarianceProduct C₀ h.2.val‖ * W) := by
  obtain ⟨K, c, hK, hc, hres⟩ :=
    sourceRGShellBounds_selected_residual_defect_of_quotientGram D κ b cstar hκ hb hb₁ hcstar
  refine ⟨K, c, hK, hc, ?_⟩
  intro Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB r q n a h z coeff m e ι finι eOut hOut
    proj G C C₀ I R W QW
  obtain ⟨S⟩ := hg.1.2
  have hbound := hres Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    A B hJ hA hB a h 0 z
  have hw := sourcedLifted_weight_mul_reserve Γ a h 0 (fun j => (z j).2) e eOut hOut
    κ c s hκ.le hc.le S.scale_pos.le
  let M := ‖coeff‖ * ‖contractionCovarianceProduct C₀ h.2.val‖
  let L := (∑ i, Real.sqrt (s * Metric.diam (Set.range (fun j : Fin (a.words i).length =>
      rgIntegerDisplacement (z ((a.words i).get j)).2)))) +
    ∑ j : Fin h.1.val.toList.length, Real.sqrt (s * dist
      (rgIntegerDisplacement (z (Fin.castAdd n (Fin.castAdd q
        (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2)
      (rgIntegerDisplacement (z (Fin.castAdd n (Fin.natAdd q
        (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2))
  let E := max (250 * (K * c₁ / cGram)) 2 * Real.exp (-c * R)
  have hQW : 0 ≤ QW := (Real.exp_pos _).le
  have hE : 0 ≤ E := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  change QW * Real.exp (c * L) ≤ W at hw
  simp only [norm_mul]
  calc
    _ = ((4 / 5 : ℝ) ^ (q + q + n) * ‖I C - I C₀‖) * (QW * M) := by dsimp [M]; ring
    _ ≤ (E * Real.exp (c * L)) * (QW * M) :=
      mul_le_mul_of_nonneg_right hbound (mul_nonneg hQW (by positivity [M]))
    _ = E * (M * (QW * Real.exp (c * L))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity [M])) hE

/-! ### The positive lifted integrand with sourced child weights -/

/-- The positive lifted integrand with SOURCED planar child weights: child
`i` carries `s⁻² e^{κ√(s·diam(e i ++ child positions))}`, the selected lines
their parent areas and line weights. -/
@[expose] noncomputable def sourcedLiftedHistoryMass
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (κ s : ℝ) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) : ℝ :=
  ‖jetKernelOneStepInputProduct a K z‖ *
    (∏ i, (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (e i) (fun j => (z ((a.words i).get j)).2))))) *
    (‖contractionCovarianceProduct
      (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd n j))) h.2.val‖ *
        jetKernelOneStepHistoryLineWeight a κ s h z)

/-- The child and parent areas leave one inverse root area. -/
theorem sourcedLiftedHistoryMass_eq_root_area
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (κ s : ℝ) (hs : 0 < s) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
    let W := (∏ i, Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => (z ((a.words i).get j)).2))))) *
      ∏ j : Fin h.1.val.toList.length, jetKernelOneStepLineWeight κ s
        ((z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2 -
          (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2)
    sourcedLiftedHistoryMass a h g K e κ s z =
      (s ^ 2)⁻¹ * (‖jetKernelOneStepInputProduct a K z‖ *
        ‖contractionCovarianceProduct
          (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd n j))) h.2.val‖ * W) := by
  intro W
  unfold sourcedLiftedHistoryMass jetKernelOneStepHistoryLineWeight
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc : ((s ^ 2)⁻¹) ^ (r + 1) * (s ^ 2) ^ r = (s ^ 2)⁻¹ := by
    rw [pow_succ, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_pow,
      one_mul]
  dsimp only [W]
  linear_combination
    (‖jetKernelOneStepInputProduct a K z‖ *
      ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd n j))) h.2.val‖ *
      (∏ i, Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => (z ((a.words i).get j)).2))))) *
      ∏ j : Fin h.1.val.toList.length, jetKernelOneStepLineWeight κ s
        ((z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2 -
          (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2)) *
      hc

set_option backward.isDefEq.respectTransparency false in
/-- The unpinned sourced analogue of
`finiteVolumeBBF_liftedHistoryMass_sum_le`. The planar covariance `g` is
translation invariant with G1 rows (`hsum, hline`). The ROOT child has
absolute weighted mass at most `Nm root` (`hs0, hN0`, summed over its
relative configuration and its absolute anchor); every other child is
dominated uniformly in its anchor by `Ahat i` of sum at most `Nm i`. No
translation covariance of the kernels is assumed. Conclusion: the positive
lifted integrand, summed over all histories and ALL lifted occurrence
configurations, is at most the counted carrier, `∏ Nm` and `B ^ r`. -/
theorem sourcedLiftedHistoryMass_sum_le
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (κ s B : ℝ) (hs : 0 < s) (hB : 0 ≤ B)
    (hsum : ∀ l m, Summable (fun z =>
      ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z))
    (hline : ∀ l m, (∑' z, ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z) ≤ B / s ^ 2)
    (Ahat : (i : Fin (r + 1)) → {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0} → ℝ) (Nm : Fin (r + 1) → ℝ)
    (hdom : ∀ i, i ≠ root → ∀ y t,
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖ ≤ Ahat i y)
    (hAs : ∀ i, i ≠ root → Summable (Ahat i))
    (hN : ∀ i, i ≠ root → ∑' y, Ahat i y ≤ Nm i)
    (hs0 : Summable (fun p : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) //
      (y (pivot root)).2 = 0} × (ℤ × ℤ) =>
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e root) (fun j => (p.1.val j).2 + p.2)))) *
      ‖K root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖))
    (hN0 : ∑' p : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) //
      (y (pivot root)).2 = 0} × (ℤ × ℤ),
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e root) (fun j => (p.1.val j).2 + p.2)))) *
      ‖K root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖ ≤ Nm root) :
    Summable (fun z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
      ∑ h, sourcedLiftedHistoryMass a h g K e κ s z) ∧
    (∑' z : Fin (q + q + n) → JetLeg × (ℤ × ℤ),
      ∑ h, sourcedLiftedHistoryMass a h g K e κ s z) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        ((∏ i, Nm i) * B ^ r) := by
  let eq := sourcedSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot
  let A : (i : Fin (r + 1)) → {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0} → ℤ × ℤ → ℝ := fun i y t =>
    (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
  have hA : ∀ i y t, 0 ≤ A i y t := fun i y t => by dsimp only [A]; positivity
  let row := fun h y i t => jetKernelOneStepParentRow a g κ s root pivot h y i t
  have hrow h y i t : 0 ≤ row h y i t := by
    dsimp [row, jetKernelOneStepParentRow, jetKernelOneStepLineWeight]
    positivity
  have hrows h y i := jetKernelOneStepParentRow_summable a g hg κ s
    (B / s ^ 2) hsum hline root pivot h y i
  have hrowB h y i : (∑' t, row h y i t) ≤ B := by
    refine (hrows h y i).2.trans_eq ?_
    field_simp
  let F := fun (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) u =>
    sourcedLiftedHistoryMass a h g K e κ s (eq.symm u)
  have hFn : ∀ h u, 0 ≤ F h u := fun h u => by
    dsimp only [F, sourcedLiftedHistoryMass, jetKernelOneStepHistoryLineWeight,
      jetKernelOneStepLineWeight]
    positivity
  have hF : ∀ h y x t,
      F h ((y, x), t) ≤ 1 * (∏ i, A i (y i) (x.val i + t)) *
        ∏ i, row h y i (x.val i.val - x.val (renormalizedAnchorParent
          (forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
            (fun e => e.val.2) h.1.val)
          (wickSpanningTrees_isTree h.1.property).connected root i)) := by
    intro h y x t
    let z0 := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y, x)).val
    have hz : eq.symm ((y, x), t) = fun j => ((z0 j).1, (z0 j).2 + t) := by
      funext j
      exact sourcedSpatialEquiv_symm_eq_translate a root pivot y x t j
    have hcov : jetKernelOneStepCovariance g (fun j => (eq.symm ((y, x), t)) (Fin.castAdd n j)) =
        jetKernelOneStepCovariance g (fun j => z0 (Fin.castAdd n j)) := by
      rw [hz]
      exact sourcedJetBBF_covariance_translate g hg z0 t
    have hlw : jetKernelOneStepHistoryLineWeight a κ s h (eq.symm ((y, x), t)) =
        jetKernelOneStepHistoryLineWeight a κ s h z0 := by
      rw [hz]
      simp only [jetKernelOneStepHistoryLineWeight, add_sub_add_right_eq_sub]
    have hpr := jetKernelOneStep_parent_rows_product a g hg κ s root pivot h y x
    have hchild (i : Fin (r + 1)) :
        (fun j => ((eq.symm ((y, x), t)) ((a.words i).get j)).2) =
          fun j => ((y i).val j).2 + (x.val i + t) := by
      funext j
      simp only [eq, sourcedSpatialEquiv_symm_apply]
    have hin := sourcedInputProduct_relative a root pivot K ((y, x), t)
    dsimp only [F, sourcedLiftedHistoryMass]
    rw [hcov, hlw, hpr, hin]
    simp_rw [hchild]
    simp only [one_mul, A, row, Finset.prod_mul_distrib]
    apply le_of_eq
    ring
  have hsp (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      Summable (F h) ∧ (∑' u, F h u) ≤ (∏ i, Nm i) * B ^ r := by
    have hh := sourcedGraphSpatialSum (X := ℤ × ℤ)
      (forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1) (fun e => e.val.2)
        h.1.val)
      (wickSpanningTrees_isTree h.1.property).connected root A hA Ahat Nm hdom hAs hN
      hs0 hN0 (row h) (fun _ => B) (fun _ => hB) (hrow h) (fun y i => (hrows h y i).1)
      (hrowB h) 1 zero_le_one (F h) (hFn h) (fun y x t => by convert hF h y x t)
    simpa only [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel] using hh
  have hNn (i : Fin (r + 1)) : 0 ≤ Nm i := by
    by_cases hi : i = root
    · subst hi
      exact (tsum_nonneg (fun (p : _ × (ℤ × ℤ)) => hA i p.1 p.2)).trans hN0
    · exact (tsum_nonneg (fun y => (hA i y 0).trans (hdom i hi y 0))).trans (hN i hi)
  have hcount := jetKernelOneStep_history_spatial_sum_le_count a.blackVertex a.whiteVertex F
    _ (mul_nonneg (Finset.prod_nonneg (fun i _ => hNn i)) (pow_nonneg hB _))
    (fun h => (hsp h).1) (fun h => (hsp h).2)
  have he : (fun u => ∑ h, F h u) =
      (fun z => ∑ h, sourcedLiftedHistoryMass a h g K e κ s z) ∘ eq.symm := rfl
  rw [he] at hcount
  refine ⟨eq.symm.summable_iff.mp hcount.1, ?_⟩
  rw [← eq.symm.tsum_eq]
  exact hcount.2

/-! ### The summed sourced datum defect -/

/-- The unpinned sourced analogue of
`sourceRGShellBounds_liftedDatum_weighted_defect_le` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). The
constants `K, c` come before the torus, the scale and the datum. For a
selected datum with planar sourced kernels `V` (no translation covariance),
child sources `e`, output sources `eOut` (`hOut`), the signed residual
defect (torus Gram block minus planar Gram block on the same lift, tree
lines lifted exactly) weighted by the torus output weight
`s⁻² e^{κ√(s·diam(eOut ++ retained))}` and summed over all histories and ALL
lifted occurrence configurations is at most
`W · count · ∏ Nm · Λ ^ r`, where `W` is the finite-size rate
`max (250 K c₁/cGram) 2 · e^{-c√(s·bN/(4√2))}` and `Nm` are the sourced
child masses in the enlarged exponent `κ + c` (root: absolute mass; other
children: dominated uniformly in their anchor). -/
theorem sourceRGShellBounds_sourcedLiftedDatum_weighted_defect_le
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cΓ ≤ cGram →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (A B : JetLeg × Q[Γ] → H),
        let s := infraredScale D.shell k
        let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        let G := fun l m : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
        ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
            (Fin (a.words i).length → ℤ × ℤ) → ℂ)
          {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
          {ι : Type} [Fintype ι] (eOut : ι → ℤ × ℤ),
        Set.range eOut ⊆ ⋃ i, Set.range (e i) →
        ∀ (Ahat : (i : Fin (r + 1)) → {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0} → ℝ) (Nm : Fin (r + 1) → ℝ),
        (∀ i, i ≠ root → ∀ y t,
          (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
          ‖V i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖ ≤ Ahat i y) →
        (∀ i, i ≠ root → Summable (Ahat i)) →
        (∀ i, i ≠ root → ∑' y, Ahat i y ≤ Nm i) →
        Summable (fun p : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) //
          (y (pivot root)).2 = 0} × (ℤ × ℤ) =>
          (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (e root) (fun j => (p.1.val j).2 + p.2)))) *
          ‖V root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖) →
        (∑' p : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) //
          (y (pivot root)).2 = 0} × (ℤ × ℤ),
          (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (e root) (fun j => (p.1.val j).2 + p.2)))) *
          ‖V root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖ ≤ Nm root) →
        let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
        let C := fun z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
          jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
            (fun j => z (Fin.castAdd n j))
        let C₀ := fun z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
          jetKernelOneStepCovariance G (fun j => z (Fin.castAdd n j))
        let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let score := fun (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
            (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) =>
          (4 / 5 : ℝ) ^ (q + q + n) * ((s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt
            (s * quotientTupleDiameter Γ (Sum.elim (fun i => (eOut i : Q[Γ]))
              (fun i => ((z (Fin.natAdd (q + q) i)).2 : Q[Γ])))))) *
              ‖jetKernelOneStepInputProduct a V z *
                (contractionCovarianceProduct (C₀ z) h.2.val * (I h (C z) - I h (C₀ z)))‖
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        Summable (fun z => ∑ h, score z h) ∧
          (∑' z, ∑ h, score z h) ≤ W *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
              Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((∏ i, Nm i) * Λ ^ r)) := by
  obtain ⟨K, c, hK, hc, hres⟩ :=
    sourceRGShellBounds_sourcedSelectedLift_defect_le_of_quotientGram D κ b cstar hκ hb hb₁ hcstar
  refine ⟨K, c, hK, hc, ?_⟩
  intro Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r q n a root pivot V m e ι finι eOut hOut
    Ahat Nm hdom hAs hNm hs0 hN0 proj C C₀ I score W
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hG (t : ℤ × ℤ) (l m : JetLeg × (ℤ × ℤ)) :
      G (l.1, l.2 + t) (m.1, m.2 + t) = G l m := by
    simp only [G, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, add_sub_add_right_eq_sub]
  have hmass := sourcedLiftedHistoryMass_sum_le a root pivot G hG V e (κ + c) s Λ hs hΛ
    hsum hline Ahat Nm hdom hAs hNm hs0 hN0
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  have hscore (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
      (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      score z h ≤ W * sourcedLiftedHistoryMass a h G V e (κ + c) s z := by
    have hh := hres Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
      A B hJ hA hB a h z (jetKernelOneStepInputProduct a V z) e eOut hOut
    unfold score
    rw [mul_left_comm ((4 / 5 : ℝ) ^ (q + q + n)), mul_assoc (s ^ 2)⁻¹,
      sourcedLiftedHistoryMass_eq_root_area a h G V e (κ + c) s hs z, mul_left_comm W]
    dsimp only at hh
    exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (sq_nonneg s))
  have hpos : ∀ z : Fin (q + q + n) → JetLeg × (ℤ × ℤ), 0 ≤ ∑ h, score z h := fun z =>
    Finset.sum_nonneg (fun h _ => by dsimp only [score]; positivity)
  have hmajor := hmass.1.mul_left W
  have hterm (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) : (∑ h, score z h) ≤
      W * ∑ h, sourcedLiftedHistoryMass a h G V e (κ + c) s z := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _ => hscore z h)
  have habs := hmajor.of_nonneg_of_le hpos hterm
  refine ⟨habs, (habs.tsum_le_tsum hterm hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hmass.2 hW

end TiltedIsing.Impl.RG
