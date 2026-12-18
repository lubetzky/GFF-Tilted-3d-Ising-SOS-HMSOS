-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalGridDecay
import Mathlib.Tactic

/-!
# The rooted cluster bound of the first pure-local step

Sub-step (3)–(4) of the construction lemma, at the first step `J = 0`: the cluster
bound of `GMT17PureLocalGridDecay` bounds every coordinate of the `n`-fold cumulant by `L² n! ρⁿ`,
which carries the volume factor `L²` of the root sum. The finite-volume readouts of
`GMT17PureLocalBeta` multiply the coordinate of an external monomial with `s` generators by
`L^{2s-2}` (`twoPointKernel`: `s = 2`, factor `L²`; `quarticKernel`: `s = 4`, factor `L⁶`). Each
external leg carries the coefficient `L^{-2}e^{± i p·x}` (`probeCoeff`), so weighting the coordinate
`T` by `(L²)^{|T|}` and keeping the exact leg coefficients, instead of their `ℓ¹` norm over all
modes, removes the volume factor of the legs; the remaining `L²` is the root sum. This is the
rooted tree bound of GMT17 §6.1 (A. Giuliani, V. Mastropietro, F. L. Toninelli, arXiv:1406.7710)
and BM04 §2 (G. Benfatto, V. Mastropietro, arXiv:cond-mat/0303319): one vertex is pinned by the
external coordinate, the others are summed with the tree-line decay.

## Statement

* `coord_probeTupleCumulant_weighted_le` (PROVEN): for one tuple of sample points,
 `(L²)^{|T|} ‖coord_T κ‖ ≤ A_{|T|}^{4(r+1)} Σ_trees Π_lines 2k`, with the volume-independent
 `A_s = s + max 1 √B` (`rootedLegConst`).
* `weighted_coord_probeCumulant_le` (PROVEN, premise the grid decay `hD` at one volume):
 `(L²)^{|T|} ‖coord_T κ_{r+1}‖ ≤ L² r! e² (8De²)^r (|t| A_{|T|}⁴)^{r+1}`.
* `rooted_coord_cumulant_zero_le` (PROVEN, premise `0 < c₀`): there is `D` (from
 `firstShellGridDecay`) such that for every `L ≥ 1`, `t`, `n ≥ 1` and every external coordinate
 `T`, the first-step cumulant of `GMT17PureLocalGaussianBridge` satisfies
 `(L²)^{|T|} ‖coord_T κ_n‖ ≤ L² (n-1)! e² (8De²)^{n-1} (|t| A_{|T|}⁴)ⁿ`. The constants depend on
 `(P, c₀, |T|)` only.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The per-occurrence constant of the coordinate-weighted bound, `A_s = s + max 1 √B`,
`B = (c₀/π+5)² · 4/(√Δ c₀)` the squared Gram bound. -/
noncomputable def rootedLegConst (s : ℕ) : ℝ :=
  s + max 1 (Real.sqrt ((c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0))))

theorem rootedLegConst_nonneg (s : ℕ) : 0 ≤ P.rootedLegConst c0 s := by
  unfold rootedLegConst
  exact add_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (le_max_left _ _))

/-- The index of `φ̂^±_{n,ω}` in the external generators. -/
noncomputable def legIndex {L : ℝ} (plus : Bool) (w : ℤˣ) (n : {n // n ∈ irModes c0 L}) : Fin (2 * irDim c0 L) :=
  ⟨(TwoBlock.phiIdx (irEquiv c0 L (n, w)) plus).val, by
    have := (irEquiv c0 L (n, w)).isLt
    simp only [TwoBlock.phiIdx]; split_ifs <;> omega⟩

theorem legIndex_injective {L : ℝ} (plus : Bool) (w : ℤˣ) :
    Function.Injective (legIndex c0 (L := L) plus w) := by
  intro n n' h
  have h' : (irEquiv c0 L (n, w)).val = (irEquiv c0 L (n', w)).val := by
    have := congrArg Fin.val h
    simp only [legIndex, TwoBlock.phiIdx] at this
    split_ifs at this <;> omega
  have := (irEquiv c0 L).injective (Fin.ext h')
  exact congrArg Prod.fst this

theorem phiPart_phiIdx_apply {m : ℕ} (a : Fin m) (plus : Bool) (x : Fin (2 * m)) :
    TwoBlock.phiPart (TwoBlock.phiIdx a plus) x =
      if x.val = (TwoBlock.phiIdx a plus).val then 1 else 0 := by
  have hlt : (TwoBlock.phiIdx a plus).val < 2 * m := by
    have := a.isLt; simp only [TwoBlock.phiIdx]; split_ifs <;> omega
  rw [TwoBlock.phiPart, dite_eq_left hlt, Pi.single_apply]
  congr 1
  exact propext ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩

/-- **Every coordinate of an external leg is at most `L^{-2}`** (PROVEN). -/
theorem norm_legExternal_apply_le {L : ℝ} (N : ℕ) (ℓ : Fin 4) (j : Fin N × Fin N)
    (x : Fin (2 * irDim c0 L)) : ‖legExternal c0 L N ℓ j x‖ ≤ (L ^ 2)⁻¹ := by
  classical
  simp only [legExternal, fieldVec, map_sum, map_smul, TwoBlock.phiGen_single, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, phiPart_phiIdx_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  set S := Finset.univ.filter (fun n : {n // n ∈ irModes c0 L} =>
    x.val = (TwoBlock.phiIdx (irEquiv c0 L (n, legChir ℓ)) (legPlus ℓ)).val)
  have hS : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact legIndex_injective c0 (legPlus ℓ) (legChir ℓ) (Fin.ext (ha.symm.trans hb))
  calc ‖∑ n ∈ S, probeCoeff L N (legPlus ℓ) n.1 j‖
      ≤ ∑ n ∈ S, ‖probeCoeff L N (legPlus ℓ) n.1 j‖ := norm_sum_le _ _
    _ = S.card * (L ^ 2)⁻¹ := by
        rw [Finset.sum_congr rfl fun n _ => norm_probeCoeff N (legPlus ℓ) n.1 j]
        simp
    _ ≤ 1 * (L ^ 2)⁻¹ := by
        gcongr
        exact_mod_cast hS
    _ = (L ^ 2)⁻¹ := one_mul _

/-- The coordinate-weighted leg sum: `Σ_x ‖e(x)‖ · L² [x ∈ T] ≤ |T|`. -/
theorem sum_norm_legExternal_indicator_le {L : ℝ} (hL : 0 < L) (N : ℕ) (ℓ : Fin 4)
    (j : Fin N × Fin N) (T : Finset (Fin (2 * irDim c0 L))) :
    ∑ x, ‖legExternal c0 L N ℓ j x‖ * (if x ∈ T then L ^ 2 else 0) ≤ T.card := by
  classical
  have hL2 : 0 < L ^ 2 := by positivity
  calc ∑ x, ‖legExternal c0 L N ℓ j x‖ * (if x ∈ T then L ^ 2 else 0)
      ≤ ∑ x, (if x ∈ T then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · calc ‖legExternal c0 L N ℓ j x‖ * L ^ 2 ≤ (L ^ 2)⁻¹ * L ^ 2 :=
                mul_le_mul_of_nonneg_right (norm_legExternal_apply_le c0 N ℓ j x) hL2.le
            _ = 1 := inv_mul_cancel₀ hL2.ne'
        · simp
    _ = T.card := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **The coordinate-weighted tree bound for one tuple** (PROVEN): BBF + Gram–Hadamard with the
exact leg coefficients on the coordinate `T`. -/
theorem coord_probeTupleCumulant_weighted_le (hc : 0 < c0) {L : ℝ} (hL : 1 ≤ L) {N : ℕ}
    (hN : 0 < N) (r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N) (T : Finset (Fin (2 * irDim c0 L))) :
    ENNReal.ofReal (‖(monomialBasis (irDim c0 L)).coord T (gaussianCovarianceJointCumulant
      (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)))‖ * (L ^ 2) ^ T.card) ≤
      ENNReal.ofReal (P.rootedLegConst c0 T.card ^ (4 * (r + 1))) *
        ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
            (vertexSupport N (τ (firstTreeLabelledParent S j))) (vertexSupport N (τ j.succ)) := by
  classical
  have hL0 : L ≠ 0 := by positivity
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  set B := (c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0))
  have hmain := firstTreeAllChoices_weighted_support_bound (C := P.probeCovariance c0 L N)
    (family := quarticFamily r) (colour := tupleColour)
    (b := fun o => probeEquiv N (tuplePos τ o)) (w := fun o => probeEquiv N (tuplePos τ o))
    (e := fun o => legExternal c0 L N (quarticLeg o) (τ (quarticOwner r o)))
    (u := fun o => P.probeGramU c0 L N (probeEquiv N (tuplePos τ o)))
    (v := fun o => P.probeGramV c0 L N (probeEquiv N (tuplePos τ o)))
    (heven := fun i => by simp only [quarticFamily_words, List.length_ofFn]; exact ⟨2, rfl⟩)
    (hgram := fun i j _ _ => P.probeCovariance_eq_inner c0 hL0 hN _ _)
    (position := tuplePos τ) (support := fun i => vertexSupport N (τ i))
    (k := P.probeTupleKernel c0 L N)
    (hsymm := fun a a' => by unfold probeTupleKernel; rw [add_comm])
    (hb := by
      intro o ho o' ho' h
      simp only [Prod.mk.injEq, quarticFamily_owner, tuplePos] at h
      obtain ⟨h1, -, h2⟩ := h
      simp only [Set.mem_ofPred_eq, tupleColour, Bool.not_eq_true'] at ho ho'
      rw [← quarticOcc_owner_leg o, ← quarticOcc_owner_leg o', h1,
        legPlus_legChir_inj _ _ (ho.trans ho'.symm) h2])
    (hw := by
      intro o ho o' ho' h
      simp only [Prod.mk.injEq, quarticFamily_owner, tuplePos] at h
      obtain ⟨h1, -, h2⟩ := h
      simp only [Set.mem_ofPred_eq, tupleColour, Bool.not_eq_false'] at ho ho'
      rw [← quarticOcc_owner_leg o, ← quarticOcc_owner_leg o', h1,
        legPlus_legChir_inj _ _ (ho.trans ho'.symm) h2])
    (hpos := fun o => by
      cases Int.units_eq_one_or (legChir (quarticLeg o)) with
      | inl h1 => simp [tuplePos, vertexSupport, quarticFamily_owner, h1]
      | inr h1 => simp [tuplePos, vertexSupport, quarticFamily_owner, h1])
    (hC := fun i j _ _ => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _)))
    (weight := fun U => if U = T then (L ^ 2) ^ T.card else 0)
    (hweight := fun U => by split_ifs <;> positivity)
    (leg := fun _ x => if x ∈ T then L ^ 2 else 0) (external := fun _ => (T.card : ℝ))
    (he := fun _ => by positivity)
    (hcover := fun E h f => by
      by_cases himg : Finset.univ.image f = T
      · rw [ite_eq_left himg]
        have hall : ∀ i, f i ∈ T := fun i => himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
        rw [Finset.prod_congr rfl fun i _ => ite_eq_left (hall i), Finset.prod_const, Finset.card_univ]
        apply pow_le_pow_right₀ hL1
        rw [← himg]
        exact Finset.card_image_le.trans (by simp)
      · rw [ite_eq_right himg]
        exact Finset.prod_nonneg fun i _ => by split_ifs <;> positivity)
    (hleg := fun o => sum_norm_legExternal_indicator_le c0 hLpos N _ _ T)
    (hlegnonneg := fun o => Finset.sum_nonneg fun x _ =>
      mul_nonneg (norm_nonneg _) (by split_ifs <;> positivity))
  rw [quarticFamily_insertion c0 L τ] at hmain
  have hlhs : (∑ U : Finset (Fin (2 * irDim c0 L)), ENNReal.ofReal
      (‖(monomialBasis (irDim c0 L)).coord U (gaussianCovarianceJointCumulant
        (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)))‖ *
          if U = T then (L ^ 2) ^ T.card else 0)) =
      ENNReal.ofReal (‖(monomialBasis (irDim c0 L)).coord T (gaussianCovarianceJointCumulant
        (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)))‖ * (L ^ 2) ^ T.card) := by
    rw [Finset.sum_eq_single T]
    · simp
    · intro U _ hU; simp [hU]
    · simp
  rw [hlhs] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  have hsq : ∀ x : CorrectGramSpace, ‖x‖ ^ 2 ≤ B → max 1 ‖x‖ ≤
      max 1 (Real.sqrt B) := fun x hx =>
    max_le_max le_rfl (Real.le_sqrt_of_sq_le hx)
  have hA : ∀ o : Fin (4 * (r + 1)), 0 ≤ (T.card : ℝ) +
      (if tupleColour o then max 1 ‖P.probeGramU c0 L N (probeEquiv N (tuplePos τ o))‖
        else max 1 ‖P.probeGramV c0 L N (probeEquiv N (tuplePos τ o))‖) ∧
      (T.card : ℝ) +
      (if tupleColour o then max 1 ‖P.probeGramU c0 L N (probeEquiv N (tuplePos τ o))‖
        else max 1 ‖P.probeGramV c0 L N (probeEquiv N (tuplePos τ o))‖) ≤
        P.rootedLegConst c0 T.card := by
    intro o
    refine ⟨by split_ifs <;> positivity, ?_⟩
    unfold rootedLegConst
    refine add_le_add le_rfl ?_
    split_ifs
    · exact hsq _ (P.norm_probeGramU_sq_le c0 hc hL _)
    · exact hsq _ (P.norm_probeGramV_sq_le c0 hc hL _)
  calc ∏ o : Fin (4 * (r + 1)), ((T.card : ℝ) +
      (if tupleColour o then max 1 ‖P.probeGramU c0 L N (probeEquiv N (tuplePos τ o))‖
        else max 1 ‖P.probeGramV c0 L N (probeEquiv N (tuplePos τ o))‖))
      ≤ ∏ _o : Fin (4 * (r + 1)), P.rootedLegConst c0 T.card :=
        Finset.prod_le_prod₀ (fun o _ => (hA o).1) (fun o _ => (hA o).2)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The coordinate-weighted cluster bound** (PROVEN, premise the grid decay `hD` at this
volume): the root sum is the only volume factor. -/
theorem weighted_coord_probeCumulant_le (hc : 0 < c0) {L : ℝ} (hL : 1 ≤ L) {N : ℕ}
    (hN0 : 0 < N) {D : ℝ}
    (hD : ∀ (w : ℤˣ) (j : Fin N × Fin N), (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
      (‖P.positionPropagator c0 L 0 0 w (samplePoint L N j' - samplePoint L N j)‖ +
        ‖P.positionPropagator c0 L 0 0 w (samplePoint L N j - samplePoint L N j')‖) ≤ D)
    (t : ℝ) (r : ℕ) (T : Finset (Fin (2 * irDim c0 L))) :
    ‖(monomialBasis (irDim c0 L)).coord T (gaussianCovarianceJointCumulant
        (P.probeCovariance c0 L N) (fun _ : Fin (r + 1) => probeExponent c0 L N t))‖ *
        (L ^ 2) ^ T.card ≤
      L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r)) *
        (|t| * P.rootedLegConst c0 T.card ^ 4) ^ (r + 1) := by
  have hLpos : 0 < L := by linarith
  have hD0 : 0 ≤ D := by
    refine le_trans ?_ (hD 1 (⟨0, hN0⟩, ⟨0, hN0⟩))
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  set A := P.rootedLegConst c0 T.card with hAdef
  have hA : 0 ≤ A := P.rootedLegConst_nonneg c0 _
  set a : (Fin (r + 1) → Fin N × Fin N) → ℝ := fun τ =>
    ‖(monomialBasis (irDim c0 L)).coord T (gaussianCovarianceJointCumulant
      (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)))‖ * (L ^ 2) ^ T.card with ha
  have hsum : (L / N) ^ (2 * (r + 1)) * ∑ τ, a τ ≤
      A ^ (4 * (r + 1)) * (L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r))) := by
    have hconv : ENNReal.ofReal (L ^ 2) * ((r.factorial : ℝ≥0∞) * (ENNReal.ofReal (Real.exp 2) *
        (4 * (ENNReal.ofReal (2 * D) * ENNReal.ofReal (Real.exp 2) / ENNReal.ofReal 1)) ^ r)) =
        ENNReal.ofReal (L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r))) := by
      rw [ENNReal.ofReal_one, div_one, ← ENNReal.ofReal_mul (by linarith),
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hE : ENNReal.ofReal ((L / N) ^ (2 * (r + 1)) * ∑ τ, a τ) ≤
        ENNReal.ofReal (A ^ (4 * (r + 1)) *
          (L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r)))) := by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ENNReal.ofReal_mul (by positivity), ← hconv]
      calc ENNReal.ofReal ((L / N) ^ (2 * (r + 1))) * ∑ τ, ENNReal.ofReal (a τ)
          ≤ ENNReal.ofReal ((L / N) ^ (2 * (r + 1))) * ∑ τ : Fin (r + 1) → Fin N × Fin N,
              (ENNReal.ofReal (A ^ (4 * (r + 1))) *
                ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
                  ∏ j : Fin r, firstTreeSupportEdge
                    (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
                    (vertexSupport N (τ (firstTreeLabelledParent S j)))
                    (vertexSupport N (τ j.succ))) := by
            gcongr with τ
            exact P.coord_probeTupleCumulant_weighted_le c0 hc hL hN0 r τ T
        _ = ENNReal.ofReal (A ^ (4 * (r + 1))) * (ENNReal.ofReal ((L / N) ^ (2 * (r + 1))) *
              ∑ τ : Fin (r + 1) → Fin N × Fin N,
                ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
                  ∏ j : Fin r, firstTreeSupportEdge
                    (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
                    (vertexSupport N (τ (firstTreeLabelledParent S j)))
                    (vertexSupport N (τ j.succ))) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (P.probeTupleTreeSum_le c0 hL hN0 hD r) bot_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hE
  rw [probeExponent, cumulant_const_smul_sum, map_smul, map_sum, smul_eq_mul, norm_mul,
    norm_pow]
  have hc' : ‖(t : ℂ) * ((L : ℂ) / N) ^ 2‖ = |t| * (L / N) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_div, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hLpos]
  rw [hc']
  calc (|t| * (L / N) ^ 2) ^ (r + 1) * ‖∑ τ : Fin (r + 1) → Fin N × Fin N,
        (monomialBasis (irDim c0 L)).coord T (gaussianCovarianceJointCumulant
          (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)))‖ * (L ^ 2) ^ T.card
      ≤ (|t| * (L / N) ^ 2) ^ (r + 1) * ∑ τ, a τ := by
        rw [mul_assoc, ha, ← Finset.sum_mul]
        gcongr
        exact norm_sum_le _ _
    _ = |t| ^ (r + 1) * ((L / N) ^ (2 * (r + 1)) * ∑ τ, a τ) := by ring
    _ ≤ |t| ^ (r + 1) * (A ^ (4 * (r + 1)) *
          (L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r)))) := by
        gcongr
    _ = L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r)) *
          (|t| * A ^ 4) ^ (r + 1) := by ring

/-- **The rooted first-step cluster bound** (PROVEN, premise `0 < c₀`): one `D`, from the grid
decay, such that every external coordinate `T` of the `(r+1)`-fold first-step cumulant obeys
`(L²)^{|T|} ‖coord_T κ_{r+1}‖ ≤ L² r! e² (8De²)^r (|t| A_{|T|}⁴)^{r+1}` for all `L ≥ 1` and `t`. -/
theorem rooted_coord_cumulant_zero_le (hc : 0 < c0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (t : ℝ) (L : ℝ), 1 ≤ L → ∀ (r : ℕ) (T : Finset (Fin (2 * irDim c0 L))),
      ‖(monomialBasis (irDim c0 L)).coord T (gaussianCovarianceJointCumulant
          (Matrix.diagonal (P.pureLocalStepCovariance c0 t 0 L))
          (fun _ : Fin (r + 1) => TwoBlock.splitAlg (P.pureLocalStepExponent c0 t 0 L)))‖ *
          (L ^ 2) ^ T.card ≤
        L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r)) *
          (|t| * P.rootedLegConst c0 T.card ^ 4) ^ (r + 1) := by
  obtain ⟨D, hD⟩ := P.firstShellGridDecay c0 hc
  have hD0 : 0 ≤ D := by
    obtain ⟨N, hN0, -, hsp⟩ := exists_sampleSize_spacing c0 hc (L := 1) one_pos
    refine le_trans ?_ (hD 1 le_rfl N hN0 hsp 1 (⟨0, hN0⟩, ⟨0, hN0⟩))
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨D, hD0, fun t L hL r T => ?_⟩
  obtain ⟨N, hN0, hN, hsp⟩ := exists_sampleSize_spacing c0 hc (by linarith : 0 < L)
  rw [P.pureLocalCumulant_zero_eq_probe c0 t (by positivity) hN0 hN (r + 1)]
  exact P.weighted_coord_probeCumulant_le c0 hc hL hN0 (hD L hL N hN0 hsp) t r T

end GMT20Parameters

end TiltedIsing.Impl.Reference
