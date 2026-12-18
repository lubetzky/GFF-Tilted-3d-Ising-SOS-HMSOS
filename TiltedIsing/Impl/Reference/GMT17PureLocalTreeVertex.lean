-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalProbeGram
public import TiltedIsing.Impl.RG.FirstTreesAllChoices
import TiltedIsing.Impl.RG.FiniteTorusPrescribedEvenBridge
import Mathlib.Tactic

/-!
# The tree bound for one tuple of sample points of the first step

Part of the cluster bound (sub-step (3) of the construction lemma ) at `J = 0`.
The probe exponent `Y = t (L/N)² Σ_j V_j` (`probeExponent`) is a sum of complete quartic vertices
`V_j = Π_{ℓ<4} (ξ_ℓ(x_j) + φ_ℓ(x_j))` on single probe generators. By multilinearity the `n`-fold
joint cumulant of `Y` is `(t(L/N)²)ⁿ Σ_τ κ(V_{τ 1}, …, V_{τ n})` over tuples of sample points. For
one tuple, the Battle–Brydges–Federbush formula with the Gram–Hadamard bound (GMT17 §6.1,
arXiv:1406.7710; BM04 §2, arXiv:cond-mat/0303319; D. Brydges, Les Houches 1984; A. Abdesselam,
V. Rivasseau, arXiv:hep-th/9409094), in the project's form
`RG.firstTreeAllChoices_weighted_support_bound`, bounds every coordinate of the cumulant by a
constant to the power `4n` times the sum over spanning trees of the products of the tree-line
kernels.

## Statement

* `cumulant_const_smul_sum` (PROVEN): multilinearity, `κ(c Σ_j V_j, …) = cⁿ Σ_τ κ(V_{τ 1}, …)`.
 The multilinear bundling is `RG.gaussianJointCumulantVertexMultilinear`
 (`RG/FiniteTorusPrescribedEvenBridge.lean`).
* `quarticFamily r`: the occurrence family of `r+1` quartic vertices, occurrence `4i + ℓ`.
* `probeTupleKernel`: `k(a, a') = |C(a, a')| + |C(a', a)|` for the probe covariance `C`.
* `coord_probeTupleCumulant_le` (PROVEN): for `c₀ > 0`, `L ≥ 1`, `N > 0`, every tuple `τ` and
 every external monomial `T`,
 `‖coord_T κ(V_{τ 0}, …, V_{τ r})‖ ≤ A^{4(r+1)} Σ_{trees} Π_{lines} Σ_{a ∈ S_parent, a' ∈ S_child} 2k(a, a')`
 (in `ℝ≥0∞`), with `S_i = {(x_{τ i}, +), (x_{τ i}, -)}` and the volume-independent constant
 `A = probeLegConst P c0 = (c₀/π+5)² + max 1 ((c₀/π+5)² · 4/(√Δ c₀))^{1/2}`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-! ### Multilinearity of the joint cumulant -/

section Multilinear

variable {n d : ℕ}

/-- **Multilinear expansion of a cumulant of a constant sum** (PROVEN). -/
theorem cumulant_const_smul_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (c : ℂ) (W : ι → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C (fun _ : Fin k => c • ∑ j, W j) =
      c ^ k • ∑ τ : Fin k → ι, gaussianCovarianceJointCumulant C (fun i => W (τ i)) := by
  let M := (gaussianJointCumulantVertexMultilinear (V := Fin k) (n := n + n) (d := d)
    (Dimers.windowGaussianKernel C.transpose)
    (Dimers.windowGaussianKernel_det_ne_zero C.transpose)).compLinearMap
      (fun _ => (gaussianOccurrenceLift (n := n) (d := d)).toLinearMap)
  have hM (X : Fin k → GaussianExternalAlgebra n d) :
      gaussianCovarianceJointCumulant C X = M X := by
    simp only [M, MultilinearMap.compLinearMap_apply, gaussianJointCumulantVertexMultilinear_apply,
      gaussianCovarianceJointCumulant, AlgHom.toLinearMap_apply]
  rw [hM, show (fun _ : Fin k => c • ∑ j, W j) = fun i : Fin k => (fun _ => c) i • ∑ j, W j from rfl,
    M.map_smul_univ, M.map_sum]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hM]

end Multilinear

/-! ### The quartic occurrence family -/

/-- Occurrence `4i + ℓ`: leg `ℓ` of vertex `i`. -/
def quarticOcc (r : ℕ) (i : Fin (r + 1)) (ℓ : Fin 4) : Fin (4 * (r + 1)) :=
  ⟨4 * i.val + ℓ.val, by omega⟩

/-- The vertex owning an occurrence. -/
def quarticOwner (r : ℕ) (o : Fin (4 * (r + 1))) : Fin (r + 1) := ⟨o.val / 4, by omega⟩

/-- The leg of an occurrence. -/
def quarticLeg {r : ℕ} (o : Fin (4 * (r + 1))) : Fin 4 := ⟨o.val % 4, by omega⟩

theorem quarticOwner_occ (r : ℕ) (i : Fin (r + 1)) (ℓ : Fin 4) :
    quarticOwner r (quarticOcc r i ℓ) = i := by
  ext; simp only [quarticOwner, quarticOcc]; omega

theorem quarticLeg_occ (r : ℕ) (i : Fin (r + 1)) (ℓ : Fin 4) :
    quarticLeg (quarticOcc r i ℓ) = ℓ := by
  ext; simp only [quarticLeg, quarticOcc]; omega

theorem quarticOcc_owner_leg {r : ℕ} (o : Fin (4 * (r + 1))) :
    quarticOcc r (quarticOwner r o) (quarticLeg o) = o := by
  ext; simp only [quarticOcc, quarticOwner, quarticLeg]; omega

theorem quarticOcc_injective (r : ℕ) (i : Fin (r + 1)) : Function.Injective (quarticOcc r i) := by
  intro a b h
  have := congrArg quarticLeg h
  rwa [quarticLeg_occ, quarticLeg_occ] at this

/-- The occurrence family of `r + 1` quartic vertices. -/
noncomputable def quarticFamily (r : ℕ) : GaussianOccurrenceFamily (Fin (r + 1)) (4 * (r + 1)) where
  words i := List.ofFn (quarticOcc r i)
  owner := quarticOwner r
  support i a ha := by
    obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp ha
    exact quarticOwner_occ r i ℓ
  partition := by
    have hnd : (((Finset.univ : Finset (Fin (r + 1))).sort (· ≤ ·)).map
        fun i => List.ofFn (quarticOcc r i)).flatten.Nodup := by
      refine List.nodup_flatten.mpr ⟨fun l hl => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
        exact List.nodup_ofFn.mpr (quarticOcc_injective r i)
      · refine List.pairwise_map.mpr ((Finset.sort_nodup _ _).imp fun {i j} hne => ?_)
        intro a ha hb
        obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp ha
        obtain ⟨ℓ', h⟩ := List.mem_ofFn.mp hb
        have := congrArg (quarticOwner r) h
        rw [quarticOwner_occ, quarticOwner_occ] at this
        exact hne this.symm
    rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)]
    intro x
    simp only [List.mem_finRange, iff_true, List.mem_flatten, List.mem_map, Finset.mem_sort,
      Finset.mem_univ, true_and]
    exact ⟨_, ⟨quarticOwner r x, rfl⟩, List.mem_ofFn.mpr ⟨quarticLeg x, quarticOcc_owner_leg x⟩⟩

theorem quarticFamily_words (r : ℕ) (i : Fin (r + 1)) :
    (quarticFamily r).words i = List.ofFn (quarticOcc r i) := rfl

theorem quarticFamily_owner (r : ℕ) : (quarticFamily r).owner = quarticOwner r := rfl

/-! ### One tuple of sample points -/

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The volume-independent per-occurrence constant
`A = (c₀/π+5)² + max 1 ((c₀/π+5)² · 4/(√Δ c₀))^{1/2}`. -/
noncomputable def probeLegConst : ℝ :=
  (c0 / Real.pi + 5) ^ 2 + max 1 (Real.sqrt ((c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0))))

/-- The symmetric tree-line kernel `|C(a,a')| + |C(a',a)|` on probe sites. -/
noncomputable def probeTupleKernel (L : ℝ) (N : ℕ) (a a' : ProbeSite N) : ℝ≥0∞ :=
  ENNReal.ofReal (‖P.probeCovariance c0 L N (probeEquiv N a) (probeEquiv N a')‖ +
    ‖P.probeCovariance c0 L N (probeEquiv N a') (probeEquiv N a)‖)

/-- The two probe sites `(x_y, ±)` of a quartic vertex at the sample point `y`. -/
def vertexSupport (N : ℕ) (y : Fin N × Fin N) : Finset (ProbeSite N) := {(y, 1), (y, -1)}

theorem legPlus_legChir_inj : ∀ ℓ ℓ' : Fin 4, legPlus ℓ = legPlus ℓ' → legChir ℓ = legChir ℓ' →
    ℓ = ℓ' := by
  decide

theorem norm_probeCoeff {L : ℝ} (N : ℕ) (plus : Bool) (n : ℤ × ℤ) (j : Fin N × Fin N) :
    ‖probeCoeff L N plus n j‖ = (L ^ 2)⁻¹ := by
  rw [probeCoeff, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  cases plus <;> simp [norm_samplePhase]

theorem sum_norm_phiPart_le {m : ℕ} (i : Fin (4 * m)) :
    ∑ x, ‖TwoBlock.phiPart i x‖ ≤ 1 := by
  unfold TwoBlock.phiPart
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i.val, h⟩ : Fin (2 * m))]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · simp

/-- **The external legs have volume-uniform `ℓ¹` norm** (PROVEN). -/
theorem sum_norm_legExternal_le (hc : 0 < c0) {L : ℝ} (hL : 1 ≤ L) (N : ℕ) (ℓ : Fin 4)
    (j : Fin N × Fin N) : ∑ x, ‖legExternal c0 L N ℓ j x‖ ≤ (c0 / Real.pi + 5) ^ 2 := by
  have hLpos : 0 < L := by linarith
  simp only [legExternal, fieldVec, map_sum, map_smul, TwoBlock.phiGen_single, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  calc ∑ x, ‖∑ n : {n // n ∈ irModes c0 L}, probeCoeff L N (legPlus ℓ) n.1 j *
        TwoBlock.phiPart (TwoBlock.phiIdx (irEquiv c0 L (n, legChir ℓ)) (legPlus ℓ)) x‖
      ≤ ∑ x, ∑ n : {n // n ∈ irModes c0 L}, (L ^ 2)⁻¹ *
        ‖TwoBlock.phiPart (TwoBlock.phiIdx (irEquiv c0 L (n, legChir ℓ)) (legPlus ℓ)) x‖ := by
        refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [norm_mul, norm_probeCoeff]
    _ = ∑ n : {n // n ∈ irModes c0 L}, (L ^ 2)⁻¹ *
        ∑ x, ‖TwoBlock.phiPart (TwoBlock.phiIdx (irEquiv c0 L (n, legChir ℓ)) (legPlus ℓ)) x‖ := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ _n : {n // n ∈ irModes c0 L}, (L ^ 2)⁻¹ * 1 :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (sum_norm_phiPart_le _)
          (by positivity)
    _ = (L ^ 2)⁻¹ * ((irModes c0 L).card : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    _ ≤ _ := card_irModes_le c0 hc hL

/-- The colours (`true` = black, `ψ^-`) of the occurrences. -/
def tupleColour {r : ℕ} (o : Fin (4 * (r + 1))) : Bool := !legPlus (quarticLeg o)

/-- The probe site of an occurrence. -/
def tuplePos {r N : ℕ} (τ : Fin (r + 1) → Fin N × Fin N) (o : Fin (4 * (r + 1))) : ProbeSite N :=
  (τ (quarticOwner r o), legChir (quarticLeg o))

theorem quarticFamily_insertion (L : ℝ) {r N : ℕ} (τ : Fin (r + 1) → Fin N × Fin N) :
    (quarticFamily r).insertion (firstTreeOriginalFastVectors (d := irDim c0 L) tupleColour
      (fun o => probeEquiv N (tuplePos τ o)) (fun o => probeEquiv N (tuplePos τ o)) +
        fun o => (0, legExternal c0 L N (quarticLeg o) (τ (quarticOwner r o)))) =
      fun i => probeVertex c0 L N (τ i) := by
  funext i
  simp only [GaussianOccurrenceFamily.insertion, quarticFamily_words, List.map_ofFn,
    probeVertex]
  congr 1
  refine List.ofFn_inj.mpr (funext fun ℓ => ?_)
  simp only [Function.comp_apply, Pi.add_apply, firstTreeOriginalFastVectors, tupleColour,
    tuplePos, quarticLeg_occ, quarticOwner_occ, legProbe]
  congr 1
  cases legPlus ℓ <;> simp

/-- **The tree bound for one tuple** (PROVEN): BBF + Gram–Hadamard for the quartic vertices at the
sample points `τ`, every external coordinate. -/
theorem coord_probeTupleCumulant_le (hc : 0 < c0) {L : ℝ} (hL : 1 ≤ L) {N : ℕ} (hN : 0 < N)
    (r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N) (T : Finset (Fin (2 * irDim c0 L))) :
    ENNReal.ofReal ‖(monomialBasis (irDim c0 L)).coord T (gaussianCovarianceJointCumulant
      (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)))‖ ≤
      ENNReal.ofReal (P.probeLegConst c0 ^ (4 * (r + 1))) *
        ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
            (vertexSupport N (τ (firstTreeLabelledParent S j))) (vertexSupport N (τ j.succ)) := by
  have hL0 : L ≠ 0 := by positivity
  set B := (c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0))
  have hB : 0 ≤ B := by
    have := P.sqrtDisc_pos; positivity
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
    (weight := fun U => if U = T then 1 else 0)
    (hweight := fun U => by split_ifs <;> norm_num)
    (leg := fun _ _ => 1) (external := fun _ => (c0 / Real.pi + 5) ^ 2)
    (he := fun _ => by positivity)
    (hcover := fun E h f => by
      simp only [Finset.prod_const_one]
      split_ifs <;> norm_num)
    (hleg := fun o => by
      simp only [mul_one]
      exact sum_norm_legExternal_le c0 hc hL N _ _)
    (hlegnonneg := fun o => Finset.sum_nonneg fun x _ => by positivity)
  rw [quarticFamily_insertion c0 L τ] at hmain
  have hlhs : (∑ U : Finset (Fin (2 * irDim c0 L)), ENNReal.ofReal
      (‖(monomialBasis (irDim c0 L)).coord U (gaussianCovarianceJointCumulant
        (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)))‖ *
          if U = T then 1 else 0)) =
      ENNReal.ofReal ‖(monomialBasis (irDim c0 L)).coord T (gaussianCovarianceJointCumulant
        (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)))‖ := by
    rw [Finset.sum_eq_single T]
    · simp
    · intro U _ hU; simp [hU]
    · simp
  rw [hlhs] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  have hsq : ∀ x : CorrectGramSpace, ‖x‖ ^ 2 ≤ B → max 1 ‖x‖ ≤
      max 1 (Real.sqrt B) := fun x hx =>
    max_le_max le_rfl (Real.le_sqrt_of_sq_le hx)
  have hA : ∀ o : Fin (4 * (r + 1)), 0 ≤ (c0 / Real.pi + 5) ^ 2 +
      (if tupleColour o then max 1 ‖P.probeGramU c0 L N (probeEquiv N (tuplePos τ o))‖
        else max 1 ‖P.probeGramV c0 L N (probeEquiv N (tuplePos τ o))‖) ∧
      (c0 / Real.pi + 5) ^ 2 +
      (if tupleColour o then max 1 ‖P.probeGramU c0 L N (probeEquiv N (tuplePos τ o))‖
        else max 1 ‖P.probeGramV c0 L N (probeEquiv N (tuplePos τ o))‖) ≤ P.probeLegConst c0 := by
    intro o
    refine ⟨by split_ifs <;> positivity, ?_⟩
    unfold probeLegConst
    refine add_le_add le_rfl ?_
    split_ifs
    · exact hsq _ (P.norm_probeGramU_sq_le c0 hc hL _)
    · exact hsq _ (P.norm_probeGramV_sq_le c0 hc hL _)
  calc ∏ o : Fin (4 * (r + 1)), ((c0 / Real.pi + 5) ^ 2 +
      (if tupleColour o then max 1 ‖P.probeGramU c0 L N (probeEquiv N (tuplePos τ o))‖
        else max 1 ‖P.probeGramV c0 L N (probeEquiv N (tuplePos τ o))‖))
      ≤ ∏ _o : Fin (4 * (r + 1)), P.probeLegConst c0 :=
        Finset.prod_le_prod₀ (fun o _ => (hA o).1) (fun o _ => (hA o).2)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end GMT20Parameters

end TiltedIsing.Impl.Reference
