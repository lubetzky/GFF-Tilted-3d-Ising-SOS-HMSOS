-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalRootedBound
public import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import Mathlib.Tactic

/-!
# The first-step cumulant of one tuple through formal external legs

For one tuple `τ` of `r + 1` sample points, the cumulant of the probe vertices
`Π_ℓ (ξ_ℓ(x_{τ_i}) + φ_ℓ(x_{τ_i}))` depends on the volume `L` only through the `2(r+1) × 2(r+1)`
covariance of the integrated probes at `τ` and through the external legs. Replacing each external
leg by its own formal generator (one per occurrence) gives a fixed element
`formalCumulant r C` of a fixed exterior algebra, a polynomial in the local covariance `C`; the
actual cumulant is its image under the linear map sending each formal generator to the actual leg
(`probeTupleCumulant_eq_formal`). This separates the propagators, which converge as `L → ∞`
(`GMT17PureLocalImageComparison`), from the explicit leg phases `L^{-2} e^{± i p·x}`. It is the
position-space form of the Feynman expansion used in GMT20 App. B (A. Giuliani, V. Mastropietro,
F. L. Toninelli, arXiv:1904.07526) and GMT17 §6.1 (arXiv:1406.7710).

## Statement

* `probeTupleCumulant_eq_formal` (PROVEN): `κ_{probeCovariance}(probeVertex ∘ τ) =
  map (tupleExternalMap τ) (formalCumulant r (localCovariance τ))`.
* `sum_norm_coord_formalCumulant_le` (PROVEN, `0 < c₀`, `L ≥ 1`): the `ℓ¹` norm over all formal
  coordinates is at most `A_1^{4(r+1)} Σ_trees Π_lines 2k` (`A_1 = rootedLegConst c0 1`, the
  BBF + Gram–Hadamard bound with unit legs).
* `continuous_coord_formalCumulant` (PROVEN): every formal coordinate is continuous in `C`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- External maps commute with occurrence insertions. -/
theorem GaussianOccurrenceFamily.map_insertion {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (a : GaussianOccurrenceFamily V N) {M M' : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup M'] [Module ℂ M'] (G : M →ₗ[ℂ] M') (v : Fin N → M) (i : V) :
    ExteriorAlgebra.map G (a.insertion v i) = a.insertion (G ∘ v) i := by
  simp only [GaussianOccurrenceFamily.insertion, map_list_prod, List.map_map, Function.comp_def,
    ExteriorAlgebra.map_apply_ι]

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-! ### Local probes and formal legs -/

/-- Number of local probe sites `(i, ω)` of `r + 1` vertices. -/
noncomputable def locDim (r : ℕ) : ℕ := Fintype.card (Fin (r + 1) × ℤˣ)

/-- An enumeration of the local probe sites. -/
noncomputable def locEquiv (r : ℕ) : Fin (r + 1) × ℤˣ ≃ Fin (locDim r) := Fintype.equivFin _

/-- The local probe of an occurrence: its vertex and the chirality of its leg. -/
noncomputable def locLabel (r : ℕ) (o : Fin (4 * (r + 1))) : Fin (locDim r) :=
  locEquiv r (quarticOwner r o, legChir (quarticLeg o))

/-- The formal external generator of an occurrence. -/
def occIdx (r : ℕ) (o : Fin (4 * (r + 1))) : Fin (2 * (2 * (r + 1))) := Fin.cast (by ring) o

/-- The occurrence of a formal external generator. -/
def occOf (r : ℕ) (x : Fin (2 * (2 * (r + 1)))) : Fin (4 * (r + 1)) := Fin.cast (by ring) x

theorem occOf_occIdx (r : ℕ) (o : Fin (4 * (r + 1))) : occOf r (occIdx r o) = o := Fin.ext rfl

/-- The formal vertex `Π_ℓ (ξ_ℓ(i) + ε_{4i+ℓ})` with local probes and one formal leg per
occurrence. -/
noncomputable def formalVertex (r : ℕ) (i : Fin (r + 1)) :
    GaussianExternalAlgebra (locDim r) (2 * (r + 1)) :=
  (quarticFamily r).insertion (firstTreeOriginalFastVectors tupleColour (locLabel r) (locLabel r) +
    fun o => ((0 : GeneratorSpace (locDim r)),
      (Pi.single (occIdx r o) 1 : GeneratorSpace (2 * (r + 1))))) i

/-- The formal cumulant: the joint cumulant of the formal vertices at local covariance `C`. -/
noncomputable def formalCumulant (r : ℕ) (C : Matrix (Fin (locDim r)) (Fin (locDim r)) ℂ) :
    Grassmann.Algebra (2 * (r + 1)) :=
  gaussianCovarianceJointCumulant C (formalVertex r)

/-- Every formal coordinate is continuous in the local covariance (PROVEN). -/
theorem continuous_coord_formalCumulant (r : ℕ) (S : Finset (Fin (2 * (2 * (r + 1))))) :
    Continuous fun C : Matrix (Fin (locDim r)) (Fin (locDim r)) ℂ =>
      (monomialBasis _).coord S (formalCumulant r C) :=
  coordContinuous_jointCumulant (formalVertex r) S

/-! ### The tuple -/

/-- The global probe site of a local probe at the tuple `τ`. -/
noncomputable def locGlobal {N : ℕ} (r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N)
    (p : Fin (locDim r)) : ProbeSite N :=
  (τ ((locEquiv r).symm p).1, ((locEquiv r).symm p).2)

theorem locGlobal_locLabel {N : ℕ} (r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N)
    (o : Fin (4 * (r + 1))) : locGlobal r τ (locLabel r o) = tuplePos τ o := by
  simp [locGlobal, locLabel, tuplePos]

/-- The local covariance of the tuple `τ`: the probe covariance between its probe sites. -/
noncomputable def localCovariance (L : ℝ) (N r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N) :
    Matrix (Fin (locDim r)) (Fin (locDim r)) ℂ :=
  fun p p' => P.probeCovariance c0 L N (probeEquiv N (locGlobal r τ p))
    (probeEquiv N (locGlobal r τ p'))

/-- The inclusion of the local probes of `τ` into the global probes. -/
noncomputable def locEmbed {N : ℕ} (r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N) :
    Fin (locDim r) → Fin (probeDim N) → ℂ :=
  fun p a => if a = probeEquiv N (locGlobal r τ p) then 1 else 0

/-- The external map of `τ`: the formal leg of an occurrence goes to its actual leg
`φ_ℓ(x_{τ_i})`. -/
noncomputable def tupleExternalMap (L : ℝ) (N r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N) :
    GeneratorSpace (2 * (r + 1)) →ₗ[ℂ] GeneratorSpace (irDim c0 L) :=
  (Pi.basisFun ℂ (Fin (2 * (2 * (r + 1))))).constr ℂ fun x =>
    legExternal c0 L N (quarticLeg (occOf r x)) (τ (quarticOwner r (occOf r x)))

theorem tupleExternalMap_single (L : ℝ) (N r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N)
    (o : Fin (4 * (r + 1))) :
    tupleExternalMap c0 L N r τ (Pi.single (occIdx r o) 1) =
      legExternal c0 L N (quarticLeg o) (τ (quarticOwner r o)) := by
  rw [show (Pi.single (occIdx r o) (1 : ℂ) : GeneratorSpace (2 * (r + 1))) =
      Pi.basisFun ℂ (Fin (2 * (2 * (r + 1)))) (occIdx r o) from
    (Pi.basisFun_apply ℂ _ _).symm, tupleExternalMap, Module.Basis.constr_basis, occOf_occIdx]

theorem locEmbed_black {N : ℕ} (r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N) (p : Fin (locDim r)) :
    firstStepGaussianLinearGeneratorMap (locEmbed r τ) (locEmbed r τ) (blackVector p) =
      blackVector (probeEquiv N (locGlobal r τ p)) := by
  rw [firstStepGaussianLinearGeneratorMap_black]
  simp [locEmbed, ite_smul]

theorem locEmbed_white {N : ℕ} (r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N) (p : Fin (locDim r)) :
    firstStepGaussianLinearGeneratorMap (locEmbed r τ) (locEmbed r τ) (whiteVector p) =
      whiteVector (probeEquiv N (locGlobal r τ p)) := by
  rw [firstStepGaussianLinearGeneratorMap_white]
  simp [locEmbed, ite_smul]

theorem localCovariance_eq_pullback (L : ℝ) (N r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N) :
    (Matrix.of fun p p' => ∑ a, ∑ b, locEmbed r τ p a * P.probeCovariance c0 L N a b *
      locEmbed r τ p' b) = P.localCovariance c0 L N r τ := by
  ext p p'
  simp [locEmbed, localCovariance]

/-- The probe vertices are the images of the formal vertices. -/
theorem probeVertex_eq_map_formalVertex (L : ℝ) (N r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N)
    (i : Fin (r + 1)) :
    probeVertex c0 L N (τ i) = ExteriorAlgebra.map
      ((firstStepGaussianLinearGeneratorMap (locEmbed r τ) (locEmbed r τ)).prodMap
        (tupleExternalMap c0 L N r τ)) (formalVertex r i) := by
  have h := congrFun (quarticFamily_insertion c0 L τ) i
  rw [← h, formalVertex, GaussianOccurrenceFamily.map_insertion]
  congr 1
  funext o
  simp only [Function.comp_apply, Pi.add_apply, firstTreeOriginalFastVectors, Prod.mk_add_mk,
    add_zero, zero_add, LinearMap.prodMap_apply, tupleExternalMap_single]
  refine Prod.ext ?_ rfl
  by_cases hc : tupleColour o = true
  · simp only [hc, ite_true, locEmbed_black, locGlobal_locLabel]
  · simp only [hc, Bool.false_eq_true, ite_false, locEmbed_white, locGlobal_locLabel]

/-- **The tuple cumulant through formal legs** (PROVEN). -/
theorem probeTupleCumulant_eq_formal (L : ℝ) (N r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N) :
    gaussianCovarianceJointCumulant (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)) =
      ExteriorAlgebra.map (tupleExternalMap c0 L N r τ)
        (formalCumulant r (P.localCovariance c0 L N r τ)) := by
  set F : GeneratorSpace (locDim r) →ₗ[ℂ] GeneratorSpace (probeDim N) :=
    firstStepGaussianLinearGeneratorMap (locEmbed r τ) (locEmbed r τ)
  set M := tupleExternalMap c0 L N r τ
  have hsplit : (F.prodMap M) = (F.prodMap (LinearMap.id : GeneratorSpace (irDim c0 L) →ₗ[ℂ] _)).comp
      ((LinearMap.id : GeneratorSpace (locDim r) →ₗ[ℂ] _).prodMap M) := by
    apply LinearMap.ext; intro x; simp
  have hv : (fun i => probeVertex c0 L N (τ i)) = fun i => ExteriorAlgebra.map
      (F.prodMap (LinearMap.id : GeneratorSpace (irDim c0 L) →ₗ[ℂ] _))
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace (locDim r) →ₗ[ℂ] _).prodMap M)
        (formalVertex r i)) := by
    funext i
    rw [probeVertex_eq_map_formalVertex c0 L N r τ i, hsplit, ← ExteriorAlgebra.map_comp_map]
    rfl
  rw [hv, referenceUV_covarianceCumulant_linear, P.localCovariance_eq_pullback c0 L N r τ,
    gaussianCovarianceJointCumulant_map_external]
  rfl

/-- **The `ℓ¹` tree bound of the formal cumulant** (PROVEN): BBF + Gram–Hadamard with unit
formal legs. -/
theorem sum_norm_coord_formalCumulant_le (hc : 0 < c0) {L : ℝ} (hL : 1 ≤ L) {N : ℕ}
    (hN : 0 < N) (r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N) :
    ENNReal.ofReal (∑ S, ‖(monomialBasis _).coord S
        (formalCumulant r (P.localCovariance c0 L N r τ))‖) ≤
      ENNReal.ofReal (P.rootedLegConst c0 1 ^ (4 * (r + 1))) *
        ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
            (vertexSupport N (τ (firstTreeLabelledParent S j))) (vertexSupport N (τ j.succ)) := by
  classical
  have hL0 : L ≠ 0 := by positivity
  set B := (c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0))
  have hcov : ∀ o o' : Fin (4 * (r + 1)), P.localCovariance c0 L N r τ (locLabel r o)
      (locLabel r o') = P.probeCovariance c0 L N (probeEquiv N (tuplePos τ o))
        (probeEquiv N (tuplePos τ o')) := by
    intro o o'
    simp only [localCovariance, locGlobal_locLabel]
  have hmain := firstTreeAllChoices_weighted_support_bound (C := P.localCovariance c0 L N r τ)
    (family := quarticFamily r) (colour := tupleColour)
    (b := locLabel r) (w := locLabel r)
    (e := fun o => (Pi.single (occIdx r o) 1 : GeneratorSpace (2 * (r + 1))))
    (u := fun o => P.probeGramU c0 L N (probeEquiv N (tuplePos τ o)))
    (v := fun o => P.probeGramV c0 L N (probeEquiv N (tuplePos τ o)))
    (heven := fun i => by simp only [quarticFamily_words, List.length_ofFn]; exact ⟨2, rfl⟩)
    (hgram := fun i j _ _ => by rw [hcov]; exact P.probeCovariance_eq_inner c0 hL0 hN _ _)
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
    (hC := fun i j _ _ => by
      rw [hcov]; exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _)))
    (weight := fun _ => 1) (hweight := fun _ => zero_le_one)
    (leg := fun _ _ => 1) (external := fun _ => 1)
    (he := fun _ => zero_le_one)
    (hcover := fun E h f => by simp)
    (hleg := fun o => by
      rw [Finset.sum_eq_single (occIdx r o)]
      · simp
      · intro b _ hb; simp [hb]
      · simp)
    (hlegnonneg := fun o => Finset.sum_nonneg fun x _ => by positivity)
  have hlhs : (∑ U : Finset (Fin (2 * (2 * (r + 1)))), ENNReal.ofReal
      (‖(monomialBasis _).coord U (gaussianCovarianceJointCumulant (P.localCovariance c0 L N r τ)
        ((quarticFamily r).insertion (firstTreeOriginalFastVectors tupleColour (locLabel r)
          (locLabel r) + fun o => ((0 : GeneratorSpace (locDim r)),
            (Pi.single (occIdx r o) 1 : GeneratorSpace (2 * (r + 1)))))))‖ * 1)) =
      ENNReal.ofReal (∑ S, ‖(monomialBasis _).coord S
        (formalCumulant r (P.localCovariance c0 L N r τ))‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [mul_one]
    rfl
  rw [hlhs] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  have hsq : ∀ x : CorrectGramSpace, ‖x‖ ^ 2 ≤ B → max 1 ‖x‖ ≤
      max 1 (Real.sqrt B) := fun x hx =>
    max_le_max le_rfl (Real.le_sqrt_of_sq_le hx)
  have hA : ∀ o : Fin (4 * (r + 1)), 0 ≤ (1 : ℝ) +
      (if tupleColour o then max 1 ‖P.probeGramU c0 L N (probeEquiv N (tuplePos τ o))‖
        else max 1 ‖P.probeGramV c0 L N (probeEquiv N (tuplePos τ o))‖) ∧
      (1 : ℝ) +
      (if tupleColour o then max 1 ‖P.probeGramU c0 L N (probeEquiv N (tuplePos τ o))‖
        else max 1 ‖P.probeGramV c0 L N (probeEquiv N (tuplePos τ o))‖) ≤
        P.rootedLegConst c0 1 := by
    intro o
    refine ⟨by split_ifs <;> positivity, ?_⟩
    unfold rootedLegConst
    rw [Nat.cast_one]
    refine add_le_add le_rfl ?_
    split_ifs
    · exact hsq _ (P.norm_probeGramU_sq_le c0 hc hL _)
    · exact hsq _ (P.norm_probeGramV_sq_le c0 hc hL _)
  calc ∏ o : Fin (4 * (r + 1)), ((1 : ℝ) +
      (if tupleColour o then max 1 ‖P.probeGramU c0 L N (probeEquiv N (tuplePos τ o))‖
        else max 1 ‖P.probeGramV c0 L N (probeEquiv N (tuplePos τ o))‖))
      ≤ ∏ _o : Fin (4 * (r + 1)), P.rootedLegConst c0 1 :=
        Finset.prod_le_prod₀ (fun o _ => (hA o).1) (fun o _ => (hA o).2)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end GMT20Parameters

end TiltedIsing.Impl.Reference
