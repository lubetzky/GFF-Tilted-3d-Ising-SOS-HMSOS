-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusBalance
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTranslation
import Mathlib.Tactic

/-! # Antisymmetry (root fixed): the coefficient family and its UV limit

The coefficient family is the
signed permutation average `referenceUV_symmetrizeCoefficient`. Relabelling
the word by `σ` and moving the anchor with it multiplies the coefficient by
`sign σ` and permutes the coordinates
(`referenceUV_symmetrizeCoefficient_perm`, `referenceUV_torusCoefficient_perm`).
For a permutation fixing the root leg `0`, the anchor does not move, and
every ultraviolet limit with the geometric limit clause inherits the same
identity (`referenceUV_limit_perm_of_geometric`,
`referenceTorus_uvLimit_perm_of_limit`): the Steiner weight is invariant
under relabelling and a coordinate permutation is a measurable equivalence.

Permutations moving the root are NOT treated here (they need the signed
wrap re-anchoring `referenceUV_torusCoefficient_wrapReanchor` in the limit
and the identification of the leg twists with the antiperiodic sign).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem vmap_map'' {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : VectorMeasure X ℂ) {f : X → Y} {g : Y → Z} (hf : Measurable f)
    (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) := by
  ext A hA
  rw [VectorMeasure.map_apply _ hg hA, VectorMeasure.map_apply _ hf (hg hA),
    VectorMeasure.map_apply _ (hg.comp hf) hA]
  rfl

private theorem measurable_comp_perm {I : Type*} (e : I ≃ I) :
    Measurable fun x : I → ℝ × ℝ => x ∘ e :=
  Measurable.of_eval fun i => measurable_pi_apply (e i)

/-- **Relabelling the coefficient family.** Moving the word by `σ` and the
anchor with it multiplies the symmetrized coefficient by `sign σ` and
permutes the coordinates. -/
theorem referenceUV_symmetrizeCoefficient_perm {f q : ℕ}
    (W : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (σ : Equiv.Perm (Fin f))
    (j : Fin f ⊕ Fin q) :
    referenceUV_symmetrizeCoefficient W χ (α ∘ σ.symm) (σ.sumCongr (Equiv.refl _) j) =
      (σ.sign : ℂ) • (referenceUV_symmetrizeCoefficient W χ α j).map
        (fun x => x ∘ (σ.sumCongr (Equiv.refl (Fin q))).symm) := by
  classical
  set eσ := σ.sumCongr (Equiv.refl (Fin q))
  have hR : Measurable fun x : (Fin f ⊕ Fin q) → ℝ × ℝ => x ∘ eσ.symm :=
    measurable_comp_perm _
  unfold referenceUV_symmetrizeCoefficient
  rw [VectorMeasure.map_smul, smul_comm]
  congr 1
  let Φ := VectorMeasure.mapGm (M := ℂ) (fun x : (Fin f ⊕ Fin q) → ℝ × ℝ => x ∘ eσ.symm)
  have hΦ (ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
      ν.map (fun x => x ∘ eσ.symm) = Φ ν := rfl
  rw [hΦ, map_sum, Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight σ⁻¹)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← hΦ, VectorMeasure.map_smul, smul_smul]
  simp only [Equiv.coe_mulRight]
  have hsign : (((ρ * σ⁻¹).sign : ℤ) : ℂ) = (σ.sign : ℂ) * (ρ.sign : ℂ) := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
    push_cast
    ring
  have hword : α ∘ σ.symm ∘ ⇑(ρ * σ⁻¹).symm = α ∘ ⇑ρ.symm := by
    funext i
    simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]
  have hanchor : ((ρ * σ⁻¹).sumCongr t) (eσ j) = (ρ.sumCongr t) j := by
    rcases j with i | i <;> simp [eσ, Equiv.Perm.mul_def]
  have hcomp : (fun x : (Fin f ⊕ Fin q) → ℝ × ℝ => x ∘ ⇑((ρ * σ⁻¹).sumCongr t)) =
      (fun x => x ∘ eσ.symm) ∘ (fun x => x ∘ ⇑(ρ.sumCongr t)) := by
    funext x i
    rcases i with i | i <;> simp [eσ, Equiv.Perm.mul_def]
  rw [show ((σ.sign : ℤ) : ℂ) = (σ.sign : ℂ) from rfl, hsign]
  rw [show (α ∘ σ.symm) ∘ ⇑(ρ * σ⁻¹).symm = α ∘ ⇑ρ.symm from hword, hanchor, hcomp,
    ← vmap_map'' _ (measurable_comp_perm _) hR]

/-- The actual alternating reference coefficient, relabelled by `σ` with the
anchor moved along. -/
theorem referenceUV_torusCoefficient_perm {r q f : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (σ : Equiv.Perm (Fin f))
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ (α ∘ σ.symm) M h n
        (σ.sumCongr (Equiv.refl _) j) =
      (σ.sign : ℂ) • (referenceUV_torusCoefficient (r := r) L hL v χ α M h n j).map
        (fun x => x ∘ (σ.sumCongr (Equiv.refl (Fin q))).symm) :=
  referenceUV_symmetrizeCoefficient_perm _ χ α σ j

/-- The torus Steiner weight is invariant under a relabelling of the legs. -/
theorem referenceUV_torusSteinerWeight_comp_equiv {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (e : I ≃ I) (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ (x ∘ e) = referenceUV_torusSteinerWeight L κ x := by
  classical
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  congr 2
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨e i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨e.symm i, by simpa using hi⟩

/-- **Limits inherit a unitary relabelling.** If `W'_N = c • (W_N).map R`
with `‖c‖ = 1` and `R` a measurable equivalence preserving the weight, then
any two geometric limits satisfy `μ' = c • μ.map R`. -/
theorem referenceUV_limit_perm_of_geometric {X : Type*} [MeasurableSpace X]
    (w : X → ℝ≥0∞) (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) (R : X ≃ᵐ X)
    (hwR : ∀ x, w (R x) = w x) (c : ℂ) (hc : ‖c‖ = 1)
    (W W' : ℕ → VectorMeasure X ℂ) (hW : ∀ N, W' N = c • (W N).map R)
    (μ μ' : VectorMeasure X ℂ) (C C' : ℝ≥0∞) (hC : C ≠ ⊤) (hC' : C' ≠ ⊤)
    (hμ : ∀ N, (∫⁻ x, w x ∂(μ - W N).variation) ≤ C * (3 / 4 : ℝ≥0∞) ^ N)
    (hμ' : ∀ N, (∫⁻ x, w x ∂(μ' - W' N).variation) ≤ C' * (3 / 4 : ℝ≥0∞) ^ N) :
    μ' = c • μ.map R := by
  have hzero := referenceUV_eq_zero_of_geometric_weighted (μ' - c • μ.map R) w hw1 (C' + C)
    (ENNReal.add_ne_top.2 ⟨hC', hC⟩) (fun N => by
      have hsplit : μ' - c • μ.map R = (μ' - W' N) + c • ((W N - μ).map R) := by
        rw [hW N]
        have hmap : (W N - μ).map R = (W N).map R - μ.map R := by
          change VectorMeasure.mapGm (M := ℂ) R (W N - μ) = _
          rw [map_sub]; rfl
        rw [hmap, smul_sub]
        abel
      rw [hsplit]
      have hvar : (μ' - W' N + c • (W N - μ).map R).variation ≤
          (μ' - W' N).variation + ((μ - W N).variation).map R := by
        refine VectorMeasure.variation_add_le.trans (add_le_add le_rfl ?_)
        rw [VectorMeasure.variation_smul]
        have hc' : ‖c‖₊ = 1 := by ext; simpa using hc
        rw [hc', one_smul]
        refine VectorMeasure.variation_map_le.trans ?_
        rw [← VectorMeasure.variation_neg, neg_sub]
      calc (∫⁻ x, w x ∂(μ' - W' N + c • (W N - μ).map R).variation)
          ≤ ∫⁻ x, w x ∂((μ' - W' N).variation + ((μ - W N).variation).map R) :=
            lintegral_mono' hvar le_rfl
        _ = (∫⁻ x, w x ∂(μ' - W' N).variation) + ∫⁻ x, w x ∂(μ - W N).variation := by
            rw [lintegral_add_measure, lintegral_map hw R.measurable]
            simp only [hwR]
        _ ≤ C' * (3 / 4 : ℝ≥0∞) ^ N + C * (3 / 4 : ℝ≥0∞) ^ N := add_le_add (hμ' N) (hμ N)
        _ = (C' + C) * (3 / 4 : ℝ≥0∞) ^ N := by ring)
  exact sub_eq_zero.mp hzero

/-- **Root-fixing antisymmetry of the UV-limit family.** Any family `μ`
satisfying the lattice limit clause of the marks
(`referenceTorus_initialMarks_irrelevant_gaussian`) is antisymmetric under
every relabelling `σ` of the legs that fixes the root leg `0`:
`μ f (α ∘ σ⁻¹) r = sign σ • (μ f α r).map (· ∘ σ⁻¹)`. -/
theorem referenceTorus_uvLimit_perm_of_limit
    (t : ℕ) (L : ℝ) (hL : 0 < L) [Fact (0 < (2 : ℝ) ^ t * L)] (hL' : 0 < (2 : ℝ) ^ t * L)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (bound : ℕ → ℕ → ℝ≥0∞) (hbound : ∀ f r, bound f r ≠ ⊤)
    (hlim : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      let W := referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
        (referenceUV_latticePotential L hL t v) (Fin.elim0 : Fin 0 → Bool) α N (-(t : ℤ)) N j
      (∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) κ x ∂(μ f α r - W).variation) ≤
        bound f r * (3 / 4 : ℝ≥0∞) ^ N)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r : ℕ)
    (σ : Equiv.Perm (Fin f)) (hσ : σ ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    μ f (α ∘ σ.symm) r = (σ.sign : ℂ) • (μ f α r).map
      (fun x => x ∘ (σ.sumCongr (Equiv.refl (Fin 0))).symm) := by
  classical
  have : Nonempty (Fin f ⊕ Fin 0) := ⟨Sum.inl ⟨0, by omega⟩⟩
  let e : (Fin f ⊕ Fin 0) ≃ (Fin f ⊕ Fin 0) := (σ.sumCongr (Equiv.refl (Fin 0))).symm
  let R : ((Fin f ⊕ Fin 0) → ℝ × ℝ) ≃ᵐ ((Fin f ⊕ Fin 0) → ℝ × ℝ) :=
    { toEquiv := e.arrowCongr (Equiv.refl _) |>.symm.trans (Equiv.refl _)
      measurable_toFun := by
        apply Measurable.of_eval; intro i; exact measurable_pi_apply _
      measurable_invFun := by
        apply Measurable.of_eval; intro i; exact measurable_pi_apply _ }
  have hRapply (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : R x = x ∘ e := by
    funext i; simp [R, e, Equiv.arrowCongr]
  have h0 : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f + 0)) : Fin f ⊕ Fin 0) =
      Sum.inl ⟨0, by omega⟩ := finSumFinEquiv_symm_apply_castAdd ⟨0, by omega⟩
  have hj : (σ.sumCongr (Equiv.refl (Fin 0))) (finSumFinEquiv.symm ⟨0, by omega⟩) =
      finSumFinEquiv.symm ⟨0, by omega⟩ := by
    rw [h0, Equiv.sumCongr_apply, Sum.map_inl, hσ]
  have key := referenceUV_limit_perm_of_geometric
    (referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) κ)
    (referenceUV_torusSteinerWeight_measurable _ _)
    (referenceUV_torusSteinerWeight_one_le _ _ hκ) R
    (fun x => by rw [hRapply]; exact referenceUV_torusSteinerWeight_comp_equiv _ _ e x)
    (σ.sign : ℂ) (by rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h])
    (fun N => referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
        (referenceUV_latticePotential L hL t v) (Fin.elim0 : Fin 0 → Bool) α N (-(t : ℤ)) N
        (finSumFinEquiv.symm ⟨0, by omega⟩))
    (fun N => referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
        (referenceUV_latticePotential L hL t v) (Fin.elim0 : Fin 0 → Bool) (α ∘ σ.symm) N
        (-(t : ℤ)) N (finSumFinEquiv.symm ⟨0, by omega⟩))
    (fun N => by
      have h := referenceUV_torusCoefficient_perm (r := r+1) ((2 : ℝ) ^ t * L) hL'
        (referenceUV_latticePotential L hL t v) (Fin.elim0 : Fin 0 → Bool) α σ N (-(t : ℤ)) N
        (finSumFinEquiv.symm ⟨0, by omega⟩)
      rw [hj] at h
      rw [h]
      congr 1)
    (μ f α r) (μ f (α ∘ σ.symm) r) (bound f r) (bound f r) (hbound f r) (hbound f r)
    (fun N => hlim f hf α r N) (fun N => hlim f hf (α ∘ σ.symm) r N)
  rw [key]
  congr 1

/-- Mapping the second factor of the root product by a measurable map is
mapping the product by `id × E`. -/
theorem referenceTorus_prod_map_right (L : ℝ) [Fact (0 < L)] {Y : Type*} [MeasurableSpace Y]
    (μ : VectorMeasure Y ℂ) [IsFiniteMeasure μ.variation] (E : Y → Y) (hE : Measurable E) :
    let ν := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)
    ν.prod (μ.map E) (ContinuousLinearMap.mul ℝ ℂ) =
      (ν.prod μ (ContinuousLinearMap.mul ℝ ℂ)).map (Prod.map id E) := by
  intro ν
  have hP : Measurable (Prod.map (id : ReferenceUVSquareTorus L → _) E) :=
    measurable_id.prodMap hE
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro s t hs ht
  rw [VectorMeasure.map_apply _ hP (hs.prod ht), VectorMeasure.map_apply _ hE ht]
  have hpre : Prod.map (id : ReferenceUVSquareTorus L → _) E ⁻¹' (s ×ˢ t) = s ×ˢ (E ⁻¹' t) := by
    ext z; simp
  rw [hpre, VectorMeasure.prod_apply]

/-- **Root-fixing relabelling of the unpinned kernel.** Permuting the legs
by `e` with `e 0 = 0` — twists, classes and relative coordinates together —
does not change the unpinned quotient kernel. -/
theorem referenceTorus_twistedMarkFull_perm
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (τ : Fin (n + 1) → AddChar Γ ℂ)
    (k : ℝ × ℝ → ℂ) (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (e : Equiv.Perm (Fin (n + 1))) (he : e 0 = 0) (y : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) :
    referenceTorus_twistedMarkFull L Γ (τ ∘ e) k (μ.map fun x => x ∘ e) (y ∘ e) =
      referenceTorus_twistedMarkFull L Γ τ k μ y := by
  set E : (Fin (n + 1) → ℝ × ℝ) → (Fin (n + 1) → ℝ × ℝ) := fun x => x ∘ e
  have hE : Measurable E := Measurable.of_eval fun i => measurable_pi_apply (e i)
  let eE : (Fin (n + 1) → ℝ × ℝ) ≃ᵐ (Fin (n + 1) → ℝ × ℝ) :=
    { toEquiv := (e.arrowCongr (Equiv.refl (ℝ × ℝ))).symm
      measurable_toFun := Measurable.of_eval fun i => measurable_pi_apply _
      measurable_invFun := Measurable.of_eval fun i => measurable_pi_apply _ }
  have heE : ⇑eE = E := by
    funext x i; simp [eE, E, Equiv.arrowCongr]
  have hemb : MeasurableEmbedding (Prod.map (id : ReferenceUVSquareTorus L → _) E) := by
    rw [← heE]
    exact ((MeasurableEquiv.refl _).prodCongr eE).measurableEmbedding
  unfold referenceTorus_twistedMarkFull
  rw [referenceTorus_prod_map_right L μ E hE, hemb.integral_map_vectorMeasure]
  congr 1
  funext z
  have hleg (i : Fin (n + 1)) :
      referenceTorus_legPosition L (Prod.map id E z) i =
        referenceTorus_legPosition L z (e i) := by
    unfold referenceTorus_legPosition
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [he]
    · have hj : e j.succ ≠ 0 := fun h => Fin.succ_ne_zero j (e.injective (h.trans he.symm))
      obtain ⟨m, hm⟩ := Fin.exists_succ_eq.mpr hj
      simp only [Fin.cons_succ, Prod.map_snd, E, Function.comp, ← hm]
  simp only [Function.comp, hleg]
  exact Equiv.prod_comp e
    (fun i => referenceUV_torusTwistedSamplingRow Γ (fun b => τ i b) k
      (referenceTorus_legPosition L z i) (y i))

/-- A real scalar on the pinned measure comes out of the unpinned kernel. -/
theorem referenceTorus_twistedMarkFull_smul
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (τ : Fin (n + 1) → AddChar Γ ℂ)
    (k : ℝ × ℝ → ℂ) (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (c : ℝ) (y : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) :
    referenceTorus_twistedMarkFull L Γ τ k ((c : ℂ) • μ) y =
      (c : ℂ) * referenceTorus_twistedMarkFull L Γ τ k μ y := by
  set ν := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)
  have hreal : ((c : ℂ) • μ) = c • μ := by
    ext s _
    simp [Complex.real_smul]
  have hprod : ν.prod (c • μ) (ContinuousLinearMap.mul ℝ ℂ) =
      c • ν.prod μ (ContinuousLinearMap.mul ℝ ℂ) := by
    apply VectorMeasure.prod_eq_of_forall_apply_prod
    intro s t hs ht
    rw [smul_apply, VectorMeasure.prod_apply, smul_apply]
    simp only [ContinuousLinearMap.mul_apply', Complex.real_smul]
    ring
  unfold referenceTorus_twistedMarkFull
  rw [hreal, hprod, VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]

/-- **Root-fixing antisymmetry of the unpinned kernel.** If the pinned
measure of the relabelled word is `sign σ • μ.map (· ∘ e)` (which is what
`referenceTorus_uvLimit_perm_of_limit` proves for the UV-limit family), then
`Full(τ ∘ e, μ', y ∘ e) = sign σ · Full(τ, μ, y)` for every `e` fixing the root. -/
theorem referenceTorus_twistedMarkFull_antisymm_of_perm
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (τ : Fin (n + 1) → AddChar Γ ℂ)
    (k : ℝ × ℝ → ℂ) (μ μ' : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] (e : Equiv.Perm (Fin (n + 1))) (he : e 0 = 0)
    (hμ' : μ' = (e.sign : ℂ) • μ.map fun x => x ∘ e) (y : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) :
    referenceTorus_twistedMarkFull L Γ (τ ∘ e) k μ' (y ∘ e) =
      (e.sign : ℂ) * referenceTorus_twistedMarkFull L Γ τ k μ y := by
  have hfin : IsFiniteMeasure (μ.map fun x => x ∘ e).variation :=
    isFiniteMeasure_of_le (μ.variation.map fun x => x ∘ e) VectorMeasure.variation_map_le
  have hs : ((e.sign : ℤ) : ℂ) = (((e.sign : ℤ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hμ', show ((e.sign : ℂ)) = (((e.sign : ℤ) : ℝ) : ℂ) from hs,
    referenceTorus_twistedMarkFull_smul, referenceTorus_twistedMarkFull_perm L Γ τ k μ e he]

end TiltedIsing.Impl.RG
