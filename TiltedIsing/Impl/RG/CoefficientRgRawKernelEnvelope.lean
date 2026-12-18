-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepDatumSpatial

/-!
# Translation envelopes of source-dependent kernels (core (A), first step)

The raw source-dependent field kernels `δ_j(A)` of the source flow (§5.5.1 [`sec:bulk-sources`],
`prop:source-flow-bound`) are localized near the support of the source `A`; they are not
translation invariant, so their natural norm is the UNPINNED total norm `Σ_z W(z) |δ(z)|`
(sum over all positions, including global translations), not the anchored norm of the
translation-invariant jet kernels. The one-step spatial bound
`jetKernelOneStep_complete_spatial_bound(_at_anchor)` assumes translation covariance in norm,
`‖K i α (x + t)‖ = ‖K i α x‖`, and bounds the output through the PINNED input masses
`Σ_{y pinned} W(y) ‖K(y)‖`.

* is translation invariant in norm (`translationEnvelope_translate`), so it is an admissible input
 `K` of the bound;
* dominates `δ` and every translate of `δ` (`norm_translate_le_translationEnvelope`), which is
 what absorbs the global translation sum of a contraction into one input;
* has pinned input mass equal to the unpinned total norm of `δ` for translation-invariant
 nonnegative weights (`translationEnvelope_pinnedMass`), so the premises `hAs, hN` of the bound
 for the envelope are exactly the total-norm bound of `δ`.

The remaining steps of core (A) (the absorption of the global translation sum of the one-step
majorant into one envelope input, the raw one-step bound, GMT20 (6.132)–(6.133) with edge-source
endpoints, `prop:source-flow-bound`, `lem:marked-source-comparison`) are NOT in this file.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

variable {L X : Type*} [AddCommGroup X] {m : ℕ}

/-- **The translation envelope** of a kernel on `m` labelled positions:
`Env δ (α, x) = Σ_t ‖δ(α, x + t)‖`, as a (real) complex number. -/
noncomputable def translationEnvelope (δ : (Fin m → L) → (Fin m → X) → ℂ) :
    (Fin m → L) → (Fin m → X) → ℂ :=
  fun α x => ((∑' t : X, ‖δ α (fun j => x j + t)‖ : ℝ) : ℂ)

theorem translationEnvelope_norm (δ : (Fin m → L) → (Fin m → X) → ℂ) (α : Fin m → L)
    (x : Fin m → X) :
    ‖translationEnvelope δ α x‖ = ∑' t : X, ‖δ α (fun j => x j + t)‖ := by
  unfold translationEnvelope
  rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]

/-- The envelope is translation invariant in norm: the premise `hK` of the spatial bound. -/
theorem translationEnvelope_translate (δ : (Fin m → L) → (Fin m → X) → ℂ) (α : Fin m → L)
    (x : Fin m → X) (t : X) :
    ‖translationEnvelope δ α (fun j => x j + t)‖ = ‖translationEnvelope δ α x‖ := by
  rw [translationEnvelope_norm, translationEnvelope_norm]
  conv_rhs => rw [← (Equiv.addLeft t).tsum_eq]
  simp only [Equiv.coe_addLeft, add_assoc]

/-- The envelope dominates every translate of the kernel (where the translation sum converges). -/
theorem norm_translate_le_translationEnvelope (δ : (Fin m → L) → (Fin m → X) → ℂ)
    (α : Fin m → L) (x : Fin m → X)
    (hs : Summable fun t : X => ‖δ α (fun j => x j + t)‖) (t : X) :
    ‖δ α (fun j => x j + t)‖ ≤ ‖translationEnvelope δ α x‖ := by
  rw [translationEnvelope_norm]
  exact hs.le_tsum t fun _ _ => norm_nonneg _

/-- The envelope dominates the kernel. -/
theorem norm_le_translationEnvelope (δ : (Fin m → L) → (Fin m → X) → ℂ)
    (α : Fin m → L) (x : Fin m → X)
    (hs : Summable fun t : X => ‖δ α (fun j => x j + t)‖) :
    ‖δ α x‖ ≤ ‖translationEnvelope δ α x‖ := by
  simpa only [add_zero] using norm_translate_le_translationEnvelope δ α x hs 0

/-- Global translation of the positions of a labelled configuration. -/
def configTranslate (y : Fin m → L × X) (t : X) : Fin m → L × X :=
  fun j => ((y j).1, (y j).2 + t)

/-- Configurations are pinned configurations times a global translation. -/
def pinnedTranslationEquiv (p : Fin m) :
    {y : Fin m → L × X // (y p).2 = 0} × X ≃ (Fin m → L × X) where
  toFun u := configTranslate u.1.val u.2
  invFun z := (⟨configTranslate z (-(z p).2), by simp [configTranslate]⟩, (z p).2)
  left_inv := by
    rintro ⟨⟨y, hy⟩, t⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext j
      simp [configTranslate, hy]
    · simp [configTranslate, hy]
  right_inv := by
    intro z
    funext j
    simp [configTranslate]

/-- These are the premises `hAs, hN`
of the `jetKernelOneStep_complete_spatial_bound` for an envelope input. -/
theorem translationEnvelope_pinnedMass (δ : (Fin m → L) → (Fin m → X) → ℂ) (p : Fin m)
    (W : (Fin m → L × X) → ℝ) (hW0 : ∀ y, 0 ≤ W y)
    (hWt : ∀ y t, W (configTranslate y t) = W y)
    (hδ : Summable fun z : Fin m → L × X => W z * ‖δ (fun j => (z j).1) (fun j => (z j).2)‖) :
    Summable (fun y : {y : Fin m → L × X // (y p).2 = 0} =>
        W y.val * ‖translationEnvelope δ (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ∧
      (∑' y : {y : Fin m → L × X // (y p).2 = 0},
          W y.val * ‖translationEnvelope δ (fun j => (y.val j).1) (fun j => (y.val j).2)‖) =
        ∑' z : Fin m → L × X, W z * ‖δ (fun j => (z j).1) (fun j => (z j).2)‖ := by
  set f : (Fin m → L × X) → ℝ := fun z => W z * ‖δ (fun j => (z j).1) (fun j => (z j).2)‖
  set e := pinnedTranslationEquiv (L := L) (X := X) p
  have hprod : Summable (f ∘ e) := e.summable_iff.2 hδ
  have hfe : ∀ (y : {y : Fin m → L × X // (y p).2 = 0}) (t : X),
      (f ∘ e) (y, t) = W y.val * ‖δ (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖ := by
    intro y t
    simp only [Function.comp_apply, f, e, pinnedTranslationEquiv, Equiv.coe_fn_mk, hWt]
    rfl
  have hrow : ∀ y : {y : Fin m → L × X // (y p).2 = 0},
      W y.val * ‖translationEnvelope δ (fun j => (y.val j).1) (fun j => (y.val j).2)‖ =
        ∑' t : X, (f ∘ e) (y, t) := by
    intro y
    rw [translationEnvelope_norm, ← tsum_mul_left]
    exact tsum_congr fun t => (hfe y t).symm
  refine ⟨?_, ?_⟩
  · simp only [hrow]
    exact hprod.prod
  · simp only [hrow]
    rw [← hprod.tsum_prod' hprod.prod_factor]
    exact e.tsum_eq f

/-- Let the covariance `g` and the output weight be exactly translation
invariant, let `K' i₀ = translationEnvelope (K i₀)` for one input `i₀` whose translates are
summable, and let every other `K' i` dominate all translates of `K i` (for a translation-invariant
jet-kernel input take `K' i = K i`; for another raw input take its envelope,
`norm_translate_le_translationEnvelope`). Then the global translation sum of the complete
one-step majorant of `K` at `y` converges and is bounded by the majorant of `K'` at `y`:
`Σ_t M_K(y + t) ≤ M_{K'}(y)`. Summing over pinned `y` turns the unpinned output total of the raw
contraction into the pinned sum that `jetKernelOneStep_complete_spatial_bound` bounds for `K'`. -/
theorem jetKernelOneStepCompleteMajorant_translationSum_le
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (hg : ∀ (z z' : L × X) (t : X), g (z.1, z.2 + t) (z'.1, z'.2 + t) = g z z')
    (K K' : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (R : ℝ) (hR : 0 ≤ R) (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw0 : ∀ α x, 0 ≤ weight α x) (hwt : ∀ α x t, weight α (fun i => x i + t) = weight α x)
    (i₀ : Fin s) (hK' : K' i₀ = translationEnvelope (K i₀))
    (hdom : ∀ i, i ≠ i₀ → ∀ α x t, ‖K i α (fun j => x j + t)‖ ≤ ‖K' i α x‖)
    (hsum : ∀ (α : Fin (a.words i₀).length → L) (x : Fin (a.words i₀).length → X),
      Summable fun t : X => ‖K i₀ α (fun j => x j + t)‖)
    (y : Fin (q + q + n) → L × X) :
    Summable (fun t : X =>
        jetKernelOneStepCompleteMajorant a g K R weight (configTranslate y t)) ∧
      ∑' t : X, jetKernelOneStepCompleteMajorant a g K R weight (configTranslate y t) ≤
        jetKernelOneStepCompleteMajorant a g K' R weight y := by
  classical
  have hWMnn : ∀ C : Matrix (Fin q) (Fin q) ℂ, 0 ≤ jetKernelOneStepWickMajorant a C R :=
    fun C => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (pow_nonneg hR _)
  have hcov : ∀ t, jetKernelOneStepCovariance g (fun i => configTranslate y t (Fin.castAdd n i)) =
      jetKernelOneStepCovariance g (fun i => y (Fin.castAdd n i)) := by
    intro t
    funext i j
    exact hg _ _ t
  have hwtt : ∀ t, weight (fun i => (configTranslate y t (Fin.natAdd (q + q) i)).1)
      (fun i => (configTranslate y t (Fin.natAdd (q + q) i)).2) =
      weight (fun i => (y (Fin.natAdd (q + q) i)).1) (fun i => (y (Fin.natAdd (q + q) i)).2) :=
    fun t => hwt _ _ t
  -- the constant factors
  have hc0 : 0 ≤ weight (fun i => (y (Fin.natAdd (q + q) i)).1)
      (fun i => (y (Fin.natAdd (q + q) i)).2) *
      jetKernelOneStepWickMajorant a (jetKernelOneStepCovariance g
        (fun i => y (Fin.castAdd n i))) R *
      ∏ i ∈ Finset.univ.erase i₀, ‖K' i (fun j => (y ((a.words i).get j)).1)
        (fun j => (y ((a.words i).get j)).2)‖ :=
    mul_nonneg (mul_nonneg (hw0 _ _) (hWMnn _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hpt : ∀ t, jetKernelOneStepCompleteMajorant a g K R weight (configTranslate y t) ≤
      (weight (fun i => (y (Fin.natAdd (q + q) i)).1) (fun i => (y (Fin.natAdd (q + q) i)).2) *
        jetKernelOneStepWickMajorant a (jetKernelOneStepCovariance g
          (fun i => y (Fin.castAdd n i))) R *
        ∏ i ∈ Finset.univ.erase i₀, ‖K' i (fun j => (y ((a.words i).get j)).1)
          (fun j => (y ((a.words i).get j)).2)‖) *
      ‖K i₀ (fun j => (y ((a.words i₀).get j)).1)
        (fun j => (y ((a.words i₀).get j)).2 + t)‖ := by
    intro t
    unfold jetKernelOneStepCompleteMajorant jetKernelOneStepInputProduct
    rw [hcov, hwtt, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hprod : ∏ i ∈ Finset.univ.erase i₀,
        ‖K i (fun j => (configTranslate y t ((a.words i).get j)).1)
          (fun j => (configTranslate y t ((a.words i).get j)).2)‖ ≤
        ∏ i ∈ Finset.univ.erase i₀, ‖K' i (fun j => (y ((a.words i).get j)).1)
          (fun j => (y ((a.words i).get j)).2)‖ :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun i hi => hdom i (Finset.ne_of_mem_erase hi) _ _ t
    have hA := hw0 (fun i => (y (Fin.natAdd (q + q) i)).1) (fun i => (y (Fin.natAdd (q + q) i)).2)
    have hB := hWMnn (jetKernelOneStepCovariance g (fun i => y (Fin.castAdd n i)))
    have hu := norm_nonneg (K i₀ (fun j => (y ((a.words i₀).get j)).1)
        (fun j => (y ((a.words i₀).get j)).2 + t))
    change _ * (‖K i₀ (fun j => (y ((a.words i₀).get j)).1)
        (fun j => (y ((a.words i₀).get j)).2 + t)‖ * _) * _ ≤ _
    have := mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg hA hB) hu)
    nlinarith [this]
  have hnn : ∀ t, 0 ≤ jetKernelOneStepCompleteMajorant a g K R weight (configTranslate y t) :=
    fun t => mul_nonneg (mul_nonneg (hw0 _ _) (norm_nonneg _)) (hWMnn _)
  have hS := (hsum (fun j => (y ((a.words i₀).get j)).1)
    (fun j => (y ((a.words i₀).get j)).2)).mul_left
    (weight (fun i => (y (Fin.natAdd (q + q) i)).1) (fun i => (y (Fin.natAdd (q + q) i)).2) *
        jetKernelOneStepWickMajorant a (jetKernelOneStepCovariance g
          (fun i => y (Fin.castAdd n i))) R *
        ∏ i ∈ Finset.univ.erase i₀, ‖K' i (fun j => (y ((a.words i).get j)).1)
          (fun j => (y ((a.words i).get j)).2)‖)
  have hsm := Summable.of_nonneg_of_le hnn hpt hS
  refine ⟨hsm, le_trans (hsm.tsum_le_tsum hpt hS) (le_of_eq ?_)⟩
  rw [tsum_mul_left]
  unfold jetKernelOneStepCompleteMajorant jetKernelOneStepInputProduct
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hK', translationEnvelope_norm]
  ring

/-- Under the hypotheses of
`jetKernelOneStepCompleteMajorant_translationSum_le` at every configuration, if the pinned
majorant of `K'` is summable (the first conclusion of the 
`jetKernelOneStep_complete_spatial_bound` for the inputs `K'`), then the majorant of `K` is
summable over ALL configurations and its total is at most the pinned sum for `K'`, which the 
theorem bounds. -/
theorem jetKernelOneStepCompleteMajorant_unpinned_le_pinned
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (hg : ∀ (z z' : L × X) (t : X), g (z.1, z.2 + t) (z'.1, z'.2 + t) = g z z')
    (K K' : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (R : ℝ) (hR : 0 ≤ R) (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw0 : ∀ α x, 0 ≤ weight α x) (hwt : ∀ α x t, weight α (fun i => x i + t) = weight α x)
    (i₀ : Fin s) (hK' : K' i₀ = translationEnvelope (K i₀))
    (hdom : ∀ i, i ≠ i₀ → ∀ α x t, ‖K i α (fun j => x j + t)‖ ≤ ‖K' i α x‖)
    (hsum : ∀ (α : Fin (a.words i₀).length → L) (x : Fin (a.words i₀).length → X),
      Summable fun t : X => ‖K i₀ α (fun j => x j + t)‖)
    (p : Fin (q + q + n))
    (hpinned : Summable fun y : {y : Fin (q + q + n) → L × X // (y p).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g K' R weight y.val) :
    Summable (fun z : Fin (q + q + n) → L × X => jetKernelOneStepCompleteMajorant a g K R weight z) ∧
      ∑' z : Fin (q + q + n) → L × X, jetKernelOneStepCompleteMajorant a g K R weight z ≤
        ∑' y : {y : Fin (q + q + n) → L × X // (y p).2 = 0},
          jetKernelOneStepCompleteMajorant a g K' R weight y.val := by
  set f : (Fin (q + q + n) → L × X) → ℝ := fun z => jetKernelOneStepCompleteMajorant a g K R weight z
  set e := pinnedTranslationEquiv (L := L) (X := X) p
  have hWMnn : ∀ C : Matrix (Fin q) (Fin q) ℂ, 0 ≤ jetKernelOneStepWickMajorant a C R :=
    fun C => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (pow_nonneg hR _)
  have hf0 : 0 ≤ f ∘ e := fun u => mul_nonneg (mul_nonneg (hw0 _ _) (norm_nonneg _)) (hWMnn _)
  have hab := fun y : {y : Fin (q + q + n) → L × X // (y p).2 = 0} =>
    jetKernelOneStepCompleteMajorant_translationSum_le a g hg K K' R hR weight hw0 hwt i₀ hK'
      hdom hsum y.val
  have hinner : ∀ y : {y : Fin (q + q + n) → L × X // (y p).2 = 0},
      Summable fun t : X => (f ∘ e) (y, t) := fun y => (hab y).1
  have hrow : ∀ y : {y : Fin (q + q + n) → L × X // (y p).2 = 0},
      ∑' t : X, (f ∘ e) (y, t) ≤ jetKernelOneStepCompleteMajorant a g K' R weight y.val :=
    fun y => (hab y).2
  have houter : Summable fun y : {y : Fin (q + q + n) → L × X // (y p).2 = 0} =>
      ∑' t : X, (f ∘ e) (y, t) :=
    Summable.of_nonneg_of_le (fun y => tsum_nonneg fun t => hf0 (y, t)) hrow hpinned
  have hprod : Summable (f ∘ e) := (summable_prod_of_nonneg hf0).2 ⟨hinner, houter⟩
  refine ⟨e.summable_iff.1 hprod, ?_⟩
  rw [← e.tsum_eq f]
  change ∑' u, (f ∘ e) u ≤ _
  rw [hprod.tsum_prod' hinner]
  exact houter.tsum_le_tsum hrow hpinned

/-- **The raw total-norm one-step bound** (core (A), the one-step bound for
source-localized inputs), in the form needed for composition: if the pinned majorant of the
envelope inputs `K'` is summable with pinned total at most `Bd` — exactly the conclusion of
`jetKernelOneStep_complete_spatial_bound` for `K'` (translation invariant in norm; for the
envelope input by `translationEnvelope_translate`, with input mass the unpinned total norm of
`K i₀` by `translationEnvelope_pinnedMass`), with
`Bd = #(assigned Wick trees) · R^{2(q-(s-1))} (∏ N) B^{s-1}` — then the complete one-step
majorant of the raw inputs `K` is summable over ALL configurations and its total is at most
`Bd`. -/
theorem jetKernelOneStep_raw_total_le_of_pinned_bound
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (hg : ∀ (z z' : L × X) (t : X), g (z.1, z.2 + t) (z'.1, z'.2 + t) = g z z')
    (K K' : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (R : ℝ) (hR : 0 ≤ R) (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw0 : ∀ α x, 0 ≤ weight α x) (hwt : ∀ α x t, weight α (fun i => x i + t) = weight α x)
    (i₀ : Fin s) (hK' : K' i₀ = translationEnvelope (K i₀))
    (hdom : ∀ i, i ≠ i₀ → ∀ α x t, ‖K i α (fun j => x j + t)‖ ≤ ‖K' i α x‖)
    (hsum : ∀ (α : Fin (a.words i₀).length → L) (x : Fin (a.words i₀).length → X),
      Summable fun t : X => ‖K i₀ α (fun j => x j + t)‖)
    (p : Fin (q + q + n)) (Bd : ℝ)
    (hX : Summable (fun y : {y : Fin (q + q + n) → L × X // (y p).2 = 0} =>
        jetKernelOneStepCompleteMajorant a g K' R weight y.val) ∧
      (∑' y : {y : Fin (q + q + n) → L × X // (y p).2 = 0},
        jetKernelOneStepCompleteMajorant a g K' R weight y.val) ≤ Bd) :
    Summable (fun z : Fin (q + q + n) → L × X =>
        jetKernelOneStepCompleteMajorant a g K R weight z) ∧
      ∑' z : Fin (q + q + n) → L × X, jetKernelOneStepCompleteMajorant a g K R weight z ≤ Bd := by
  obtain ⟨h3, h4⟩ := jetKernelOneStepCompleteMajorant_unpinned_le_pinned a g hg K K' R hR weight
    hw0 hwt i₀ hK' hdom hsum p hX.1
  exact ⟨h3, h4.trans hX.2⟩

end TiltedIsing.Impl.RG

/-!
## `translationEnvelope_pinnedMass`

* The source's raw kernels are source-localized;
 the step converts their unpinned total norm into the pinned input mass that the 
 translation-covariant spatial bound consumes.
* Hypotheses (all hypotheses of the step, none a source premise): `W ≥ 0` translation invariant
 (the spatial weights of the source norms depend only on relative positions), and finiteness of
 the total weighted norm of `δ`.
* Conclusion: summability of the pinned envelope mass and equality with the total norm.
-/

/-!
## Absorption and the raw total bound

* `jetKernelOneStepCompleteMajorant_translationSum_le`: `Σ_t M_K(y + t) ≤ M_{K'}(y)`.
 Hypotheses (all hypotheses of the step): exact translation invariance of the covariance `g`
 (the source covariances depend on differences of positions) and of the output weight; one
 envelope input `K' i₀ = Env (K i₀)` with summable translates; domination of every translate of
 the other inputs by `K' i`. Not a source statement (proof step of the raw one-step bound
 behind `prop:source-flow-bound`).
* `jetKernelOneStepCompleteMajorant_unpinned_le_pinned`: summing the previous over pinned `y`
 (`pinnedTranslationEquiv`): the unpinned total of `M_K` is at most the pinned sum of `M_{K'}`.
* `jetKernelOneStep_raw_total_le_of_pinned_bound`: with the conclusion for `K'` as the
 hypothesis `hX`, the raw unpinned total is at most the bound `Bd`. (A version restating all
 hypotheses of `jetKernelOneStep_complete_spatial_bound` failed to unify its `hglue` premise
 across the module boundary although the pretty-printed types agree; the `hX` form is the
 composition point.)
-/
