-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeVertexEstimateJets
public import TiltedIsing.Impl.RG.RenormalizedTreeTemperate
public import TiltedIsing.Impl.RG.AllOrderReferencePoissonSummation
import Mathlib.Tactic

/-!
# Weighted smooth closure of spatial tensor suffixes

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The spatial sums in a tensor suffix must
converge before derivatives of a remaining child can be taken. These
lemmas derive that convergence, smoothness, and every mixed derivative
identity from envelopes of the raw spatial integrands. The envelopes
retain their dependence on the free positions.

These are transport helpers. They do not assert the dimensional vertex
estimate for recursively evaluated distributional children.
-/

public section
open Classical
open scoped BigOperators ContDiff FourierTransform
namespace TiltedIsing.Impl.RG

/-- Weighted closure of the actual spatial-series tensor fold, including
all parameter jets. The joint raw spatial integrand, rather than a
completed tensor evaluation, is the object being estimated. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedTensorSeriesFold_weightedJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} (degree : Fin s → ℕ) {Y : Fin s → Type*}
    (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i))
    (l : List (Fin s))
    (F : E → ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ)
    (x : E → (i : Fin s) → RenormalizedPositions (degree i))
    (b : ℕ → RenormalizedTensorChoices Y l → ℝ) (W : E → ℝ)
    (hW : Continuous W) (hb : ∀ d, Summable (b d))
    (hb0 : ∀ d p, 0 ≤ b d p)
    (hf : ∀ p, ContDiff ℝ ∞ (fun z =>
      renormalizedTensorSpatialIntegrand degree K position l (F z) (x z) p))
    (hd : ∀ d p z, ‖iteratedFDeriv ℝ d (fun z =>
      renormalizedTensorSpatialIntegrand degree K position l (F z) (x z) p) z‖ ≤
        b d p * W z) :
    let T := fun z =>
      (l.foldr (fun i rest v => ∑' y, K i y * rest
        (Function.update v i (position i y))) (F z)) (x z)
    ContDiff ℝ ∞ T ∧ ∀ d z,
      Summable (fun p => ‖iteratedFDeriv ℝ d (fun z =>
        renormalizedTensorSpatialIntegrand degree K position l (F z) (x z) p) z‖) ∧
      iteratedFDeriv ℝ d T z = ∑' p, iteratedFDeriv ℝ d (fun z =>
        renormalizedTensorSpatialIntegrand degree K position l (F z) (x z) p) z ∧
      ‖iteratedFDeriv ℝ d T z‖ ≤ (∑' p, b d p) * W z := by
  let f := fun p z => renormalizedTensorSpatialIntegrand degree K position l (F z) (x z) p
  have hw := renormalizedContinuousWeight_locallyBounded W hW
  have hj d z := renormalizedWeightedSeries_iteratedFDeriv d f b W hw
    (fun p => (hf p).of_le (by simp)) (fun k _ => hb k)
    (fun k _ => hb0 k) (fun k _ => hd k) d le_rfl z
  have hs := renormalizedWeightedSeries_smooth f b W hw hf hb hb0 hd
  have he z : (l.foldr (fun i rest v => ∑' y, K i y * rest
      (Function.update v i (position i y))) (F z)) (x z) = ∑' p, f p z := by
    apply renormalizedTensor_fold_eq_jointSeries_of_summable
    simpa only [norm_iteratedFDeriv_zero] using (hj 0 z).1
  change ContDiff ℝ ∞ _ ∧ _
  simp_rw [he]
  exact ⟨hs.1, fun d z => ⟨(hj d z).1, (hj d z).2, hs.2 d z⟩⟩

/-- Raw weighted jets required for every remaining-child slice. Unlike
`RenormalizedTensorSmoothTails`, this predicate only mentions explicit
spatial integrands and their nonnegative summable scalar envelopes.
It is an intermediate transport condition, not a source hypothesis.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] def RenormalizedTensorSeriesJetTails {s : ℕ} (degree : Fin s → ℕ)
    {Y : Fin s → Type*} (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i))
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ) :
    List (Fin s) → Prop
  | [] => True
  | i :: l => RenormalizedTensorSeriesJetTails degree K position F l ∧
      ∀ x, ∃ (b : ℕ → RenormalizedTensorChoices Y l → ℝ)
        (W : RenormalizedPositions (degree i) → ℝ),
        Continuous W ∧ (∀ d, Summable (b d)) ∧ (∀ d p, 0 ≤ b d p) ∧
        (∀ p, ContDiff ℝ ∞ (fun y => renormalizedTensorSpatialIntegrand
          degree K position l F (Function.update x i y) p)) ∧
        ∀ d p y, ‖iteratedFDeriv ℝ d (fun y => renormalizedTensorSpatialIntegrand
          degree K position l F (Function.update x i y) p) y‖ ≤ b d p * W y

/-- Derive smoothness of every actual tensor suffix from its raw weighted
jets. No smoothness of an evaluated tail is assumed. The child fold stays
in its original order, including zero child coefficients. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedTensorSeries_smoothTails_of_rawJets {s : ℕ}
    (degree : Fin s → ℕ) {Y : Fin s → Type*}
    (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i))
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ)
    (l : List (Fin s)) (h : RenormalizedTensorSeriesJetTails degree K position F l) :
    RenormalizedTensorSmoothTails degree
      (fun i test => ∑' y, K i y * test (position i y)) F l := by
  induction l with
  | nil => trivial
  | cons i l ih =>
      refine ⟨ih h.1, fun x => ?_⟩
      obtain ⟨b, W, hW, hb, hb0, hf, hd⟩ := h.2 x
      exact (renormalizedTensorSeriesFold_weightedJets degree K position l
        (fun _ => F) (fun y => Function.update x i y) b W hW hb hb0 hf hd).1

/-- Jet-dependent continuous weights are sufficient for smooth series.
Each finite derivative order has its own summable envelope; no single
polynomial degree is imposed on all derivatives. Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedWeightedSeries_orderWeights {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : I → E → ℂ) (b : ℕ → I → ℝ) (W : ℕ → E → ℝ)
    (hW : ∀ d, Continuous (W d)) (hW0 : ∀ d x, 0 ≤ W d x)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ d, Summable (b d)) (hb0 : ∀ d i, 0 ≤ b d i)
    (hd : ∀ d i x, ‖iteratedFDeriv ℝ d (f i) x‖ ≤ b d i * W d x) :
    ContDiff ℝ ∞ (fun x => ∑' i, f i x) ∧ ∀ d x,
      Summable (fun i => ‖iteratedFDeriv ℝ d (f i) x‖) ∧
      iteratedFDeriv ℝ d (fun y => ∑' i, f i y) x =
        ∑' i, iteratedFDeriv ℝ d (f i) x ∧
      ‖iteratedFDeriv ℝ d (fun y => ∑' i, f i y) x‖ ≤
        (∑' i, b d i) * W d x := by
  have hj d x : Summable (fun i => ‖iteratedFDeriv ℝ d (f i) x‖) :=
    ((hb d).mul_right (W d x)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hd d i x)
  have he d x : iteratedFDeriv ℝ d (fun y => ∑' i, f i y) x =
      ∑' i, iteratedFDeriv ℝ d (f i) x := by
    let U := fun y => ∑ k ∈ Finset.range (d + 1), W k y
    have hU : Continuous U := continuous_finsetSum _ (fun k _ => hW k)
    have hWU k (hk : k ≤ d) y : W k y ≤ U y := by
      apply Finset.single_le_sum (fun j _ => hW0 j y)
      exact Finset.mem_range.mpr (by omega)
    exact (renormalizedWeightedSeries_iteratedFDeriv d f b U
      (renormalizedContinuousWeight_locallyBounded U hU)
      (fun i => (hf i).of_le (by simp)) (fun k _ => hb k) (fun k _ => hb0 k)
      (fun k hk i y => (hd k i y).trans
        (mul_le_mul_of_nonneg_left (hWU k hk y) (hb0 k i))) d le_rfl x).2
  have hdiff d : Differentiable ℝ (iteratedFDeriv ℝ d (fun y => ∑' i, f i y)) := by
    have heq : iteratedFDeriv ℝ d (fun y => ∑' i, f i y) =
        fun y => ∑' i, iteratedFDeriv ℝ d (f i) y := funext (he d)
    rw [heq]
    intro x
    let U := fun y => W d y + W (d + 1) y
    have hU : Continuous U := (hW d).add (hW (d + 1))
    apply (renormalizedWeightedSeries_hasFDerivAt
      (fun i => iteratedFDeriv ℝ d (f i)) (b d) (b (d + 1)) U
      (renormalizedContinuousWeight_locallyBounded U hU)
      (hb d) (hb (d + 1)) (hb0 (d + 1))
      (fun i => (hf i).differentiable_iteratedFDeriv (by exact_mod_cast (ENat.natCast_lt_top d)))
      (fun i y => (hd d i y).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (hW0 (d + 1) y)) (hb0 d i)))
      (fun i y => ?_) x).2.2.differentiableAt
    have h := (hd (d + 1) i y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (hW0 d y)) (hb0 (d + 1) i))
    simpa only [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.norm_map,
      Function.comp_apply] using h
  refine ⟨contDiff_iff_continuous_differentiable.mpr
    ⟨fun d _ => (hdiff d).continuous, fun d _ => hdiff d⟩, fun d x => ?_⟩
  refine ⟨hj d x, he d x, ?_⟩
  rw [he d x]
  exact (norm_tsum_le_tsum_norm (hj d x)).trans
    (((hj d x).tsum_le_tsum (fun i => hd d i x)
      ((hb d).mul_right (W d x))).trans_eq tsum_mul_right)

/-- Joint tensor-series closure with a separate continuous spatial weight
at each derivative order. This matches the order-dependent moment
bounds produced by initial children. Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedTensorSeriesFold_orderWeights
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} (degree : Fin s → ℕ) {Y : Fin s → Type*}
    (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i))
    (l : List (Fin s))
    (F : E → ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ)
    (x : E → (i : Fin s) → RenormalizedPositions (degree i))
    (b : ℕ → RenormalizedTensorChoices Y l → ℝ) (W : ℕ → E → ℝ)
    (hW : ∀ d, Continuous (W d)) (hW0 : ∀ d z, 0 ≤ W d z)
    (hb : ∀ d, Summable (b d)) (hb0 : ∀ d p, 0 ≤ b d p)
    (hf : ∀ p, ContDiff ℝ ∞ (fun z =>
      renormalizedTensorSpatialIntegrand degree K position l (F z) (x z) p))
    (hd : ∀ d p z, ‖iteratedFDeriv ℝ d (fun z =>
      renormalizedTensorSpatialIntegrand degree K position l (F z) (x z) p) z‖ ≤
        b d p * W d z) :
    let T := fun z =>
      (l.foldr (fun i rest v => ∑' y, K i y * rest
        (Function.update v i (position i y))) (F z)) (x z)
    ContDiff ℝ ∞ T ∧ ∀ d z,
      Summable (fun p => ‖iteratedFDeriv ℝ d (fun z =>
        renormalizedTensorSpatialIntegrand degree K position l (F z) (x z) p) z‖) ∧
      iteratedFDeriv ℝ d T z = ∑' p, iteratedFDeriv ℝ d (fun z =>
        renormalizedTensorSpatialIntegrand degree K position l (F z) (x z) p) z ∧
      ‖iteratedFDeriv ℝ d T z‖ ≤ (∑' p, b d p) * W d z := by
  let f := fun p z => renormalizedTensorSpatialIntegrand degree K position l (F z) (x z) p
  have hs := renormalizedWeightedSeries_orderWeights f b W hW hW0 hf hb hb0 hd
  have he z : (l.foldr (fun i rest v => ∑' y, K i y * rest
      (Function.update v i (position i y))) (F z)) (x z) = ∑' p, f p z := by
    apply renormalizedTensor_fold_eq_jointSeries_of_summable
    simpa only [norm_iteratedFDeriv_zero] using (hs.2 0 z).1
  change ContDiff ℝ ∞ _ ∧ _
  simp_rw [he]
  exact hs

/-- Raw order-dependent spatial envelopes for each tensor suffix.
The weights need not have one common polynomial degree. This is a
transport condition, never a source hypothesis. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] def RenormalizedTensorOrderJetTails {s : ℕ} (degree : Fin s → ℕ)
    {Y : Fin s → Type*} (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i))
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ) :
    List (Fin s) → Prop
  | [] => True
  | i :: l => RenormalizedTensorOrderJetTails degree K position F l ∧
      ∀ x, ∃ (b : ℕ → RenormalizedTensorChoices Y l → ℝ)
        (W : ℕ → RenormalizedPositions (degree i) → ℝ),
        (∀ d, Continuous (W d)) ∧ (∀ d y, 0 ≤ W d y) ∧
        (∀ d, Summable (b d)) ∧ (∀ d p, 0 ≤ b d p) ∧
        (∀ p, ContDiff ℝ ∞ (fun y => renormalizedTensorSpatialIntegrand
          degree K position l F (Function.update x i y) p)) ∧
        ∀ d p y, ‖iteratedFDeriv ℝ d (fun y => renormalizedTensorSpatialIntegrand
          degree K position l F (Function.update x i y) p) y‖ ≤ b d p * W d y

/-- Smoothness of the actual ordered suffixes follows from the raw
order-dependent envelopes, with no assumed regularity of evaluated
children. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedTensorSeries_smoothTails_of_orderJets {s : ℕ}
    (degree : Fin s → ℕ) {Y : Fin s → Type*}
    (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i))
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ)
    (l : List (Fin s)) (h : RenormalizedTensorOrderJetTails degree K position F l) :
    RenormalizedTensorSmoothTails degree
      (fun i test => ∑' y, K i y * test (position i y)) F l := by
  induction l with
  | nil => trivial
  | cons i l ih =>
      refine ⟨ih h.1, fun x => ?_⟩
      obtain ⟨b, W, hW, hW0, hb, hb0, hf, hd⟩ := h.2 x
      exact (renormalizedTensorSeriesFold_orderWeights degree K position l
        (fun _ => F) (fun y => Function.update x i y) b W hW hW0 hb hb0 hf hd).1

/-- The whole-test derivative in quadratic localization remains jointly
temperate in the remaining positions and the child's own positions.
This derives raw-integrand regularity before any spatial sum.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedParameterizedTaylorDerivative_temperate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (F : E × RenormalizedPositions (k + 1) → ℂ)
    (hF : Function.HasTemperateGrowth F) :
    Function.HasTemperateGrowth (fun z : E × RenormalizedPositions (k + 1) =>
      deriv (fun t => F (z.1, renormalizedTaylorPath z.2 t)) 0) := by
  let C : E × RenormalizedPositions (k + 1) →L[ℝ]
      E × RenormalizedPositions (k + 1) :=
    (ContinuousLinearMap.fst ℝ E _).prod
      ((renormalizedCollapseCLM k).comp (ContinuousLinearMap.snd ℝ E _))
  let D : E × RenormalizedPositions (k + 1) →L[ℝ]
      E × RenormalizedPositions (k + 1) :=
    (ContinuousLinearMap.id ℝ _ - C)
  have hleft := (renormalizedTemperate_fderiv hF).comp C.hasTemperateGrowth
  have hh := (ContinuousLinearMap.flip
    (ContinuousLinearMap.apply ℝ ℂ : (E × RenormalizedPositions (k + 1)) →L[ℝ]
      ((E × RenormalizedPositions (k + 1)) →L[ℝ] ℂ) →L[ℝ] ℂ)).bilinear_hasTemperateGrowth
        hleft D.hasTemperateGrowth
  convert hh using 1
  funext z
  have hp : HasDerivAt (fun t : ℝ => C z + t • D z) (D z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (D z)).const_add (C z)
  have hg : HasFDerivAt F (fderiv ℝ F (C z)) (C z + (0 : ℝ) • D z) := by
    simpa using (hF.1.differentiable (by simp) (C z)).hasFDerivAt
  have hc := (hg.comp_hasDerivAt (0 : ℝ) hp).deriv
  change deriv (fun t => F (z.1, renormalizedTaylorPath z.2 t)) 0 =
    fderiv ℝ F (C z) (D z)
  have heq : (fun t : ℝ => F (z.1, renormalizedTaylorPath z.2 t)) =
      F ∘ (fun t : ℝ => C z + t • D z) := by
    funext t
    congr 1
    apply Prod.ext
    · simp [C, D]
    · ext i <;> rfl
  rw [heq]
  exact hc

/-- Ordered R preserves joint temperate growth, including dependence on
all free parameter positions. This is raw test regularity for initial
children, with every derivative order retained. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedParameterizedRemainder_temperate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (α : Fin n → Fin 4) (F : E × RenormalizedPositions n → ℂ)
    (hF : Function.HasTemperateGrowth F) :
    Function.HasTemperateGrowth (fun z : E × RenormalizedPositions n =>
      renormalizedTestRemainder n α (fun y => F (z.1, y)) z.2) := by
  have hcol {k : ℕ} (G : E × RenormalizedPositions (k + 1) → ℂ)
      (hG : Function.HasTemperateGrowth G) :
      Function.HasTemperateGrowth (fun z : E × RenormalizedPositions (k + 1) =>
        G (z.1, renormalizedCollapsed z.2)) :=
    hG.comp ((ContinuousLinearMap.fst ℝ E _).prod
      ((renormalizedCollapseCLM k).comp (ContinuousLinearMap.snd ℝ E _))).hasTemperateGrowth
  rcases n with (_ | (_ | (_ | (_ | (_ | n)))))
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using hF
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using hF
  · by_cases hα : InfraredQuadraticLabels α
    · convert hF.sub ((hcol F hF).add
        (renormalizedParameterizedTaylorDerivative_temperate F hF)) using 1
      funext z
      simp only [renormalizedTestRemainder, renormalizedTestLocalization, hα, ite_true]
      rfl
    · simpa [renormalizedTestRemainder, renormalizedTestLocalization, hα] using hF
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using hF
  · by_cases hα : Function.Injective α
    · convert hF.sub (hcol F hF) using 1
      funext z
      simp only [renormalizedTestRemainder, renormalizedTestLocalization, hα, ite_true]
      rfl
    · simpa [renormalizedTestRemainder, renormalizedTestLocalization, hα] using hF
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using hF

/-- A parameter slice costs no operator-norm factor. This retains mixed
parameter derivatives of a coupled spatial test. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedParameterSlice_jet_le {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : E × P → ℂ) (hF : ContDiff ℝ ∞ F) (d : ℕ) (p : E) (x : P) :
    ‖iteratedFDeriv ℝ d (fun q => F (q, x)) p‖ ≤
      ‖iteratedFDeriv ℝ d F (p, x)‖ := by
  let L : E →L[ℝ] E × P := (ContinuousLinearMap.id ℝ E).prod 0
  let G : E × P → ℂ := fun z => F (z + (0, x))
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_id.add contDiff_const)
  have he : (fun q => F (q, x)) = G ∘ L := by funext q; simp [G, L]
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun q => by simp [L])
  rw [he, L.iteratedFDeriv_comp_right hG p (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ d G (L p)‖ * ∏ _ : Fin d, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ d G (L p)‖ * ∏ _ : Fin d, (1 : ℝ) := by gcongr
    _ = ‖iteratedFDeriv ℝ d F (p, x)‖ := by
      simp only [Finset.prod_const_one, mul_one]
      rw [iteratedFDeriv_comp_add_right]
      simp [L]

/-- At a fixed anchor, all parameter jets of the actual initial R
integrand have summable moment envelopes. The envelopes are derived
from joint temperate growth and the kernel's moment summability;
no smoothness or bound on an evaluated child is assumed. Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedInitial_fixedAnchor_rawJets {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4)
    (F : E × RenormalizedPositions (k + 2) → ℂ)
    (hF : Function.HasTemperateGrowth F) (a : ℤ × ℤ) :
    let g := fun (x : RGAnchoredPositionTuple (k + 1)) (p : E) =>
      V₀.coefficient (k + 2) α x.1 *
        renormalizedTestRemainder (k + 2) α (fun y => F (p, y))
          (fun i => rgIntegerDisplacement (x.1 i + a))
    (∀ x, ContDiff ℝ ∞ (g x)) ∧
    ∀ d, ∃ r : ℕ, ∃ b : RGAnchoredPositionTuple (k + 1) → ℝ,
      Summable b ∧ (∀ x, 0 ≤ b x) ∧
      ∀ x p, ‖iteratedFDeriv ℝ d (g x) p‖ ≤ b x * (1 + ‖p‖) ^ r := by
  let G := fun z : E × RenormalizedPositions (k + 2) =>
    renormalizedTestRemainder (k + 2) α (fun y => F (z.1, y)) z.2
  have hG := renormalizedParameterizedRemainder_temperate α F hF
  have hgs (x : RGAnchoredPositionTuple (k + 1)) : ContDiff ℝ ∞
      (fun p : E => G (p, fun i => rgIntegerDisplacement (x.1 i + a))) :=
    hG.1.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨fun x => ?_, fun d => ?_⟩
  · simpa only [G, smul_eq_mul] using
      (hgs x).const_smul (V₀.coefficient (k + 2) α x.1)
  obtain ⟨r, C, hC, hd⟩ := hG.norm_iteratedFDeriv_le_uniform d
  let A := ‖rgIntegerDisplacement a‖
  let b := fun x : RGAnchoredPositionTuple (k + 1) =>
    ‖V₀.coefficient (k + 2) α x.1‖ * (1 + rgAnchoredTupleLength x) ^ r *
      (C * (1 + A) ^ r)
  have hb : Summable b := (V₀.moment_summable (k + 1) α r).mul_right _
  refine ⟨r, b, hb, fun x => ?_, fun x p => ?_⟩
  · have hL : 0 ≤ rgAnchoredTupleLength x :=
      Finset.sum_nonneg (fun _ _ => momentumNorm_nonneg _)
    dsimp [b, A]
    positivity
  let y : RenormalizedPositions (k + 2) := fun i => rgIntegerDisplacement (x.1 i + a)
  have hL : 0 ≤ rgAnchoredTupleLength x :=
    Finset.sum_nonneg (fun _ _ => momentumNorm_nonneg _)
  have hA : 0 ≤ A := norm_nonneg _
  have hy : ‖y‖ ≤ rgAnchoredTupleLength x + A := renormalizedLatticeTuple_norm_le x a
  have hp : 1 + ‖(p, y)‖ ≤
      (1 + ‖p‖) * ((1 + rgAnchoredTupleLength x) * (1 + A)) := by
    have hmax : ‖(p, y)‖ ≤ ‖p‖ + ‖y‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg y))
        (le_add_of_nonneg_left (norm_nonneg p))
    have hxy : 1 + ‖y‖ ≤ (1 + rgAnchoredTupleLength x) * (1 + A) := by
      nlinarith [mul_nonneg hL hA]
    have hp0 := norm_nonneg p
    have hy0 := norm_nonneg y
    nlinarith [mul_nonneg hp0 hy0]
  have hj := (renormalizedParameterSlice_jet_le G hG.1 d p y).trans (hd d le_rfl (p, y))
  have hj' : ‖iteratedFDeriv ℝ d (fun q => G (q, y)) p‖ ≤
      C * ((1 + ‖p‖) * ((1 + rgAnchoredTupleLength x) * (1 + A))) ^ r :=
    hj.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp r) hC)
  change ‖iteratedFDeriv ℝ d (fun p => V₀.coefficient (k + 2) α x.1 • G (p, y)) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((hgs x).of_le (by simp)).contDiffAt, norm_smul]
  exact (mul_le_mul_of_nonneg_left hj' (norm_nonneg _)).trans_eq (by
    dsimp [b]; simp only [mul_pow]; ring)

/-- The actual pinned initial endpoint is smooth in all remaining
positions. Its every parameter derivative has an explicit summable raw
spatial series and a polynomial bound. This discharges the regularity
part of the initial-child case from kernel moments. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedInitialEndpoint_pinned_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4)
    (F : E × RenormalizedPositions (k + 2) → ℂ)
    (hF : Function.HasTemperateGrowth F) :
    ContDiff ℝ ∞ (fun p => renormalizedInitialEndpoint V₀ k α true (fun y => F (p, y))) := by
  let g := fun (x : RGAnchoredPositionTuple (k + 1)) (p : E) =>
    V₀.coefficient (k + 2) α x.1 *
      renormalizedTestRemainder (k + 2) α (fun y => F (p, y))
        (fun i => rgIntegerDisplacement (x.1 i + (0 : ℤ × ℤ)))
  obtain ⟨hgs, hjet⟩ := renormalizedInitial_fixedAnchor_rawJets V₀ k α F hF 0
  choose r b hb hb0 hd using hjet
  have hs := renormalizedWeightedSeries_orderWeights g b
    (fun d p => (1 + ‖p‖) ^ r d)
    (fun d => (continuous_const.add continuous_norm).pow _) (fun _ _ => by positivity)
    hgs hb hb0 hd
  simpa only [renormalizedInitialEndpoint, renormalizedAnchorSum, ite_true,
    add_zero, smul_eq_mul, g, rgIntegerDisplacement, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero] using hs.1.const_smul (Nat.factorial (k + 2) : ℂ)⁻¹

/-- Every parameter jet of the actual pinned initial child is an
absolutely convergent differentiated spatial series. Its factorial is
retained and the polynomial bounds are derived from the initial kernel
moments, rather than supplied on the evaluated child. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedInitialEndpoint_pinned_parameterJets {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4)
    (F : E × RenormalizedPositions (k + 2) → ℂ)
    (hF : Function.HasTemperateGrowth F) :
    let g := fun (x : RGAnchoredPositionTuple (k + 1)) (p : E) =>
      V₀.coefficient (k + 2) α x.1 *
        renormalizedTestRemainder (k + 2) α (fun y => F (p, y))
          (fun i => rgIntegerDisplacement (x.1 i))
    ∀ d, ∃ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p,
      Summable (fun x => ‖iteratedFDeriv ℝ d (g x) p‖) ∧
      iteratedFDeriv ℝ d
        (fun p => renormalizedInitialEndpoint V₀ k α true (fun y => F (p, y))) p =
        (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑' x, iteratedFDeriv ℝ d (g x) p ∧
      ‖iteratedFDeriv ℝ d
        (fun p => renormalizedInitialEndpoint V₀ k α true (fun y => F (p, y))) p‖ ≤
        (Nat.factorial (k + 2) : ℝ)⁻¹ * C * (1 + ‖p‖) ^ r := by
  let g := fun (x : RGAnchoredPositionTuple (k + 1)) (p : E) =>
    V₀.coefficient (k + 2) α x.1 *
      renormalizedTestRemainder (k + 2) α (fun y => F (p, y))
        (fun i => rgIntegerDisplacement (x.1 i))
  have hraw := renormalizedInitial_fixedAnchor_rawJets V₀ k α F hF 0
  simp only [add_zero] at hraw
  choose r b hb hb0 hd using hraw.2
  have hs := renormalizedWeightedSeries_orderWeights g b
    (fun d p => (1 + ‖p‖) ^ r d)
    (fun d => (continuous_const.add continuous_norm).pow _) (fun _ _ => by positivity)
    hraw.1 hb hb0 hd
  have heq : (fun p => renormalizedInitialEndpoint V₀ k α true (fun y => F (p, y))) =
      fun p => (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑' x, g x p := by
    funext p
    simp only [renormalizedInitialEndpoint, renormalizedAnchorSum, ite_true,
      smul_eq_mul, g, rgIntegerDisplacement, Prod.fst_add, Prod.snd_add,
      add_zero]
  dsimp only
  intro d
  refine ⟨r d, ∑' x, b d x, tsum_nonneg (hb0 d), fun p => ?_⟩
  have hj := hs.2 d p
  have he : iteratedFDeriv ℝ d
      (fun p => renormalizedInitialEndpoint V₀ k α true (fun y => F (p, y))) p =
      (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑' x, iteratedFDeriv ℝ d (g x) p := by
    rw [heq, iteratedFDeriv_const_smul_apply' (hs.1.of_le (by simp)).contDiffAt, hj.2.1]
  refine ⟨hj.1, he, ?_⟩
  rw [he, norm_smul, norm_inv, Complex.norm_natCast, ← hj.2.1]
  exact (mul_le_mul_of_nonneg_left hj.2.2 (by positivity)).trans_eq (by ring)

/-- The pinned initial-child action preserves the full jointly
parameterized temperate test space. Every derivative order is included,
with its own moment order. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedInitialEndpoint_pinned_temperate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4)
    (F : E × RenormalizedPositions (k + 2) → ℂ)
    (hF : Function.HasTemperateGrowth F) :
    Function.HasTemperateGrowth
      (fun p => renormalizedInitialEndpoint V₀ k α true (fun y => F (p, y))) := by
  refine ⟨renormalizedInitialEndpoint_pinned_smooth V₀ k α F hF, fun d => ?_⟩
  obtain ⟨r, C, _, h⟩ := renormalizedInitialEndpoint_pinned_parameterJets V₀ k α F hF d
  exact ⟨r, (Nat.factorial (k + 2) : ℝ)⁻¹ * C, fun p => (h p).2.2⟩

/-- Fixing the child positions in a jointly temperate coupled test
preserves all parameter derivatives. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedParameterSlice_temperate {E P Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : E × P → Y) (hF : Function.HasTemperateGrowth F) (x : P) :
    Function.HasTemperateGrowth (fun p => F (p, x)) := by
  let L : E →L[ℝ] E × P := (ContinuousLinearMap.id ℝ E).prod 0
  have hh := hF.comp (L.hasTemperateGrowth.add (Function.HasTemperateGrowth.const (0, x)))
  convert hh using 1
  funext p
  simp [L]

/-- A prescribed local slope differentiates the whole coupled test.
Its action at a fixed anchor preserves joint parameter regularity;
no derivative of an evaluated child is assumed. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedParameterizedLocalDerivative_temperate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × RenormalizedPositions 2 → ℂ)
    (hF : Function.HasTemperateGrowth F) (axis : Fin 2) (a : ℤ × ℤ) :
    Function.HasTemperateGrowth (fun p =>
      renormalizedLocalDerivative axis (fun y => F (p, y)) a) := by
  let pos : RenormalizedPositions 2 := fun _ => rgIntegerDisplacement a
  let v : E × RenormalizedPositions 2 := (0, renormalizedLocalDirection axis)
  have hleft := renormalizedParameterSlice_temperate (fderiv ℝ F)
    (renormalizedTemperate_fderiv hF) pos
  have hh := (ContinuousLinearMap.flip
    (ContinuousLinearMap.apply ℝ ℂ : (E × RenormalizedPositions 2) →L[ℝ]
      ((E × RenormalizedPositions 2) →L[ℝ] ℂ) →L[ℝ] ℂ)).bilinear_hasTemperateGrowth
        hleft (Function.HasTemperateGrowth.const v)
  have heq : (fun p => renormalizedLocalDerivative axis (fun y => F (p, y)) a) =
      fun p => -Complex.I * fderiv ℝ F (p, pos) v := by
    funext p
    have hp : HasDerivAt (fun t : ℝ => (p, pos) + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (p, pos)
    have hg : HasFDerivAt F (fderiv ℝ F (p, pos)) ((p, pos) + (0 : ℝ) • v) := by
      simpa using (hF.1.differentiable (by simp) (p, pos)).hasFDerivAt
    have hd := (hg.comp_hasDerivAt (0 : ℝ) hp).deriv
    have he : (fun t : ℝ => F (p, fun i => rgIntegerDisplacement a +
        t • renormalizedLocalDirection axis i)) =
        F ∘ (fun t : ℝ => (p, pos) + t • v) := by
      funext t
      congr 1
      apply Prod.ext
      · simp [v]
      · rfl
    simp only [renormalizedLocalDerivative, he, hd]
  rw [heq]
  convert (Function.HasTemperateGrowth.const (-Complex.I)).mul hh using 1
  funext p
  rfl

/-- All four actual pinned leaf cases preserve the jointly parameterized
temperate test space. This strengthens the regularity part of the leaf
induction without a post-evaluation regularity premise. Unpinned anchors
still require their connecting shell envelopes. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedTreeFunctional_leaf_pinned_temperate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V₀ : RGTranslationInvariantOrderedKernel) (H : RenormalizedPrescribedHistory)
    {n : ℕ} {α : Fin n → Fin 4} (τ : RenormalizedTree n α)
    (hleaf : ¬ τ.IsInternal) (root : Bool)
    (F : E × RenormalizedPositions n → ℂ) (hF : Function.HasTemperateGrowth F) :
    Function.HasTemperateGrowth (fun p =>
      renormalizedTreeFunctional V₀ H τ true root (fun y => F (p, y))) := by
  cases τ with
  | initial k heven α => exact renormalizedInitialEndpoint_pinned_temperate V₀ k α F hF
  | quadraticConstant h flavor =>
      have hh := renormalizedParameterSlice_temperate F hF (fun _ => rgIntegerDisplacement 0)
      convert (Function.HasTemperateGrowth.const
        ((((infraredScale (H.shellData h) h : ℝ) : ℂ)) *
          (H.localCoefficients h).quadraticConstant flavor)).mul hh using 1
      funext p
      rfl
  | quadraticSlope h flavor axis =>
      have hh := renormalizedParameterizedLocalDerivative_temperate F hF axis 0
      convert (Function.HasTemperateGrowth.const
        ((H.localCoefficients h).quadraticSlope flavor axis)).mul hh using 1
      funext p
      rfl
  | quartic h =>
      have hh := renormalizedParameterSlice_temperate F hF (fun _ => rgIntegerDisplacement 0)
      convert (Function.HasTemperateGrowth.const
        ((H.localCoefficients h).quarticValue)).mul hh using 1
      funext p
      rfl
  | vertex h s q n α black white a heven child => exact False.elim (hleaf trivial)

/-- A moving shell argument has a fixed pointwise spatial envelope.
The shift is charged to a positive spatial weight, before summation.
The exponent can be chosen below the shell decay exponent, to fit the
child's remaining weight reserve. Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedShiftedDecay_pointwise (s c κ : ℝ)
    (hs : 0 ≤ s) (hκ : 0 ≤ κ) (hκc : κ ≤ c) (z v : ℝ × ℝ) :
    Real.exp (-c * Real.sqrt (s * momentumNorm (z + v))) ≤
      Real.exp (-κ * Real.sqrt (s * momentumNorm z)) *
        renormalizedStretchedWeight κ s (momentumNorm v) := by
  have htri : momentumNorm z ≤ momentumNorm (z + v) + momentumNorm v := by
    have he (q : ℝ × ℝ) : momentumNorm q = ‖(⟨q.1, q.2⟩ : ℂ)‖ := by
      simp [momentumNorm, Complex.norm_def, Complex.normSq_apply, pow_two]
    rw [he, he, he]
    have hh := norm_add_le (⟨(z + v).1, (z + v).2⟩ : ℂ) (-⟨v.1, v.2⟩ : ℂ)
    have heq : (⟨(z + v).1, (z + v).2⟩ : ℂ) + (-⟨v.1, v.2⟩ : ℂ) =
        (⟨z.1, z.2⟩ : ℂ) := by
      apply Complex.ext <;> simp
    simpa only [heq, norm_neg] using hh
  have hroot : Real.sqrt (s * momentumNorm z) ≤
      Real.sqrt (s * momentumNorm (z + v)) + Real.sqrt (s * momentumNorm v) := by
    calc
      _ ≤ Real.sqrt (s * momentumNorm (z + v) + s * momentumNorm v) :=
        Real.sqrt_le_sqrt (by nlinarith)
      _ ≤ _ := by
        have ha := Real.sq_sqrt (mul_nonneg hs (momentumNorm_nonneg (z + v)))
        have hb := Real.sq_sqrt (mul_nonneg hs (momentumNorm_nonneg v))
        have hab := Real.sq_sqrt (add_nonneg
          (mul_nonneg hs (momentumNorm_nonneg (z + v)))
          (mul_nonneg hs (momentumNorm_nonneg v)))
        nlinarith [Real.sqrt_nonneg (s * momentumNorm (z + v)),
          Real.sqrt_nonneg (s * momentumNorm v),
          Real.sqrt_nonneg (s * momentumNorm (z + v) + s * momentumNorm v),
          mul_nonneg (Real.sqrt_nonneg (s * momentumNorm (z + v)))
            (Real.sqrt_nonneg (s * momentumNorm v))]
  unfold renormalizedStretchedWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [Real.sqrt_nonneg (s * momentumNorm (z + v))]

/-- Actual shell derivatives admit one common summable envelope for ALL
real shifts, with their shift cost retained explicitly. Unlike a uniform
bound on translated row sums, this is a pointwise bound and therefore can
be used in locally uniform derivative-series interchanges. Constants are
chosen before the scale, flavor, shifts, and spatial range. The exact
shell derivative cost is s^(a+b)/s. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedShell_commonShiftEnvelope (D : InfraredShellData) (a b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ j,
        ∃ B : (ℤ × ℤ) → ℝ, (∀ z, 0 ≤ B z) ∧ Summable B ∧
          (∑' z, B z) ≤ C * infraredScale D j ^ (a + b) / infraredScale D j ∧
          ∀ flavor z v,
            ‖shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b)
                (rgIntegerDisplacement z + v)‖ ≤
              B z * renormalizedStretchedWeight κ (infraredScale D j) (momentumNorm v) := by
  obtain ⟨A, c, hA, hc, hshell⟩ :=
    shellCovarianceInterpolation_uniform_bound_multiPartial D a b
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨K, hK, hsum⟩ := renormalizedRealShift_decay_sum κ D.dStar.1 hκ D.dStar.property
  refine ⟨A * K, mul_pos hA hK, fun j => ?_⟩
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  let B := fun z : ℤ × ℤ => A * s ^ (1 + (a + b)) *
    Real.exp (-κ * Real.sqrt (s * momentumNorm (rgIntegerDisplacement z)))
  have he := hsum s hs (infraredScale_le_dStar D j) 0
  simp only [add_zero] at he
  have hBs : Summable B := he.1.mul_left _
  refine ⟨B, fun z => by dsimp [B]; positivity, hBs, ?_, ?_⟩
  · change (∑' z, B z) ≤ A * K * s ^ (a + b) / s
    dsimp only [B]
    rw [tsum_mul_left]
    calc
      _ ≤ (A * s ^ (1 + (a + b))) * (K / s ^ 2) :=
        mul_le_mul_of_nonneg_left he.2 (by positivity)
      _ = _ := by rw [pow_add, pow_one]; field_simp
  · intro flavor z v
    exact (hshell j flavor _).trans
      ((mul_le_mul_of_nonneg_left
        (renormalizedShiftedDecay_pointwise s c κ hs.le hκ.le hκc
          (rgIntegerDisplacement z) v) (by positivity)).trans_eq (by
            dsimp only [B]; ring))

/-- The current continuous-test slope cannot be replaced by a function
on lattice tuples on its whole test carrier. A smooth temperate test may
vanish at every lattice tuple and still have a nonzero local slope.
This diagnoses the required test-space restriction in a position-kernel
transfer; it is not a counterexample to the source theorem.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedLocalDerivative_not_latticeSeries :
    ¬ ∃ K : (Fin 2 → ℤ × ℤ) → ℂ,
      ∀ F : RenormalizedTest 2, Function.HasTemperateGrowth F →
        renormalizedLocalDerivative 0 F 0 =
          ∑' x : Fin 2 → ℤ × ℤ, K x * F (fun i => rgIntegerDisplacement (x i)) := by
  let F : RenormalizedTest 2 := fun y => (Real.sin ((y 1).1 * Real.pi) : ℂ)
  have hF : Function.HasTemperateGrowth F := by
    let L : RenormalizedPositions 2 →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj 1)
    exact Complex.hasTemperateGrowth_ofReal.comp
      (Real.hasTemperateGrowth_sin.comp (L.hasTemperateGrowth.mul (Function.HasTemperateGrowth.const Real.pi)))
  have hz (x : Fin 2 → ℤ × ℤ) : F (fun i => rgIntegerDisplacement (x i)) = 0 := by
    change (Real.sin (((x 1).1 : ℝ) * Real.pi) : ℂ) = 0
    rw [Real.sin_int_mul_pi]
    rfl
  have hd : deriv (fun t : ℝ => (Real.sin (t * Real.pi) : ℂ)) 0 = (Real.pi : ℂ) := by
    have hh := ((Real.hasDerivAt_sin (0 * Real.pi)).comp 0
      ((hasDerivAt_id (0 : ℝ)).mul_const Real.pi)).ofReal_comp
    simpa using hh.deriv
  have he : renormalizedLocalDerivative 0 F 0 = -Complex.I * (Real.pi : ℂ) := by
    have hp : (fun t : ℝ => F (fun i => rgIntegerDisplacement 0 +
        t • renormalizedLocalDirection 0 i)) =
        fun t : ℝ => (Real.sin (t * Real.pi) : ℂ) := by
      funext t
      simp [F, rgIntegerDisplacement, renormalizedLocalDirection]
    simp only [renormalizedLocalDerivative, hp, hd]
  rintro ⟨K, hK⟩
  have hh := hK F hF
  simp only [hz, mul_zero, tsum_zero] at hh
  rw [he] at hh
  exact (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hh

/-- The scale-h low-field cutoff, as opposed to the annular shell
cutoff. Every quasi-particle slot is an image of this multiplier. Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] noncomputable def renormalizedFieldCutoff (D : InfraredShellData)
    (h : ℕ) (q : ℝ × ℝ) : ℝ :=
  D.chi (q.1 / infraredScale D h, q.2 / infraredScale D h)

/-- Actual scale-h fields are cutoff images. The residue is unrestricted;
Fourier support is a consequence, not a premise of a tree vertex. §5.4.1 [`sec:infrared-scales`]. This is the momentum representative of one field slot. -/
structure RenormalizedScaleField (D : InfraredShellData) (h : ℕ) where
  residue : (ℝ × ℝ) → ℂ

/-- The momentum representative includes the prescribed cutoff. -/
@[expose] noncomputable def RenormalizedScaleField.spectrum
    {D : InfraredShellData} {h : ℕ} (φ : RenormalizedScaleField D h)
    (q : ℝ × ℝ) : ℂ := (renormalizedFieldCutoff D h q : ℂ) * φ.residue q

/-- Cutoff images vanish outside the scale-h momentum region, for every
raw field. §5.4.1 [`sec:infrared-scales`]. -/
theorem RenormalizedScaleField.support {D : InfraredShellData} {h : ℕ}
    (φ : RenormalizedScaleField D h) :
    Function.support φ.spectrum ⊆ {q | momentumNorm q < 2 * infraredScale D h} := by
  intro q hq
  have hs : 0 < infraredScale D h := by simp [infraredScale, D.dStar.property]
  by_contra hn
  have hz : renormalizedFieldCutoff D h q = 0 := by
    apply D.chi_zero
    rw [momentumNorm_div q _ hs]
    exact (le_div_iff₀ hs).mpr (le_of_not_gt hn)
  exact hq (by simp [RenormalizedScaleField.spectrum, hz])

/-- The carrier is stable under Fourier multipliers. This applies to
field derivatives without imposing any conservation law on the kernel. -/
@[expose] def RenormalizedScaleField.multiply {D : InfraredShellData} {h : ℕ}
    (φ : RenormalizedScaleField D h) (m : (ℝ × ℝ) → ℂ) :
    RenormalizedScaleField D h := ⟨fun q => m q * φ.residue q⟩

@[simp] theorem RenormalizedScaleField.multiply_spectrum {D : InfraredShellData} {h : ℕ}
    (φ : RenormalizedScaleField D h) (m : (ℝ × ℝ) → ℂ) (q : ℝ × ℝ) :
    (φ.multiply m).spectrum q = m q * φ.spectrum q := by
  simp [RenormalizedScaleField.multiply, RenormalizedScaleField.spectrum, mul_left_comm]

/-- A derivative of order r on a scale-h field costs (2 s_h)^r,
pointwise on its actual spectrum. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem RenormalizedScaleField.momentumPower_bound {D : InfraredShellData} {h : ℕ}
    (φ : RenormalizedScaleField D h) (r : ℕ) (q : ℝ × ℝ) :
    momentumNorm q ^ r * ‖φ.spectrum q‖ ≤
      (2 * infraredScale D h) ^ r * ‖φ.spectrum q‖ := by
  by_cases hz : φ.spectrum q = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (momentumNorm_nonneg q) (φ.support hz).le r) (norm_nonneg _)

/-- One cutoff image per ordered external field slot. This retains the
whole tuple of momenta, with no flavor-conservation restriction. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] noncomputable def renormalizedScaleFieldProduct {D : InfraredShellData} {h n : ℕ}
    (φ : Fin n → RenormalizedScaleField D h) (q : Fin n → ℝ × ℝ) : ℂ :=
  ∏ i, (φ i).spectrum (q i)

/-- Every slot of a nonzero field product is in the scale cutoff region.
No support assumption is passed to the node. -/
theorem renormalizedScaleFieldProduct_support {D : InfraredShellData} {h n : ℕ}
    (φ : Fin n → RenormalizedScaleField D h) (q : Fin n → ℝ × ℝ)
    (hq : renormalizedScaleFieldProduct φ q ≠ 0) :
    ∀ i, momentumNorm (q i) < 2 * infraredScale D h := by
  intro i
  exact (φ i).support ((Finset.prod_ne_zero_iff.mp hq) i (Finset.mem_univ i))

/-- A smooth chart representative for the local slope. The enlarged
cutoff is one on every scale-h field spectrum. It vanishes before the
chart boundary, so its periodic extension is a true lattice multiplier.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] noncomputable def renormalizedSlopeSymbol (D : InfraredShellData)
    (h : ℕ) (axis : Fin 2) (q : ℝ × ℝ) : ℂ :=
  ((if axis = 0 then q.1 else q.2 : ℝ) : ℂ) *
    (D.chi (q.1 / (2 * infraredScale D h), q.2 / (2 * infraredScale D h)) : ℂ)

/-- On the physical field carrier, the chart symbol is exactly q_a,
including on the transition region of the field cutoff. -/
theorem renormalizedSlopeSymbol_on_field (D : InfraredShellData)
    (h : ℕ) (axis : Fin 2) (φ : RenormalizedScaleField D h) (q : ℝ × ℝ) :
    renormalizedSlopeSymbol D h axis q * φ.spectrum q =
      ((if axis = 0 then q.1 else q.2 : ℝ) : ℂ) * φ.spectrum q := by
  by_cases hz : φ.spectrum q = 0
  · simp [hz]
  have hs : 0 < 2 * infraredScale D h := by
    have : 0 < infraredScale D h := by simp [infraredScale, D.dStar.property]
    positivity
  have hone := D.chi_one (q.1 / (2 * infraredScale D h), q.2 / (2 * infraredScale D h))
    (by rw [momentumNorm_div q _ hs]; exact (div_le_one hs).mpr (φ.support hz).le)
  simp [renormalizedSlopeSymbol, hone]

/-- The slope's chart representative is smooth, with smoothness meaning
all finite derivative orders. -/
theorem renormalizedSlopeSymbol_contDiff (D : InfraredShellData) (h : ℕ) (axis : Fin 2) :
    ContDiff ℝ ∞ (renormalizedSlopeSymbol D h axis) := by
  unfold renormalizedSlopeSymbol
  apply ContDiff.mul
  · split_ifs <;> exact Complex.ofRealCLM.contDiff.comp (by fun_prop)
  · exact Complex.ofRealCLM.contDiff.comp (D.chi_gevreyTwo.1.comp (by fun_prop))

/-- The slope symbol vanishes at radius 4 s_h, inside the chart boundary
because 4 d_* < pi. This is proved for the actual chosen cutoff. -/
theorem renormalizedSlopeSymbol_zero (D : InfraredShellData) (h : ℕ) (axis : Fin 2)
    (q : ℝ × ℝ) (hq : 4 * infraredScale D h ≤ momentumNorm q) :
    renormalizedSlopeSymbol D h axis q = 0 := by
  have hs : 0 < 2 * infraredScale D h := by
    have : 0 < infraredScale D h := by simp [infraredScale, D.dStar.property]
    positivity
  have hz := D.chi_zero (q.1 / (2 * infraredScale D h), q.2 / (2 * infraredScale D h))
    (by rw [momentumNorm_div q _ hs]; apply (le_div_iff₀ hs).mpr; linarith)
  simp [renormalizedSlopeSymbol, hz]

/-- The slope symbol on the unit Fourier torus, in the exact physical
momentum units q = 2 pi x. -/
@[expose] noncomputable def renormalizedSlopeChart (D : InfraredShellData)
    (h : ℕ) (axis : Fin 2) (x : Fin 2 → ℝ) : ℂ :=
  renormalizedSlopeSymbol D h axis (2 * Real.pi * x 0, 2 * Real.pi * x 1)

/-- The slope chart is zero on and outside every identified face, so
its central torus lift is continuous. -/
theorem renormalizedSlopeChart_boundary_zero (D : InfraredShellData) (h : ℕ)
    (axis : Fin 2) (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) :
    renormalizedSlopeChart D h axis x = 0 := by
  obtain ⟨i, hi⟩ := hx
  let q : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
  have hcomp : |2 * Real.pi * x i| ≤ momentumNorm q := by
    fin_cases i
    · exact (norm_fst_le q).trans (momentumProductNorm_le q)
    · exact (norm_snd_le q).trans (momentumProductNorm_le q)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hcomp
  apply renormalizedSlopeSymbol_zero
  have hscale := infraredScale_le_dStar D h
  have hchart := D.chart_radius
  nlinarith [Real.pi_pos]

/-- Every smooth chart symbol vanishing outside the central cube has
absolutely summable lattice coefficients. The proof uses its Schwartz
Fourier transform; no summability premise is attached to a field or tree.
This is the kernel transfer needed for the cutoff slope (§5.4.1 [`sec:infrared-scales`]). -/
theorem renormalizedSmoothChart_coefficients_schwartz
    (f : (Fin 2 → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x, (∃ i, 1 / 2 ≤ |x i|) → f x = 0) :
    ∃ G : SchwartzMap ReferenceSamplingPlane ℂ, ∀ z,
      UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) z =
        G (referenceLatticePoint z) := by
  let g : ReferenceSamplingPlane → ℂ := fun y => f (WithLp.ofLp y)
  have hg : ContDiff ℝ ∞ g := hf.comp (by fun_prop)
  have hgs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    intro y hy
    have hcoord : ∀ i, |WithLp.ofLp y i| < 1 / 2 := by
      intro i
      by_contra hn
      exact hy (hz _ ⟨i, le_of_not_gt hn⟩)
    have hb : ‖y‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs]
      apply Real.sqrt_le_iff.mpr
      constructor
      · norm_num
      · have h0 := hcoord 0; have h1 := hcoord 1
        nlinarith [abs_nonneg (WithLp.ofLp y 0), abs_nonneg (WithLp.ofLp y 1),
          mul_self_le_mul_self (abs_nonneg (WithLp.ofLp y 0)) h0.le,
          mul_self_le_mul_self (abs_nonneg (WithLp.ofLp y 1)) h1.le]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb
  let G : SchwartzMap ReferenceSamplingPlane ℂ := hgs.toSchwartzMap hg
  have hcoeff (z : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) z =
        𝓕 G (referenceLatticePoint z) := by
    rw [← referencePeriodizedTorus_fourierCoeff_eq G]
    · change UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) z =
        UnitAddTorus.mFourierCoeff (referencePeriodizedTorus f) z
      rw [infraredCentralTorusLift_fourierCoeff f hz,
        referencePeriodizedTorus_fourierCoeff hf.continuous]
      intro x hx
      apply hz x
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, by linarith⟩
    · intro x hx
      apply hz x
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, by linarith⟩
  exact ⟨𝓕 G, hcoeff⟩

/-- The Schwartz representation supplies absolute summability of
lattice chart coefficients. -/
theorem renormalizedSmoothChart_coefficients_summable
    (f : (Fin 2 → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x, (∃ i, 1 / 2 ≤ |x i|) → f x = 0) :
    Summable (UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f)) := by
  obtain ⟨G, hG⟩ := renormalizedSmoothChart_coefficients_schwartz f hf hz
  rw [show UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) =
    (fun z => G (referenceLatticePoint z)) from funext hG]
  exact referenceSchwartz_lattice_summable G

/-- Polynomial lattice moments of a Schwartz function are summable at
all finite orders. The quadratic polynomial weight is smooth even at
zero, which avoids differentiating the Euclidean radius there. -/
theorem renormalizedSchwartz_lattice_polynomialMoments
    (G : SchwartzMap ReferenceSamplingPlane ℂ) (r : ℕ) :
    Summable (fun z : Fin 2 → ℤ =>
      (1 + (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2) ^ r * ‖G (referenceLatticePoint z)‖) := by
  let p : ReferenceSamplingPlane → ℝ := fun x =>
    (1 + WithLp.ofLp x 0 ^ 2 + WithLp.ofLp x 1 ^ 2) ^ r
  have hp : Function.HasTemperateGrowth p := by
    let L : ReferenceSamplingPlane →L[ℝ] (Fin 2 → ℝ) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
    have h0 := ((ContinuousLinearMap.proj 0).comp L).hasTemperateGrowth
    have h1 := ((ContinuousLinearMap.proj 1).comp L).hasTemperateGrowth
    exact (((Function.HasTemperateGrowth.const (1 : ℝ)).add (h0.pow 2)).add (h1.pow 2)).pow r
  have hs := referenceSchwartz_lattice_norm_summable (SchwartzMap.smulLeftCLM ℂ p G)
  have he (z : Fin 2 → ℤ) :
      ‖SchwartzMap.smulLeftCLM ℂ p G (referenceLatticePoint z)‖ =
        (1 + (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2) ^ r * ‖G (referenceLatticePoint z)‖ := by
    rw [SchwartzMap.smulLeftCLM_apply_apply hp, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ p (referenceLatticePoint z) by dsimp [p]; positivity)]
    rfl
  simpa only [he] using hs

/-- Every polynomial spatial moment of a smooth chart kernel is proved
summable. This is qualitative regularity; the source vertex estimate
additionally needs constants with uniform scale and degree dependence. -/
theorem renormalizedSmoothChart_coefficients_polynomialMoments
    (f : (Fin 2 → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x, (∃ i, 1 / 2 ≤ |x i|) → f x = 0) (r : ℕ) :
    Summable (fun z : Fin 2 → ℤ =>
      (1 + (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2) ^ r *
        ‖UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) z‖) := by
  obtain ⟨G, hG⟩ := renormalizedSmoothChart_coefficients_schwartz f hf hz
  simp_rw [hG]
  exact renormalizedSchwartz_lattice_polynomialMoments G r

/-- An absolutely convergent lattice Fourier series represents the
actual slope chart on the whole central cube. -/
theorem renormalizedSlopeChart_latticeSeries (D : InfraredShellData) (h : ℕ)
    (axis : Fin 2) :
    let f := renormalizedSlopeChart D h axis
    Summable (UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f)) ∧
    ∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) →
      HasSum (fun z => UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) z *
        UnitAddTorus.mFourier z (fun i => (x i : UnitAddCircle))) (f x) := by
  let f := renormalizedSlopeChart D h axis
  have hf : ContDiff ℝ ∞ f := (renormalizedSlopeSymbol_contDiff D h axis).comp (by fun_prop)
  have hz := renormalizedSlopeChart_boundary_zero D h axis
  have hs := renormalizedSmoothChart_coefficients_summable f hf hz
  refine ⟨hs, fun x hx => ?_⟩
  let F : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨infraredCentralTorusLift f, infraredCentralTorusLift_continuous hf.continuous hz⟩
  have hh := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs
    (fun i => (x i : UnitAddCircle))
  rw [show F (fun i => (x i : UnitAddCircle)) = f x from
    infraredCentralTorusLift_coe f hz x hx] at hh
  change HasSum (fun z => UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) z •
    UnitAddTorus.mFourier z (fun i => (x i : UnitAddCircle))) (f x) at hh
  exact hh

/-- The lattice slope kernel is the Fourier coefficient of its smooth
periodic chart representative. Its series acts on physical cutoff fields,
not on arbitrary continuous test values. §5.4.1 [`sec:infrared-scales`]. -/
@[expose] noncomputable def renormalizedSlopeKernel (D : InfraredShellData)
    (h : ℕ) (axis : Fin 2) (z : Fin 2 → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff
    (infraredCentralTorusLift (renormalizedSlopeChart D h axis)) z

/-- Absolute convergence of the slope kernel is derived from smooth
compact support. There is no summability hypothesis on a node. -/
theorem renormalizedSlopeKernel_norm_summable (D : InfraredShellData) (h : ℕ)
    (axis : Fin 2) : Summable (fun z => ‖renormalizedSlopeKernel D h axis z‖) :=
  (renormalizedSlopeChart_latticeSeries D h axis).1.norm

/-- The actual cutoff slope kernel has all finite polynomial moments,
so it can pair with polynomially growing spatial jets. -/
theorem renormalizedSlopeKernel_polynomialMoments (D : InfraredShellData)
    (h : ℕ) (axis : Fin 2) (r : ℕ) :
    Summable (fun z : Fin 2 → ℤ =>
      (1 + (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2) ^ r *
        ‖renormalizedSlopeKernel D h axis z‖) := by
  apply renormalizedSmoothChart_coefficients_polynomialMoments
  · exact (renormalizedSlopeSymbol_contDiff D h axis).comp (by fun_prop)
  · exact renormalizedSlopeChart_boundary_zero D h axis

/-- The absolutely convergent lattice kernel implements the genuine
slope multiplier on every cutoff-image field, at every momentum. The
phase is the unit-torus character at q/(2 pi), so integer translations
have exactly the physical exp(i z.q) convention. §5.4.1 [`sec:infrared-scales`]. -/
theorem renormalizedSlopeKernel_on_field (D : InfraredShellData) (h : ℕ)
    (axis : Fin 2) (φ : RenormalizedScaleField D h) (q : ℝ × ℝ) :
    HasSum (fun z => renormalizedSlopeKernel D h axis z *
      UnitAddTorus.mFourier z
        ![(q.1 / (2 * Real.pi) : UnitAddCircle), (q.2 / (2 * Real.pi) : UnitAddCircle)] *
      φ.spectrum q)
      (((if axis = 0 then q.1 else q.2 : ℝ) : ℂ) * φ.spectrum q) := by
  by_cases hz : φ.spectrum q = 0
  · simp only [hz, mul_zero]
    exact hasSum_zero
  let x : Fin 2 → ℝ := ![q.1 / (2 * Real.pi), q.2 / (2 * Real.pi)]
  have hx : ∀ i, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro i
    have hprod := momentumProductNorm_le q
    have hq : momentumNorm q < Real.pi := by
      have hscale := infraredScale_le_dStar D h
      have hchart := D.chart_radius
      have hpos := D.dStar.property
      have hh : momentumNorm q < 2 * infraredScale D h := φ.support hz
      linarith
    have hc : |if i = 0 then q.1 else q.2| ≤ momentumNorm q := by
      split_ifs
      · exact (norm_fst_le q).trans hprod
      · exact (norm_snd_le q).trans hprod
    have hab : |x i| ≤ 1 / 2 := by
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · simp only [x, Matrix.cons_val_zero, ite_true] at *
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
        linarith
      · simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero,
          show (1 : Fin 2) ≠ 0 by decide, ite_false] at *
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
        linarith
    exact abs_le.mp hab
  have hh := ((renormalizedSlopeChart_latticeSeries D h axis).2 x hx).mul_right
    (φ.spectrum q)
  have he : renormalizedSlopeChart D h axis x = renormalizedSlopeSymbol D h axis q := by
    unfold renormalizedSlopeChart
    congr 1
    dsimp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext <;> field_simp
  rw [he, renormalizedSlopeSymbol_on_field] at hh
  convert hh using 1
  funext z
  congr 2

/-- The lattice torus character uses the source physical momentum and
positive relative-position Fourier phase, with no residual 2 pi factor. -/
theorem renormalizedLatticeCharacter_phase (q : ℝ × ℝ) (z : Fin 2 → ℤ) :
    UnitAddTorus.mFourier z
      ![(q.1 / (2 * Real.pi) : UnitAddCircle), (q.2 / (2 * Real.pi) : UnitAddCircle)] =
      Complex.exp (Complex.I * (sourceMomentumDot q ((z 0 : ℝ), (z 1 : ℝ)) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply,
    sourceMomentumDot, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_intCast]
  rw [← Complex.exp_add]
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> simp only [Complex.ofReal_one, mul_one]
  <;> ring

/-- The new lattice kernel agrees with the EXISTING local derivative
on cutoff-field Fourier tests. Both ordered slots are actual cutoff
images; no spatial series on unrestricted smooth tests is asserted.
The anchor and all Fourier-normalization conventions are retained. -/
theorem renormalizedLocalDerivative_cutoffField_latticeSeries
    (D : InfraredShellData) (h : ℕ) (axis : Fin 2)
    (φ : Fin 2 → RenormalizedScaleField D h) (q : Fin 2 → ℝ × ℝ) (a : ℤ × ℤ) :
    HasSum (fun z : Fin 2 → ℤ => renormalizedSlopeKernel D h axis z *
      renormalizedFourierTest q
        ![rgIntegerDisplacement a,
          rgIntegerDisplacement a + ((z 0 : ℝ), (z 1 : ℝ))] *
      renormalizedScaleFieldProduct φ q)
      (renormalizedLocalDerivative axis (renormalizedFourierTest q) a *
        renormalizedScaleFieldProduct φ q) := by
  have hh := (renormalizedSlopeKernel_on_field D h axis (φ 1) (q 1)).mul_right
    ((φ 0).spectrum (q 0))
  have he (z : Fin 2 → ℤ) : renormalizedFourierTest q
      ![rgIntegerDisplacement a,
        rgIntegerDisplacement a + ((z 0 : ℝ), (z 1 : ℝ))] =
      UnitAddTorus.mFourier z
        ![((q 1).1 / (2 * Real.pi) : UnitAddCircle),
          ((q 1).2 / (2 * Real.pi) : UnitAddCircle)] := by
    rw [renormalizedLatticeCharacter_phase]
    simp [renormalizedFourierTest, Fin.sum_univ_two, sourceMomentumDot]
  simp_rw [he, renormalizedLocalDerivative_fourier]
  convert hh using 1
  · funext z
    simp only [renormalizedScaleFieldProduct, Fin.prod_univ_two]
    ring
  · simp only [renormalizedScaleFieldProduct, Fin.prod_univ_two]
    ring

/-- Polynomial kernel moments supply every parameter jet of an actual
spatial series, with an explicit summable envelope before differentiation.
This is qualitative closure; moment masses are retained in the bound.
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedKernelSeries_parameterJets {E P I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (K : I → ℂ) (x : I → P)
    (hm : ∀ r : ℕ, Summable (fun i => ‖K i‖ * (1 + ‖x i‖) ^ r))
    (F : E × P → ℂ) (hF : Function.HasTemperateGrowth F) :
    Function.HasTemperateGrowth (fun p => ∑' i, K i * F (p, x i)) ∧
    ∀ d, ∃ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p,
      Summable (fun i => ‖iteratedFDeriv ℝ d (fun q => K i * F (q, x i)) p‖) ∧
      iteratedFDeriv ℝ d (fun q => ∑' i, K i * F (q, x i)) p =
        ∑' i, iteratedFDeriv ℝ d (fun q => K i * F (q, x i)) p ∧
      ‖iteratedFDeriv ℝ d (fun q => ∑' i, K i * F (q, x i)) p‖ ≤
        (C * ∑' i, ‖K i‖ * (1 + ‖x i‖) ^ r) * (1 + ‖p‖) ^ r := by
  let f := fun i p => K i * F (p, x i)
  have hslice i : ContDiff ℝ ∞ (fun p : E => F (p, x i)) :=
    hF.1.comp (contDiff_id.prodMk contDiff_const)
  have hf i : ContDiff ℝ ∞ (f i) := by
    exact (hF.1.comp (contDiff_id.prodMk contDiff_const)).const_smul (K i)
  choose r C hC hd using hF.norm_iteratedFDeriv_le_uniform
  let b := fun d i => C d * (‖K i‖ * (1 + ‖x i‖) ^ r d)
  have hb d : Summable (b d) := (hm (r d)).mul_left (C d)
  have hj d i p : ‖iteratedFDeriv ℝ d (f i) p‖ ≤
      b d i * (1 + ‖p‖) ^ r d := by
    have hp : 1 + ‖(p, x i)‖ ≤ (1 + ‖p‖) * (1 + ‖x i‖) := by
      rw [Prod.norm_def]
      have hp0 := norm_nonneg p
      have hx0 := norm_nonneg (x i)
      rcases le_total ‖p‖ ‖x i‖ with h | h
      · rw [max_eq_right h]; nlinarith [mul_nonneg hp0 hx0]
      · rw [max_eq_left h]; nlinarith [mul_nonneg hp0 hx0]
    have h := (renormalizedParameterSlice_jet_le F hF.1 d p (x i)).trans
      (hd d d le_rfl (p, x i))
    have h' := h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hp (r d)) (hC d))
    change ‖iteratedFDeriv ℝ d (fun p => K i • F (p, x i)) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply'
      ((hslice i).of_le (by simp)).contDiffAt, norm_smul]
    exact (mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans_eq (by
      dsimp [b]; rw [mul_pow]; ring)
  have hs := renormalizedWeightedSeries_orderWeights f b
    (fun d p => (1 + ‖p‖) ^ r d)
    (fun _ => (continuous_const.add continuous_norm).pow _) (fun _ _ => by positivity)
    hf hb (fun d i => mul_nonneg (hC d)
      (mul_nonneg (norm_nonneg _) (by positivity))) hj
  refine ⟨⟨hs.1, fun d => ⟨r d, C d * ∑' i, ‖K i‖ * (1 + ‖x i‖) ^ r d,
    fun p => ?_⟩⟩, fun d => ⟨r d, C d, hC d, fun p => ?_⟩⟩
  · simpa only [b, tsum_mul_left] using (hs.2 d p).2.2
  · simpa only [f, b, tsum_mul_left] using hs.2 d p

/-- The actual cutoff slope kernel can be paired with arbitrary jointly
temperate parameterized tests. All differentiated spatial series converge
absolutely; their masses remain explicit, rather than being replaced by
an unproved scale-uniform estimate. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedSlopeKernel_parameterSeries_temperate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : InfraredShellData) (h : ℕ) (axis : Fin 2)
    (F : E × (ℝ × ℝ) → ℂ) (hF : Function.HasTemperateGrowth F) :
    Function.HasTemperateGrowth (fun p => ∑' z : Fin 2 → ℤ,
      renormalizedSlopeKernel D h axis z * F (p, ((z 0 : ℝ), (z 1 : ℝ)))) := by
  apply (renormalizedKernelSeries_parameterJets
    (renormalizedSlopeKernel D h axis) (fun z => ((z 0 : ℝ), (z 1 : ℝ)))
    (fun r => ?_) F hF).1
  have hm := (renormalizedSlopeKernel_polynomialMoments D h axis r).mul_left (2 ^ r : ℝ)
  apply hm.of_nonneg_of_le (fun _ => by positivity)
  intro z
  have hn : ‖((z 0 : ℝ), (z 1 : ℝ))‖ ≤
      1 + (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    apply max_le <;> apply abs_le.mpr <;> constructor <;>
      nlinarith [sq_nonneg ((z 0 : ℝ) - 1 / 2), sq_nonneg ((z 0 : ℝ) + 1 / 2),
        sq_nonneg ((z 1 : ℝ) - 1 / 2), sq_nonneg ((z 1 : ℝ) + 1 / 2),
        sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ)]
  have hp : (1 + ‖((z 0 : ℝ), (z 1 : ℝ))‖) ^ r ≤
      (2 * (1 + (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2)) ^ r := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ)]
  calc
    _ ≤ ‖renormalizedSlopeKernel D h axis z‖ *
        (2 * (1 + (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2)) ^ r :=
      mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := by rw [mul_pow]; ring

/-- Mixed ordered field derivatives have the product of their exact
per-slot scale costs. Constants do not depend on field count or history;
the only degree cost is the explicit factor 2^(sum_i r_i).
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedScaleFieldProduct_momentumPowers_bound
    {D : InfraredShellData} {h n : ℕ} (φ : Fin n → RenormalizedScaleField D h)
    (r : Fin n → ℕ) (q : Fin n → ℝ × ℝ) :
    (∏ i, momentumNorm (q i) ^ r i) * ‖renormalizedScaleFieldProduct φ q‖ ≤
      (2 * infraredScale D h) ^ (∑ i, r i) * ‖renormalizedScaleFieldProduct φ q‖ := by
  by_cases hz : renormalizedScaleFieldProduct φ q = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro i _; exact pow_nonneg (momentumNorm_nonneg _) _
  · intro i _
    exact pow_le_pow_left₀ (momentumNorm_nonneg _)
      (renormalizedScaleFieldProduct_support φ q hz i).le _

/-- Cutoff support alone does not supply the quadratic Taylor gain
in the balanced cross-flavor sector. The missing ingredient is the
physical Fermi-phase translation constraint of §5.4.1 [`sec:infrared-scales`].
This is a carrier diagnostic, not a counterexample to the source lemma. -/
theorem renormalizedCrossFlavor_cutoff_no_quadraticMomentGain
    (D : InfraredShellData) (h : ℕ) :
    let φ : Fin 2 → RenormalizedScaleField D h := fun _ => ⟨fun _ => 1⟩
    ¬ ∃ C : ℝ, ∀ (q : Fin 2 → ℝ × ℝ) (x : RenormalizedPositions 2),
      ‖renormalizedTestRemainder 2 ![0, 3] (renormalizedFourierTest q) x *
        renormalizedScaleFieldProduct φ q‖ ≤
      C * (2 * infraredScale D h * ‖x - renormalizedCollapsed x‖) ^ 2 *
        ‖renormalizedScaleFieldProduct φ q‖ := by
  dsimp only
  rintro ⟨C, hC⟩
  have hbad := hC (fun _ => 0) (fun _ => 0)
  have hone := D.chi_one (0, 0) (by simp [momentumNorm])
  norm_num [renormalizedTestRemainder, renormalizedTestLocalization,
    InfraredQuadraticLabels, renormalizedFourierTest, sourceMomentumDot,
    renormalizedCollapsed, renormalizedScaleFieldProduct,
    RenormalizedScaleField.spectrum, renormalizedFieldCutoff, hone] at hbad
  have hc : renormalizedCollapsed (fun _ : Fin 2 => (0 : ℝ × ℝ)) = (fun _ => 0) := rfl
  norm_num [hc] at hbad

end TiltedIsing.Impl.RG

/-!

No source node is claimed complete.

### Compiled progress

RenormalizedScaleField stores the unrestricted raw momentum field; its
spectrum is exactly chi(q/s_h) times that field. The support theorem is
proved from the chosen cutoff, with no support premise on a vertex.
The ordered product has the same property in EVERY slot.

The local slope is represented by

 m_{h,a}(q) = q_a chi(q/(2 s_h)).

It equals q_a on the spectrum of every cutoff field and vanishes for
|q| >= 4 s_h < pi. Thus its periodic chart representative has an actual
lattice coefficient kernel K_{h,a}. The lattice series is absolutely
convergent, and all polynomial moments of K are summable. The equality
with the EXISTING renormalizedLocalDerivative is compiled for cutoff-field
Fourier tests, at every anchor, with the exact physical character
exp(i z.q). This supersedes the earlier whole-test-carrier representation
obstruction on these generators. It is not a claim about all unrestricted
temperate tests.

All derivative orders on the field spectrum have the explicit cost
(2 s_h)^r. For ordered products the cost is (2 s_h)^(sum_i r_i).
No field-count constant is hidden in this assertion.

### Remaining concrete recursive obligation

The cutoff-field carrier is constructed here; it has NOT yet replaced
the coupled-test domain in the structural induction. The Fourier-generator
identity has NOT been transported through the actual recursive spatial
sums and ordered Taylor interpolation channels. No equality of a
nonconvergent tsum is being used to assert that transport.

Even for the slope, qualitative polynomial-moment summability proved
here is weaker than the estimate required for the induction:

 sum_z |K_{h,a}(z)| exp(kappa sqrt(s_h |z|))
 (1+s_h |z|)^r <= C_r s_h, uniformly in h.

The constant C_r must be fixed before h and must be controlled when the
parent chooses its derivative order. No such uniform constant is inferred
from the Schwartz representation.

For actual recursive children, let T_l be the tensor fold over a suffix l
of the ordered child list, with the actual treeFunctional children. The
missing joint envelope, before exchanging sums, derivatives and Taylor
integrals, is

 ||D_y^d T_l(update x i y)|| <= W_{l,i,d}(y) / m!
 * sum_channels [C_channel product_t M_t product_edges B_edge].

Here M_t must be the child's marked weighted majorant obtained by the
strengthened child induction, including all localization insertion
channels. Neither an arbitrary temperate-growth constant nor the newly
proved qualitative kernel moments supply this majorant. The source
requires uniform constants in degree, spatial range, and tree depth.

For child degrees f_t with sum_t f_t = 2q+n, the contraction/Gram mass is
s_h^(q-2(m-1)). Child engineering masses contribute
s_h^(2m-q-n/2), leaving s_h^(2-n/2). A derivative of order r on the external
field costs s_parent^r, while its child moment must supply s_child^(-r).
For a scale gap d_t the required normalized gain is therefore

 2^(-(f_t/2+r(f_t)-2-C epsilon f_t) d_t),
 r(2)=2, r(4)=1, r(f)=0 for even f>=6.

The exponent must be >=15/16; 7/8 is reserved along the marked path and
the remaining 1/16 sums intermediate scales. The joint channel estimate
must preserve the branching factorial and degree reserve.

Until this quantitative recursive transfer is proved, hvertex is not
discharged. Consequently unconditional weighted comparison, the R0 and
marked endpoint tree sums, one-parameter-derivative estimates, polydisc
analyticity, #short-memory-summation, #truncation-limit and the main theorem
remain unproved. Endpoint verification is the separate dependency.
### Helper statements

```lean
theorem renormalizedSlopeKernel_polynomialMoments (D: InfraredShellData)
 (h: ℕ) (axis: Fin 2) (r: ℕ):
 Summable (fun z: Fin 2 → ℤ =>
 (1 + (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2) ^ r *
 ‖renormalizedSlopeKernel D h axis z‖)
```

```lean
theorem renormalizedLocalDerivative_cutoffField_latticeSeries
 (D: InfraredShellData) (h: ℕ) (axis: Fin 2)
 (φ : Fin 2 → RenormalizedScaleField D h) (q: Fin 2 → ℝ × ℝ) (a: ℤ × ℤ):
 HasSum (fun z: Fin 2 → ℤ => renormalizedSlopeKernel D h axis z *
 renormalizedFourierTest q
 ![rgIntegerDisplacement a,
 rgIntegerDisplacement a + ((z 0 : ℝ), (z 1 : ℝ))] *
 renormalizedScaleFieldProduct φ q)
 (renormalizedLocalDerivative axis (renormalizedFourierTest q) a *
 renormalizedScaleFieldProduct φ q)
```

```lean
theorem renormalizedScaleFieldProduct_momentumPowers_bound
 {D: InfraredShellData} {h n: ℕ} (φ : Fin n → RenormalizedScaleField D h)
 (r: Fin n → ℕ) (q: Fin n → ℝ × ℝ):
 (∏ i, momentumNorm (q i) ^ r i) * ‖renormalizedScaleFieldProduct φ q‖ ≤
 (2 * infraredScale D h) ^ (∑ i, r i) * ‖renormalizedScaleFieldProduct φ q‖
```

* Polynomial moments: D is the actual shell datum; h, axis and r are
 universal. The conclusion is summability of each finite quadratic
 polynomial weight, without an unproved scale-uniform mass assertion.
* Cutoff-field derivative transfer: phi has one actual cutoff image per
 ordered slot; q and a are arbitrary. The conclusion is a HasSum identity
 with the existing derivative and existing relative Fourier test. The
 cutoff support follows from the carrier, rather than an added premise.
* Mixed derivative scale cost: D, h and field count n are arbitrary;
 r records every ordered slot derivative order, and the total order is
 the finite sum in the exponent. The conclusion is the exact pointwise
 spectral power bound, including zero fields and the empty product.
-/

/-!
## Recursive closure

No source node is claimed complete.

Compiled additions (statements are given verbatim above):
* renormalizedTensorSeriesFold_orderWeights: actual ordered fold,
 all derivative-series identities and masses, order-dependent weights.
* RenormalizedTensorOrderJetTails and
 renormalizedTensorSeries_smoothTails_of_orderJets: raw suffix envelopes
 imply smoothness of the actual evaluated tails.
* renormalizedKernelSeries_parameterJets: all polynomial kernel moments
 imply temperate closure, absolute differentiated series and explicit
 parameter-jet bounds. The moment masses are not suppressed.
* renormalizedSlopeKernel_parameterSeries_temperate: this closure applies
 to the actual cutoff slope kernel, using its proved polynomial moments.
* renormalizedCrossFlavor_cutoff_no_quadraticMomentGain: the quadratic
 spatial-moment gain is false on the cutoff-field carrier alone.

Concrete obstruction to the all-sector vertex estimate:
For alpha = ![0,3] (black,+; white,-), q = 0, and x = 0,
R_alpha FourierTest_q(x) times the cutoff-field product is 1.
The putative bound C (2 s_h ||x-collapse x||)^2 times the field-product
norm is 0. The diagnostic proves there is NO C making that bound hold.
Thus cutoff support does not itself furnish the two Taylor powers.
With f=2 and no Taylor gain, the normalized scale-gap exponent is
f/2 + r - 2 - C epsilon f = -1 - 2 C epsilon, rather than
1 - 2 C epsilon >= 15/16. The corresponding factor grows like
2^((1+2 C epsilon)d), instead of supplying short memory.

§5.4.1 [`sec:infrared-scales`] says: "Translation invariance excludes a quadratic term connecting distinct Fermi points" (a statement about quadratic kernels). No source error is asserted. The
existing generic ordered-kernel carrier and cutoff fields do not encode
this physical Fermi-phase constraint. Proving it for the physical kernels is needed before this vertex closure, not
merely for the later localization statement. No flavor-conservation
premise was added. The quantitative marked-mass envelope for actual
recursive children also remains unproved; qualitative temperate constants
are not substituted for the marked majorants.

Consequently hvertex, unconditional comparison, short-memory summation,
R0/marked-endpoint estimates, analytic/truncation limits, and the main node
are not certified. Endpoint verification still uses the separate 
bulk-first-step dependency. There are no completed node statements.
-/
