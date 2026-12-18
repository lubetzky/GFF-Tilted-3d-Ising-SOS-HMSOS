-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceFlowGrowth
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic

/-!
# `prop:source-flow-bound`, first part: the causal affine recursion and its memory bounds

Proposition 5.31 [`prop:source-flow-bound`]. The proposition's first part asserts that along the physical bulk flow the
local source coefficients `Γ_j` satisfy the exact causal affine recursion `eq:source-flow-recursion`
`Γ_{j+1} = (1 + z_{j+1})⁻¹ Γ_j + Σ_{k ≤ j} M_{j,k} Γ_k + h_j`, with `M_{j,k}`, `h_j` depending only on
the zero-source flow and the initial source remainders, and `‖M_{j,k}‖ ≤ C d_β 2^{-ϑ(j-k)}`,
`|h_j| ≤ C d_β 2^{-ϑ j}`. Its proof (the proof of Proposition 5.31 [`prop:source-flow-bound`]): "Differentiate a connected tree once at zero source. Its unique source
endpoint is a local `Γ_k` or an initial remainder. Propagation of a lone local bilinear gives `(1+z_{j+1})^{-1}Γ_j`. Every other contribution to `M_{j,k}` contains an ordinary endpoint of size
`O(d_β)`. … For `h_j` the mark is on scale zero. … a free one-source remainder is quadratic with zero local jet and needs an ordinary endpoint to generate such a jet."

This file proves the first part for a LINEAR one-source flow organized by scales: after
differentiating once in the source, the state at scale `j` is the pair `(Γ_j, ρ_j)` of the local
coefficient (`E`, the finite-dimensional vector of eq. (5.27) [`eq:local-edge-source`]) and the localized remainder
(`X`), and one step is a continuous linear map. Two layers.

* **Blocks** (`SourceFlowBlocks`): `Γ_{j+1} = ζ_j Γ_j + α_j Γ_j + b_j ρ_j`,
  `ρ_{j+1} = c_j Γ_j + t_j ρ_j`. Unrolling the remainder (each tree has one source endpoint: a local
  `Γ_k` entering through `c_k`, or the initial remainder `ρ_0`) gives the exact recursion with
  `M_{j,j} = α_j`, `M_{j,k} = b_j ∘ t_{j-1} ∘ ⋯ ∘ t_{k+1} ∘ c_k` (`k < j`) and
  `h_j = b_j t_{j-1} ⋯ t_0 ρ_0` (`sourceFlowBlocks_affineRecursion`); with `‖α_j‖, ‖b_j‖ ≤ C d`,
  `‖c_j‖ ≤ C`, `‖t_j‖ ≤ r` this gives `‖M_{j,k}‖ ≤ C' d r^{j-k}` and `‖h_j‖ ≤ C' d r^j`
  (`sourceFlowBlocks_memoryBounds`). `M`, `h` are built from the blocks and `ρ_0` only.
* **Steps of the source's form** (`sourceFlowStep_blocks`): one step `Λ_j = N_j ∘ (1 + K_j)` on
  `E × X`, with `K_j` the contracted part (every term has an ordinary endpoint: `‖K_j‖ ≤ C_K d`)
  and `N_j` the free propagation with field normalization, which maps the local bilinear to
  `ζ_j` times itself (`N_j (e, 0) = (ζ_j e, 0)`, the proof of Proposition 5.31 [`prop:source-flow-bound`]), gives a remainder zero local part
  (`(N_j (0, x)).1 = 0`, the subtraction of the local part) and contracts remainders by a dimensional
  gain `r₀ < 1` (`‖(N_j (0, x)).2‖ ≤ r₀ ‖x‖`: the remainder "gains one power of the external fermion
  momenta"; all terms with a source and at least two fermions "are irrelevant after this
  subtraction", Lemma 5.30 [`lem:source-endpoints-localization`]). The blocks then satisfy the
  bounds above with `r = r₀ + C_N C_K d`.

`sourceFlowStep_growth` composes both layers with the second part
(`sourceFlowCoefficient_growth_of_affineRecursion`).

Not in this file: the identification of the physical flow's one-source linearization
(`sourceRGSourceFieldDifference` differentiated once at `A = 0`) with such a step, the
localization `Loc` of the `(2, 1)` kernels with Fermi phases, and the bounds `‖K_j‖ ≤ C d`, `r₀ < 1`
for the actual kernels (the source-tree estimate GMT20 Prop. 3 and §6.4.9, arXiv:1904.07526).
The organization by one-step operator bounds is a reorganization of the source's tree bound
(the product of the one-step remainder factors is the short-memory factor `2^{-ϑ(j-k)}`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-! ### The remainder propagator -/

/-- `sourceFlowPropagator t i n = t_{i+n-1} ∘ ⋯ ∘ t_i`: `n` remainder steps starting at scale `i`
(the identity for `n = 0`). -/
noncomputable def sourceFlowPropagator (t : ℕ → X →L[ℂ] X) (i : ℕ) : ℕ → X →L[ℂ] X
  | 0 => ContinuousLinearMap.id ℂ X
  | n + 1 => (t (i + n)).comp (sourceFlowPropagator t i n)

theorem sourceFlowPropagator_succ (t : ℕ → X →L[ℂ] X) (i n : ℕ) :
    sourceFlowPropagator t i (n + 1) = (t (i + n)).comp (sourceFlowPropagator t i n) := rfl

theorem sourceFlowPropagator_norm_le (t : ℕ → X →L[ℂ] X) {r : ℝ} (hr : 0 ≤ r)
    (ht : ∀ j, ‖t j‖ ≤ r) (i n : ℕ) : ‖sourceFlowPropagator t i n‖ ≤ r ^ n := by
  induction n with
  | zero =>
    simp only [sourceFlowPropagator, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [sourceFlowPropagator_succ, pow_succ]
    calc ‖(t (i + n)).comp (sourceFlowPropagator t i n)‖
        ≤ ‖t (i + n)‖ * ‖sourceFlowPropagator t i n‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ r * r ^ n := mul_le_mul (ht _) ih (norm_nonneg _) hr
      _ = r ^ n * r := mul_comm _ _

/-! ### Block systems -/

/-- **A linear one-source flow in block form**: the normalization factor `ζ_j = (1 + z_{j+1})⁻¹`
and the four blocks of one step on (local coefficient, remainder). -/
structure SourceFlowBlocks (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  ζ : ℕ → ℂ
  α : ℕ → E →L[ℂ] E
  b : ℕ → X →L[ℂ] E
  c : ℕ → E →L[ℂ] X
  t : ℕ → X →L[ℂ] X

namespace SourceFlowBlocks

variable (S : SourceFlowBlocks E X)

/-- `(Γ, ρ)` solves the block system. -/
def Solves (Γ : ℕ → E) (ρ : ℕ → X) : Prop :=
  ∀ j, Γ (j + 1) = S.ζ j • Γ j + S.α j (Γ j) + S.b j (ρ j) ∧
    ρ (j + 1) = S.c j (Γ j) + S.t j (ρ j)

/-- The memory matrices of eq:source-flow-recursion: `M_{j,j} = α_j` and, for `k < j`,
`M_{j,k} = b_j ∘ t_{j-1} ∘ ⋯ ∘ t_{k+1} ∘ c_k` (the trees whose source endpoint is the local `Γ_k`). -/
noncomputable def memory (j k : ℕ) : E →L[ℂ] E :=
  if k < j then (S.b j).comp ((sourceFlowPropagator S.t (k + 1) (j - (k + 1))).comp (S.c k))
  else S.α j

/-- The forcing of eq:source-flow-recursion: `h_j = b_j t_{j-1} ⋯ t_0 ρ_0` (the trees whose source
endpoint is the initial remainder). -/
noncomputable def forcing (ρ₀ : X) (j : ℕ) : E :=
  S.b j (sourceFlowPropagator S.t 0 j ρ₀)

/-- **The unrolled remainder**: `ρ_j = Σ_{k<j} t_{j-1} ⋯ t_{k+1} c_k Γ_k + t_{j-1} ⋯ t_0 ρ_0`. -/
theorem remainder_eq {Γ : ℕ → E} {ρ : ℕ → X} (h : S.Solves Γ ρ) (j : ℕ) :
    ρ j = ∑ k ∈ Finset.range j, sourceFlowPropagator S.t (k + 1) (j - (k + 1)) (S.c k (Γ k)) +
      sourceFlowPropagator S.t 0 j (ρ 0) := by
  induction j with
  | zero => simp [sourceFlowPropagator]
  | succ j ih =>
    rw [(h j).2, ih, map_add, map_sum, Finset.sum_range_succ]
    have hstep : ∀ k ∈ Finset.range j,
        S.t j (sourceFlowPropagator S.t (k + 1) (j - (k + 1)) (S.c k (Γ k))) =
          sourceFlowPropagator S.t (k + 1) (j + 1 - (k + 1)) (S.c k (Γ k)) := by
      intro k hk
      have hkj : k < j := Finset.mem_range.1 hk
      have he : j + 1 - (k + 1) = (j - (k + 1)) + 1 := by omega
      rw [he, sourceFlowPropagator_succ]
      have hi : k + 1 + (j - (k + 1)) = j := by omega
      rw [hi]
      rfl
    rw [Finset.sum_congr rfl hstep]
    have hlast : sourceFlowPropagator S.t (j + 1) (j + 1 - (j + 1)) (S.c j (Γ j)) = S.c j (Γ j) := by
      simp [sourceFlowPropagator]
    have h0 : S.t j (sourceFlowPropagator S.t 0 j (ρ 0)) = sourceFlowPropagator S.t 0 (j + 1) (ρ 0) := by
      rw [sourceFlowPropagator_succ, zero_add]
      rfl
    rw [hlast, h0]
    abel

/-- **The exact causal affine recursion** eq. (5.29) [`eq:source-flow-recursion`] (Proposition 5.31 [`prop:source-flow-bound`]): every
solution of the block system satisfies
`Γ_{j+1} = ζ_j Γ_j + Σ_{k ≤ j} M_{j,k} Γ_k + h_j` with the memory matrices and forcing above. -/
theorem affineRecursion {Γ : ℕ → E} {ρ : ℕ → X} (h : S.Solves Γ ρ) (j : ℕ) :
    Γ (j + 1) = S.ζ j • Γ j + ∑ k ∈ Finset.range (j + 1), S.memory j k (Γ k) +
      S.forcing (ρ 0) j := by
  rw [(h j).1, S.remainder_eq h j, map_add, map_sum, Finset.sum_range_succ]
  have hdiag : S.memory j j (Γ j) = S.α j (Γ j) := by simp [memory]
  have hoff : ∀ k ∈ Finset.range j, S.b j (sourceFlowPropagator S.t (k + 1) (j - (k + 1))
      (S.c k (Γ k))) = S.memory j k (Γ k) := by
    intro k hk
    have hkj : k < j := Finset.mem_range.1 hk
    simp [memory, hkj]
  rw [hdiag, Finset.sum_congr rfl hoff]
  simp only [forcing]
  abel

/-- **The memory bounds** (Proposition 5.31 [`prop:source-flow-bound`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]): if `‖α_j‖, ‖b_j‖ ≤ C d`,
`‖c_j‖ ≤ C` and `‖t_j‖ ≤ r` with `0 < r`, then `‖M_{j,k}‖ ≤ max C (C²/r) · d · r^{j-k}` for
`k ≤ j` and `‖h_j‖ ≤ C d r^j ‖ρ_0‖`. -/
theorem memoryBounds (C d r : ℝ) (hC : 0 ≤ C) (hd : 0 ≤ d) (hr : 0 < r)
    (hα : ∀ j, ‖S.α j‖ ≤ C * d) (hb : ∀ j, ‖S.b j‖ ≤ C * d) (hc : ∀ j, ‖S.c j‖ ≤ C)
    (ht : ∀ j, ‖S.t j‖ ≤ r) :
    (∀ j k, k ≤ j → ‖S.memory j k‖ ≤ max C (C ^ 2 / r) * d * r ^ (j - k)) ∧
      ∀ (ρ₀ : X) j, ‖S.forcing ρ₀ j‖ ≤ C * d * r ^ j * ‖ρ₀‖ := by
  have hCd : 0 ≤ C * d := mul_nonneg hC hd
  refine ⟨fun j k hkj => ?_, fun ρ₀ j => ?_⟩
  · rcases lt_or_eq_of_le hkj with hlt | heq
    · have hm : S.memory j k =
          (S.b j).comp ((sourceFlowPropagator S.t (k + 1) (j - (k + 1))).comp (S.c k)) := by
        simp [memory, hlt]
      rw [hm]
      have hP := sourceFlowPropagator_norm_le S.t hr.le ht (k + 1) (j - (k + 1))
      have hjk : j - k = (j - (k + 1)) + 1 := by omega
      have hpow : r ^ (j - k) = r ^ (j - (k + 1)) * r := by rw [hjk, pow_succ]
      calc ‖(S.b j).comp ((sourceFlowPropagator S.t (k + 1) (j - (k + 1))).comp (S.c k))‖
          ≤ ‖S.b j‖ * (‖sourceFlowPropagator S.t (k + 1) (j - (k + 1))‖ * ‖S.c k‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ (C * d) * (r ^ (j - (k + 1)) * C) :=
            mul_le_mul (hb j) (mul_le_mul hP (hc k) (norm_nonneg _) (pow_nonneg hr.le _))
              (by positivity) hCd
        _ = C ^ 2 / r * d * r ^ (j - k) := by
            rw [hpow]; field_simp
        _ ≤ max C (C ^ 2 / r) * d * r ^ (j - k) := by
            gcongr
            exact le_max_right _ _
    · subst heq
      have hm : S.memory k k = S.α k := by simp [memory]
      rw [hm, Nat.sub_self, pow_zero, mul_one]
      exact (hα k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
  · have hP := sourceFlowPropagator_norm_le S.t hr.le ht 0 j
    calc ‖S.b j (sourceFlowPropagator S.t 0 j ρ₀)‖
        ≤ ‖S.b j‖ * ‖sourceFlowPropagator S.t 0 j ρ₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * d) * (r ^ j * ‖ρ₀‖) := mul_le_mul (hb j)
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hP (norm_nonneg _))) (norm_nonneg _) hCd
      _ = C * d * r ^ j * ‖ρ₀‖ := by ring

end SourceFlowBlocks

/-! ### Steps of the source's form -/

theorem norm_inl_le_one : ‖ContinuousLinearMap.inl ℂ E X‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e => by
    simp

theorem norm_inr_le_one : ‖ContinuousLinearMap.inr ℂ E X‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simp

/-- `‖P ∘ N ∘ K ∘ I‖ ≤ C_N · κ` for contractions `P, I` and `‖N‖ ≤ C_N`, `‖K‖ ≤ κ`. -/
theorem norm_comp_comp_comp_le {A B F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : B →L[ℂ] F) (N K : B →L[ℂ] B) (I : A →L[ℂ] B) {CN κ : ℝ}
    (hP : ‖P‖ ≤ 1) (hI : ‖I‖ ≤ 1) (hN : ‖N‖ ≤ CN) (hK : ‖K‖ ≤ κ) :
    ‖P.comp (N.comp (K.comp I))‖ ≤ CN * κ := by
  have hCN : 0 ≤ CN := (norm_nonneg _).trans hN
  calc ‖P.comp (N.comp (K.comp I))‖
      ≤ ‖P‖ * (‖N‖ * (‖K‖ * ‖I‖)) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ 1 * (CN * (κ * 1)) := by
        gcongr
        · exact (norm_nonneg _).trans hK
    _ = CN * κ := by ring

/-- **The blocks of a step `Λ_j = N_j ∘ (1 + K_j)`** on `E × X`: `ζ_j` from the normalization of
the local bilinear, the contracted blocks `α_j, b_j, c_j` of `N_j K_j`, and
`t_j = (N_j ∘ inr).2 + (N_j K_j ∘ inr).2`. -/
noncomputable def sourceFlowStepBlocks (ζ : ℕ → ℂ) (N K : ℕ → (E × X) →L[ℂ] (E × X)) :
    SourceFlowBlocks E X where
  ζ := ζ
  α j := (ContinuousLinearMap.fst ℂ E X).comp ((N j).comp ((K j).comp (ContinuousLinearMap.inl ℂ E X)))
  b j := (ContinuousLinearMap.fst ℂ E X).comp ((N j).comp ((K j).comp (ContinuousLinearMap.inr ℂ E X)))
  c j := (ContinuousLinearMap.snd ℂ E X).comp ((N j).comp ((K j).comp (ContinuousLinearMap.inl ℂ E X)))
  t j := (ContinuousLinearMap.snd ℂ E X).comp ((N j).comp (ContinuousLinearMap.inr ℂ E X)) +
    (ContinuousLinearMap.snd ℂ E X).comp ((N j).comp ((K j).comp (ContinuousLinearMap.inr ℂ E X)))

/-- **A step of the source's form solves its block system.** If
`(Γ_{j+1}, ρ_{j+1}) = N_j ((Γ_j, ρ_j) + K_j (Γ_j, ρ_j))`, `N_j (e, 0) = (ζ_j e, 0)` (the lone local
bilinear is propagated unchanged before field normalization, producing `ζ_j = (1 + z_{j+1})⁻¹`,
the proof of Proposition 5.31 [`prop:source-flow-bound`]) and `(N_j (0, x)).1 = 0` (a normalized remainder has no local part), then
`(Γ, ρ)` solves `sourceFlowStepBlocks ζ N K`. -/
theorem sourceFlowStepBlocks_solves (ζ : ℕ → ℂ) (N K : ℕ → (E × X) →L[ℂ] (E × X))
    (hNloc : ∀ j (e : E), N j (e, 0) = (ζ j • e, 0))
    (hNrem : ∀ j (x : X), (N j (0, x)).1 = 0)
    {Γ : ℕ → E} {ρ : ℕ → X}
    (hstep : ∀ j, (Γ (j + 1), ρ (j + 1)) = N j ((Γ j, ρ j) + K j (Γ j, ρ j))) :
    (sourceFlowStepBlocks ζ N K).Solves Γ ρ := by
  intro j
  have hs := hstep j
  have hsplit : ((Γ j, ρ j) : E × X) = (Γ j, 0) + (0, ρ j) := by simp
  have hK : K j (Γ j, ρ j) = K j (Γ j, 0) + K j (0, ρ j) := by rw [hsplit, map_add]
  rw [hK, hsplit, map_add, map_add, map_add, hNloc] at hs
  have h1 := congrArg Prod.fst hs
  have h2 := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add, hNrem] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    simp [sourceFlowStepBlocks]
    abel
  · rw [h2]
    simp [sourceFlowStepBlocks]
    abel

/-- **The block bounds of a step of the source's form.** If `‖N_j‖ ≤ C_N`, `‖K_j‖ ≤ C_K d` (every
contracted term has an ordinary endpoint) and `‖(N_j (0, x)).2‖ ≤ r₀ ‖x‖` (dimensional gain of the
localized remainder), then `‖α_j‖, ‖b_j‖, ‖c_j‖ ≤ C_N C_K d` and `‖t_j‖ ≤ r₀ + C_N C_K d`. -/
theorem sourceFlowStepBlocks_bounds (ζ : ℕ → ℂ) (N K : ℕ → (E × X) →L[ℂ] (E × X))
    (CN CK d r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hN : ∀ j, ‖N j‖ ≤ CN) (hK : ∀ j, ‖K j‖ ≤ CK * d)
    (hgain : ∀ j (x : X), ‖(N j (0, x)).2‖ ≤ r₀ * ‖x‖) :
    (∀ j, ‖(sourceFlowStepBlocks ζ N K).α j‖ ≤ CN * CK * d) ∧
      (∀ j, ‖(sourceFlowStepBlocks ζ N K).b j‖ ≤ CN * CK * d) ∧
      (∀ j, ‖(sourceFlowStepBlocks ζ N K).c j‖ ≤ CN * CK * d) ∧
      (∀ j, ‖(sourceFlowStepBlocks ζ N K).t j‖ ≤ r₀ + CN * CK * d) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [mul_assoc]
    exact norm_comp_comp_comp_le _ (N j) (K j) _ (ContinuousLinearMap.norm_fst_le ℂ E X)
      norm_inl_le_one (hN j) (hK j)
  · rw [mul_assoc]
    exact norm_comp_comp_comp_le _ (N j) (K j) _ (ContinuousLinearMap.norm_fst_le ℂ E X)
      norm_inr_le_one (hN j) (hK j)
  · rw [mul_assoc]
    exact norm_comp_comp_comp_le _ (N j) (K j) _ (ContinuousLinearMap.norm_snd_le ℂ E X)
      norm_inl_le_one (hN j) (hK j)
  have hfree : ‖(ContinuousLinearMap.snd ℂ E X).comp ((N j).comp (ContinuousLinearMap.inr ℂ E X))‖
      ≤ r₀ :=
    ContinuousLinearMap.opNorm_le_bound _ hr₀ fun x => by simpa using hgain j x
  have hcon : ‖(ContinuousLinearMap.snd ℂ E X).comp ((N j).comp ((K j).comp
      (ContinuousLinearMap.inr ℂ E X)))‖ ≤ CN * CK * d := by
    rw [mul_assoc]
    exact norm_comp_comp_comp_le _ (N j) (K j) _ (ContinuousLinearMap.norm_snd_le ℂ E X)
      norm_inr_le_one (hN j) (hK j)
  exact (norm_add_le _ _).trans (add_le_add hfree hcon)

/-- **`prop:source-flow-bound` for a linear one-source flow of the source's form** (§5.5.1 [`sec:bulk-sources`]), CONDITIONAL on the step structure and the one-step bounds (hypotheses; for the
physical flow they are the content of the source-tree estimate, not proved here). With
`r = r₀ + C_N C_K d ∈ (0, 1)`, `C = max(C_N C_K, ‖ρ_0‖)`, `‖ζ_j‖ ≤ 1 + C d²` and `d ≤ 1`:
the exact causal recursion holds with `M_{j,k}`, `h_j` built from `(N, K, ρ_0)` only,
`‖M_{j,k}‖ ≤ C' d r^{j-k}`, `‖h_j‖ ≤ C' d r^j`, and
`‖Γ_j‖ ≤ max(1, ‖Γ_0‖) (1 + C₁ d)^j` with `C' = max C (C²/r)`, `C₁ = 2C' + C'/(1-r)`. -/
theorem sourceFlowStep_growth (ζ : ℕ → ℂ) (N K : ℕ → (E × X) →L[ℂ] (E × X))
    (hNloc : ∀ j (e : E), N j (e, 0) = (ζ j • e, 0))
    (hNrem : ∀ j (x : X), (N j (0, x)).1 = 0)
    {Γ : ℕ → E} {ρ : ℕ → X}
    (hstep : ∀ j, (Γ (j + 1), ρ (j + 1)) = N j ((Γ j, ρ j) + K j (Γ j, ρ j)))
    (CN CK d r₀ : ℝ) (hCN : 0 ≤ CN) (hCK : 0 ≤ CK) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hr₀ : 0 ≤ r₀)
    (hr : 0 < r₀ + CN * CK * d) (hr1 : r₀ + CN * CK * d < 1)
    (hN : ∀ j, ‖N j‖ ≤ CN) (hK : ∀ j, ‖K j‖ ≤ CK * d)
    (hgain : ∀ j (x : X), ‖(N j (0, x)).2‖ ≤ r₀ * ‖x‖)
    (hζ : ∀ j, ‖ζ j‖ ≤ 1 + max (CN * CK) ‖ρ 0‖ * d ^ 2) :
    let S := sourceFlowStepBlocks ζ N K
    let r := r₀ + CN * CK * d
    let C := max (CN * CK) ‖ρ 0‖
    let C' := max C (C ^ 2 / r)
    (∀ j, Γ (j + 1) = ζ j • Γ j + ∑ k ∈ Finset.range (j + 1), S.memory j k (Γ k) +
        S.forcing (ρ 0) j) ∧
      (∀ j k, k ≤ j → ‖S.memory j k‖ ≤ C' * d * r ^ (j - k)) ∧
      (∀ j, ‖S.forcing (ρ 0) j‖ ≤ C' * d * r ^ j) ∧
      ∀ j, ‖Γ j‖ ≤ max 1 ‖Γ 0‖ * (1 + (2 * C' + C' / (1 - r)) * d) ^ j := by
  intro S r C C'
  have hsol := sourceFlowStepBlocks_solves ζ N K hNloc hNrem hstep
  obtain ⟨hα, hb, hc, ht⟩ := sourceFlowStepBlocks_bounds ζ N K CN CK d r₀ hr₀ hN hK hgain
  have hCNK : 0 ≤ CN * CK := mul_nonneg hCN hCK
  have hC0 : 0 ≤ C := le_trans hCNK (le_max_left _ _)
  have hCC' : C ≤ C' := le_max_left _ _
  have hC'0 : 0 ≤ C' := hC0.trans hCC'
  have hle : CN * CK * d ≤ C * d := mul_le_mul_of_nonneg_right (le_max_left _ _) hd0
  have hc' : ∀ j, ‖S.c j‖ ≤ C := fun j => (hc j).trans
    (by have := mul_le_mul_of_nonneg_left hd1 hCNK; nlinarith [le_max_left (CN * CK) ‖ρ 0‖])
  obtain ⟨hM, hh⟩ := S.memoryBounds C d r hC0 hd0 hr (fun j => (hα j).trans hle)
    (fun j => (hb j).trans hle) hc' ht
  have hrec := S.affineRecursion hsol
  have hh' : ∀ j, ‖S.forcing (ρ 0) j‖ ≤ C' * d * r ^ j := by
    intro j
    have hrj : 0 ≤ r ^ j := pow_nonneg hr.le _
    have hρ : ‖ρ 0‖ ≤ C := le_max_right _ _
    calc ‖S.forcing (ρ 0) j‖ ≤ C * d * r ^ j * ‖ρ 0‖ := hh (ρ 0) j
      _ ≤ C * d * r ^ j * C := mul_le_mul_of_nonneg_left hρ (by positivity)
      _ = C ^ 2 / r * d * r ^ j * r := by
          have hrne : r ≠ 0 := hr.ne'
          field_simp
      _ ≤ C ^ 2 / r * d * r ^ j * 1 := by
          apply mul_le_mul_of_nonneg_left hr1.le; positivity
      _ ≤ C' * d * r ^ j := by
          rw [mul_one]; gcongr; exact le_max_right _ _
  have hhd : ∀ j, ‖S.forcing (ρ 0) j‖ ≤ C' * d := fun j =>
    (hh' j).trans (by
      have : r ^ j ≤ 1 := pow_le_one₀ hr.le hr1.le
      have : 0 ≤ C' * d := mul_nonneg hC'0 hd0
      nlinarith)
  have hζ' : ∀ j, ‖ζ j‖ ≤ 1 + C' * d ^ 2 := fun j => (hζ j).trans
    (by have := mul_le_mul_of_nonneg_right hCC' (sq_nonneg d); linarith)
  refine ⟨hrec, hM, hh', fun j => ?_⟩
  exact sourceFlowCoefficient_growth_of_affineRecursion Γ ζ S.memory (S.forcing (ρ 0)) hrec C' d r
    hC'0 hd0 hd1 hr.le hr1 hζ' hM hhd j

end TiltedIsing.Impl.RG

/-!
## `SourceFlowBlocks.affineRecursion`, `SourceFlowBlocks.memoryBounds`

* Source: `prop:source-flow-bound`, eq. (5.29) [`eq:source-flow-recursion`] and the bounds on `M_{j,k}`, `h_j`
  (Proposition 5.31 [`prop:source-flow-bound`]), the proof of Proposition 5.31 [`prop:source-flow-bound`].
* `affineRecursion`: no premise beyond the block system. `memory`, `forcing` are explicit in the
  blocks and `ρ_0`: they depend only on the step (the zero-source flow) and the initial remainder.
* `memoryBounds`: premises `‖α_j‖, ‖b_j‖ ≤ C d`, `‖c_j‖ ≤ C`, `‖t_j‖ ≤ r`, `0 < r`; constants
  `max C (C²/r)` and `C`, independent of `j, k`; `r = 2^{-ϑ}` gives the source's form.

## `sourceFlowStep_growth` (CONDITIONAL helper)

* Premises: the step structure (`hstep`, `hNloc`, `hNrem`) and the one-step bounds (`hN`, `hK`,
  `hgain`, `hζ`, the smallness `r₀ + C_N C_K d < 1`). For the physical bulk flow these are: the
  one-source linearization of the Gaussian step at the zero-source flow, its free part with the field
  normalization (the proof of Proposition 5.31 [`prop:source-flow-bound`]), the ordinary-endpoint bound of the contracted part and the
  dimensional gain of the localized remainder (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). They are NOT proved
  for the physical flow here; this theorem never counts as a source result.
* Conclusion: the first part of `prop:source-flow-bound` (recursion, memory and forcing bounds with
  `r = r₀ + C_N C_K d` in place of `2^{-ϑ}`) and the growth bound of its second part.
-/
