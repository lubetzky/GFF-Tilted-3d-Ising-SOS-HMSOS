-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreePreabsorption
import Mathlib.Tactic

/-! # Positive tree recursion with a supplied sampler

The indices, local leaves and untrimmed contractions are the ones.
The sampler enters only through trimming. The positive norm estimates
use the pointwise trimming bound for that same sampler. -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Applying the trimming estimate separately to every expanded branching term
retains the quadratic mass bound. The same trimming constant is used
for the whole family and does not depend on any child index. -/
theorem jetKernelTreeBranchingTerm_sum_trimmedNorm_le_of_trimBound
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε cR : ℝ) (ζ : ℂ) (D : InfraredShellData)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (htrim : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤
        ENNReal.ofReal cR * K.pretrimNorm κ ρ s)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' t, ((jetKernelTreeBranchingTerm G h K ζ t).trim D (h + 1)).normAt
      κ ρ (s / 2)) ≤ ENNReal.ofReal cR *
        ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
  calc
    _ ≤ ∑' t, ENNReal.ofReal cR *
        (jetKernelTreeBranchingTerm G h K ζ t).pretrimNorm κ ρ s :=
      ENNReal.tsum_le_tsum (fun t => htrim _)
    _ = ENNReal.ofReal cR * ∑' t,
        (jetKernelTreeBranchingTerm G h K ζ t).pretrimNorm κ ρ s :=
      ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right
      (jetKernelTreeBranchingTerm_sum_pretrimNorm_le G h κ ρ s c₁ cΓ Cs ε ζ
        hA hζ hreserve K x hx hK hlam hsmall) _

/-- The actual signed kernel of each surviving trimmed-root term. -/
@[expose] noncomputable def jetKernelTreeSampledPositiveStepTerm {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData) (h : ℕ)
    {I : Type*} (K : I → JetKernel p) (s : ℝ) (l : JetLocalCoefficients) (ζ : ℂ) :
    JetKernelTreePositiveStepIndex G h I → JetKernel p :=
  Sum.elim (fun i => (K i).normalize ζ)
    (Sum.elim (fun ai => ((G.self h ai.1 (K ai.2)).normalize ζ).trim D (h + 1))
      (fun t => (jetKernelTreeBranchingTerm G h
        (jetKernelTreeInputFamily s l K) ζ t).trim D (h + 1)))

/-- The next positive tree mass obeys the sharp one-step recursion.
All sums over data and child choices are explicit. The input condition
`hK` bounds the preceding family, rather than the norm of its sum.
The hypotheses are the one-step, trimming and carry bounds and the prescribed local bound. -/
theorem jetKernelTreeSampledPositiveStepTerm_sum_normAt_le_of_trimBound
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε cR i : ℝ) (l : JetLocalCoefficients) (ζ : ℂ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 96) (hcR : 0 ≤ cR) (hCs : 0 ≤ Cs)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (htrim : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤
        ENNReal.ofReal cR * K.pretrimNorm κ ρ s)
    {I : Type*} (K : I → JetKernel p) (hI : ∀ t, (K t).IsIrrelevant)
    (hi : 0 ≤ i) (hK : (∑' t, (K t).normAt κ ρ s) ≤ ENNReal.ofReal i)
    (hnu : ∀ w, ‖l.nu w‖ ≤ ε) (hv : ∀ w a, ‖l.slope w a‖ ≤ ε)
    (hq : ‖l.quartic‖ ≤ ε) (hlam : 0 ≤ c₁ / cΓ)
    (hsmall : (c₁ / cΓ) * ((6 * ρ ^ 2 + ρ ^ 4) * ε + i) ≤ 1) :
    (∑' t, (jetKernelTreeSampledPositiveStepTerm G D h K s l ζ t).normAt κ ρ (s / 2)) ≤
      ENNReal.ofReal (((jetFlowCarryDecay +
        4 * cR * Cs * (Real.sqrt cΓ / ρ) ^ 2) * i) +
          2 * cR * (c₁ / cΓ) * ((6 * ρ ^ 2 + ρ ^ 4) * ε + i) ^ 2) := by
  let L := (6 * ρ ^ 2 + ρ ^ 4) * ε
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcarry : 0 ≤ jetFlowCarryDecay := Real.rpow_nonneg (by norm_num) _
  have hinput : (∑' t, (jetKernelTreeInputFamily s l K t).normAt κ ρ s) ≤
      ENNReal.ofReal (L + i) := by
    apply (jetKernelTreeInputFamily_sum_normAt_le s l K κ ρ ε hs hε hnu hv hq).trans
    exact (add_le_add le_rfl hK).trans_eq (ENNReal.ofReal_add hL hi).symm
  have hc := (jetKernelTree_carry_sum K hI ζ (hζ.trans hεsmall) κ ρ s hκ hρ hs).trans
    (mul_le_mul_right hK _)
  have hself := jetKernelTree_trimmed_self_sum_of_oneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
    (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h)
    hA hζ hreserve D h (ENNReal.ofReal cR) htrim K
  have hb := jetKernelTreeBranchingTerm_sum_trimmedNorm_le_of_trimBound G h κ ρ s c₁ cΓ Cs ε cR ζ D
    hA hζ hreserve htrim (jetKernelTreeInputFamily s l K) (L + i)
    (add_nonneg hL hi) hinput hlam hsmall
  have hself' : (∑' t : G.selfDatum h × I,
      (((G.self h t.1 (K t.2)).normalize ζ).trim D (h + 1)).normAt κ ρ (s / 2)) ≤
      ENNReal.ofReal cR *
        (ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) * ENNReal.ofReal i) := by
    rw [ENNReal.tsum_prod']
    exact hself.trans (mul_le_mul_right (mul_le_mul_right hK _) _)
  rw [ENNReal.summable.tsum_sum ENNReal.summable,
    ENNReal.summable.tsum_sum ENNReal.summable]
  apply le_trans (add_le_add hc (add_le_add hself' hb))
  change ENNReal.ofReal jetFlowCarryDecay * ENNReal.ofReal i + _ ≤ _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ jetFlowCarryDecay),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Cs * (Real.sqrt cΓ / ρ) ^ 2),
    ← ENNReal.ofReal_mul hcR, ← ENNReal.ofReal_mul hcR,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [L]
  ring_nf
  rfl

/-- Recursive signed kernels on the expanded indices. Every internal
output is trimmed, while its child choices include prescribed locals. -/
@[expose] noncomputable def jetKernelTreeSampledPositiveFamily {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    {I₀ : Type*} (K₀ : I₀ → JetKernel p) :
    (h : ℕ) → JetKernelTreePositiveIndex G I₀ h → JetKernel p
  | 0 => K₀
  | h + 1 => jetKernelTreeSampledPositiveStepTerm G D h (jetKernelTreeSampledPositiveFamily G D H K₀ h)
      (infraredScale D h) (H.localCoefficients h) (H.normalization h)

/-- Irrelevance is established separately for every term, before any
positive or signed infinite family is summed. -/
theorem jetKernelTreeSampledPositiveFamily_isIrrelevant {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    {I₀ : Type*} (K₀ : I₀ → JetKernel p) (hK₀ : ∀ i, (K₀ i).IsIrrelevant) :
    ∀ h t, (jetKernelTreeSampledPositiveFamily G D H K₀ h t).IsIrrelevant := by
  intro h
  induction h with
  | zero => exact hK₀
  | succ h ih =>
    rintro (t | (t | t))
    · exact (ih t).normalize (H.normalization h)
    · exact ((G.self h t.1
        (jetKernelTreeSampledPositiveFamily G D H K₀ h t.2)).normalize
          (H.normalization h)).trim_isIrrelevant D (h + 1)
    · exact (jetKernelTreeBranchingTerm G h
        (jetKernelTreeInputFamily (infraredScale D h) (H.localCoefficients h)
          (jetKernelTreeSampledPositiveFamily G D H K₀ h)) (H.normalization h) t).trim_isIrrelevant
            D (h + 1)

/-- Datum by datum positive majorization, before absorption of the mixed
local/irrelevant term. This is the reduced family; the premises are the existing estimates and history bounds. -/
theorem jetKernelTreeSampledPositiveFamily_sum_normAt_le_preabsorption_of_trimBound
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    {I₀ : Type*} (K₀ : I₀ → JetKernel p) (hK₀ : ∀ i, (K₀ i).IsIrrelevant)
    (j : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀)
    (hinit : (∑' i, (K₀ i).normAt C.κ C.ρ (infraredScale D 0)) ≤
      ENNReal.ofReal (3 * C.cS * δ))
    (hA : ∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ
      jetKernelOneStepSelfConstant ε (H.normalization h))
    (hζ : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε)
    (hreserve : ∀ h ≤ j, (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1)
    (htrim : ∀ h ≤ j, ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D h / 2) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (hloc : ∀ h ≤ j, ((H.localCoefficients h).magnitude : ℝ) ≤ ε)
    (hsmall : ∀ h ≤ j, (C.c₁ / C.cΓ) *
      (C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h) ≤ 1) :
    ∀ h ≤ j + 1,
      (∑' t, (jetKernelTreeSampledPositiveFamily G D H K₀ h t).normAt C.κ C.ρ
        (infraredScale D h)) ≤ ENNReal.ofReal (jetKernelTreePreabsorptionMajorant C ε δ h) := by
  have hcR : 0 ≤ C.cR := by
    dsimp [JetFlowConstants.cR]
    exact (mul_pos (mul_pos (by norm_num) C.cS_pos)
      (lt_max_of_lt_left C.mom₁_pos)).le
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hlam : 0 ≤ C.c₁ / C.cΓ := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  intro h
  induction h with
  | zero => intro _; exact hinit
  | succ h ih =>
    intro hh
    have hj : h ≤ j := by omega
    have hl := hloc h hj
    have hnu (w : Fin 2) : ‖(H.localCoefficients h).nu w‖ ≤ ε := by
      have ht := Finset.le_sup (s := Finset.univ)
        (f := fun w : Fin 2 => ‖(H.localCoefficients h).nu w‖₊) (Finset.mem_univ w)
      exact (show ‖(H.localCoefficients h).nu w‖ ≤
        ((H.localCoefficients h).magnitude : ℝ) by
          exact_mod_cast ht.trans ((le_max_left _ _).trans (le_max_left _ _))).trans hl
    have hv (w a : Fin 2) : ‖(H.localCoefficients h).slope w a‖ ≤ ε := by
      have ht := Finset.le_sup (s := Finset.univ)
        (f := fun wa : Fin 2 × Fin 2 => ‖(H.localCoefficients h).slope wa.1 wa.2‖₊)
        (Finset.mem_univ (w,a))
      exact (show ‖(H.localCoefficients h).slope w a‖ ≤
        ((H.localCoefficients h).magnitude : ℝ) by
          exact_mod_cast ht.trans ((le_max_right _ _).trans (le_max_left _ _))).trans hl
    have hq : ‖(H.localCoefficients h).quartic‖ ≤ ε := by
      apply le_trans _ hl
      exact_mod_cast le_max_right
        (max (Finset.univ.sup (fun w : Fin 2 => ‖(H.localCoefficients h).nu w‖₊))
          (Finset.univ.sup (fun wa : Fin 2 × Fin 2 =>
            ‖(H.localCoefficients h).slope wa.1 wa.2‖₊)))
        ‖(H.localCoefficients h).quartic‖₊
    have hb := jetKernelTreeSampledPositiveStepTerm_sum_normAt_le_of_trimBound G D h
      C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ jetKernelOneStepSelfConstant ε C.cR
      (jetKernelTreePreabsorptionMajorant C ε δ h) (H.localCoefficients h) (H.normalization h)
      C.κ_pos.le (by linarith [C.rho_ge_one]) (div_pos D.dStar.property (by positivity))
      (hδ.trans hδε) (hε.trans (C.epsilon_le.trans (min_le_left _ _))) hcR hCs
      (hA h hj) (hζ h hj) (hreserve h hj) (htrim h hj)
      (jetKernelTreeSampledPositiveFamily G D H K₀ h)
      (jetKernelTreeSampledPositiveFamily_isIrrelevant G D H K₀ hK₀ h)
      (jetKernelTreePreabsorptionMajorant_nonneg C ε δ hδ h) (ih (by omega)) hnu hv hq hlam
      (hsmall h hj)
    rw [infraredScale_succ]
    convert hb using 1 <;>
      (try dsimp only [jetKernelTreePreabsorptionMajorant, jetKernelTreeUnabsorbedMajorant,
        JetFlowConstants.CLoc]) <;> congr 1 <;> ring

end TiltedIsing.Impl.RG
