-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorWickDatum
public import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-! # Normally summed shell integration on the adapted action class -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace ENNReal

/-- Each complete color datum respects the low forms supported in a compact spectral region on finite
input kernels. The shell supplies the Fourier representation and Gram
and line data. The proof uses the positive pinned mass for each
switch of representative. -/
theorem jetWickCanonicalDatum_lowEquivalentOn
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} {R : ℝ} {X : Set ℂ} (hR : R < Real.pi)
    (hX : IsCompact X) (hXR : ∀ q ∈ X, ‖q‖ ≤ R)
    (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → q ∈ X)
    {κ ρ s c₁ cΓ : ℝ} (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (jetKernelOneStepShellPairingData p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))) κ s c₁ cΓ)
    (d : JetKernelOneStepColorDatum (r + 1))
    (K L : Fin (r + 1) → JetKernel p)
    (hK : ∀ i, (K i).FiniteAt κ ρ s) (hL : ∀ i, (L i).FiniteAt κ ρ s)
    (hKL : ∀ i, (K i).LowEquivalentOn R X (L i)) :
    let g := jetKernelOneStepShellPairingData p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))
    (JetKernel.oneStepColorContraction g (r + 1) d K).LowEquivalentOn R X
      (JetKernel.oneStepColorContraction g (r + 1) d L) := by
  intro g
  let f := fun w => jetShellInverseDensity 1 (F w)
  let _ := S.normedGroup
  let _ := S.innerSpace
  have hshell : JetCanonicalShellBounds S.gramSpace g κ s c₁ cΓ :=
    ⟨S.left, S.right, S.gram, S.left_bound, S.right_bound, S.line_summable, S.line_bound⟩
  have hsumm := jetShellMultiplierJets_summable_of_shellBounds f S.gramSpace S.kappa_nonneg hshell
  have hf (w : Fin 2) : Continuous (f w) := by
    unfold f jetShellInverseDensity
    exact continuous_const.mul ((hF w).continuous.comp (by fun_prop))
  have hs (w : Fin 2) (q : ℂ) (hq : f w q ≠ 0) : q ∈ X :=
    hsupp w q (by intro h; exact hq (by simp [f, jetShellInverseDensity, h]))
  let slices := JetShellRegionSlices.of_multiplier hX hXR
    (fun w => (hf w).continuousOn.integrableOn_compact hX) hs hsumm
  let B (l : JetLeg) := Real.sqrt (cΓ * s) * s ^ l.2.order
  let C₀ : ℝ := (∑ l, B l) ^ 2
  have hB (l : JetLeg) : 0 ≤ B l := by
    exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg S.scale_pos.le _)
  have hBle (l : JetLeg) : B l ≤ ∑ l', B l' :=
    Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ l)
  have hcov (l m : JetLeg × (ℤ × ℤ)) : ‖g.value l m‖ ≤ C₀ := by
    rw [S.gram]
    refine (norm_inner_le_norm (S.left l) (S.right m)).trans ?_
    change _ ≤ (∑ l, B l) ^ 2
    rw [pow_two]
    exact mul_le_mul ((S.left_bound l).trans (hBle l.1)) ((S.right_bound m).trans (hBle m.1))
      (norm_nonneg _) (Finset.sum_nonneg (fun j _ => hB j))
  let V (t : Finset (Fin (r + 1))) (i : Fin (r + 1)) :=
    if i ∈ t then L i else K i
  have hV (t : Finset (Fin (r + 1))) (i : Fin (r + 1)) : (V t i).FiniteAt κ ρ s := by
    by_cases hi : i ∈ t <;> simp [V, hi, hK, hL]
  have hstep (t : Finset (Fin (r + 1))) (i : Fin (r + 1)) (hi : i ∉ t) :
      (JetKernel.oneStepColorContraction g (r + 1) d (V t)).LowEquivalentOn R X
        (JetKernel.oneStepColorContraction g (r + 1) d (V (insert i t))) := by
    refine JetKernel.oneStepColorContraction_lowEquivalentOn_update_of_pinned hR.le hX hXR F hF
      (fun w => jetWick_chart_boundary_zero_of_support hR (F w) (fun q h => hXR q (hsupp w q h)))
      hsupp (fun m w => hsumm _ m w) slices d i (V t) (V (insert i t))
      (fun j hj => by simp [V, hj]) (by simpa [V, hi] using hKL i)
      C₀ (sq_nonneg _) hcov ?_
    intro W hW T hT
    have hW' : ∀ j, (W j).FiniteAt κ ρ s := by
      rcases (Finset.mem_insert.mp hW) with eq | hmem
      · subst W
        exact hV t
      · have eq := Finset.mem_singleton.mp hmem
        subst W
        exact hV (insert i t)
    exact jetWickPhysical_pinned_majorant_summable d g S.left S.right κ ρ s c₁ cΓ T hρ
      S.kappa_nonneg S.scale_pos S.line_pos.le S.gram_pos hT S.gram S.left_bound S.right_bound
      S.line_summable S.line_bound W hW'
  have hall (t : Finset (Fin (r + 1))) :
      (JetKernel.oneStepColorContraction g (r + 1) d K).LowEquivalentOn R X
        (JetKernel.oneStepColorContraction g (r + 1) d (V t)) := by
    induction t using Finset.induction_on with
    | empty => simp [V, JetKernel.LowEquivalentOn]
    | @insert i t hi ih =>
      intro n φ hφ hφX
      exact (ih n φ hφ hφX).trans (hstep t i hi n φ hφ hφX)
  simpa [V] using hall Finset.univ

/-- A spectral support restriction is preserved as the enclosing test
radius is lowered. -/
theorem JetKernel.LowEquivalentOn.of_smaller_radius
    {p : Fin 2 → ℝ × ℝ} {R R' : ℝ} {X : Set ℂ} {K L : JetKernel p}
    (h : K.LowEquivalentOn R X L) (hR : R' ≤ R) :
    K.LowEquivalentOn R' X L := by
  intro n φ hφ hX
  let ψ : JetLowFamily R (n + 2) := fun i α => (φ i α).weaken hR
  have hv (i : Fin (n + 2)) (a : JetLeg) (x : ℤ × ℤ) :
      ψ.jetValue i a x = φ.jetValue i a x :=
    (φ i a.1).weaken_jet_value hR a.2 _
  have hψ : ψ.SummableFirst := fun a => by simpa only [hv] using hφ a
  simpa only [JetKernel.lowForm, hv] using h n ψ hψ hX

/-- Normal summation preserves equality on the specified spectral region. -/
theorem JetKernel.LowEquivalentOn.tsum_of_norms
    {I : Type*} {p : Fin 2 → ℝ × ℝ} {K L : I → JetKernel p} {κ ρ s R : ℝ}
    {X : Set ℂ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤) (hL : (∑' i, (L i).normAt κ ρ s) < ⊤)
    (h : ∀ i, (K i).LowEquivalentOn R X (L i)) :
    (JetKernel.tsum K).LowEquivalentOn R X (JetKernel.tsum L) := by
  intro n φ hφ hX
  rw [JetKernel.lowForm_tsum_of_norms K hκ hρ hs hK n φ hφ,
    JetKernel.lowForm_tsum_of_norms L hκ hρ hs hL n φ hφ]
  exact tsum_congr (fun i => h i n φ hφ hX)

/-- A finite sum of two pairs of equal adapted forms has the same
adapted forms. -/
theorem JetKernel.LowEquivalentOn.add_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {K L U V : JetKernel p} {κ ρ s R : ℝ} {X : Set ℂ}
    (hKL : K.LowEquivalentOn R X L) (hUV : U.LowEquivalentOn R X V)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hU : U.FiniteAt κ ρ s) (hV : V.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    (K.add U).LowEquivalentOn R X (L.add V) := by
  intro n φ hφ hX
  rw [hK.lowForm_add hU hκ hρ hs n φ hφ, hL.lowForm_add hV hκ hρ hs n φ hφ,
    hKL n φ hφ hX, hUV n φ hφ hX]

/-- A common scalar coefficient preserves the adapted class. -/
theorem JetKernel.LowEquivalentOn.smul
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {X : Set ℂ} {K L : JetKernel p}
    (h : K.LowEquivalentOn R X L) (c : ℂ) :
    (K.smul c).LowEquivalentOn R X (L.smul c) := by
  intro n φ hφ hX
  rw [JetKernel.lowForm_smul, JetKernel.lowForm_smul, h n φ hφ hX]

/-- A common field normalization acts by the same factor on each
degree of the adapted test. -/
theorem JetKernel.LowEquivalentOn.normalize
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {X : Set ℂ} {K L : JetKernel p}
    (h : K.LowEquivalentOn R X L) (ζ : ℂ) :
    (K.normalize ζ).LowEquivalentOn R X (L.normalize ζ) := by
  intro n φ hφ hX
  have hn (T : JetKernel p) :
      (T.normalize ζ).lowForm n φ = ζ⁻¹ ^ ((n + 2) / 2) * T.lowForm n φ := by
    simp only [JetKernel.normalize, JetKernel.lowForm, mul_assoc, tsum_mul_left, ← Finset.mul_sum]
    ring
  rw [hn K, hn L, h n φ hφ hX]

/-- If the individual signed data respect equivalence, the actual
normally summed integration respects it as well. The convergence
inputs are the two sums of extended norms, with the branching
factorial applied before the norm. -/
theorem JetKernelIntegration.integration_lowEquivalentOn_of_contractions
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {κ ρ s R R' : ℝ} {X X' : Set ℂ} (hX : X' ⊆ X) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hR : R' ≤ R)
    {K L : JetKernel p} (hKL : K.LowEquivalentOn R X L)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hself : ∀ d, (G.self h d K).LowEquivalentOn R' X' (G.self h d L))
    (hbranch : ∀ r d,
      (G.branching h (r + 2) d (fun _ => K)).LowEquivalentOn R' X'
        (G.branching h (r + 2) d (fun _ => L)))
    (hsumSelf : ∀ V ∈ ({K, L} : Finset (JetKernel p)),
      (∑' d, (G.self h d V).normAt κ ρ s) < ⊤)
    (hsumBranch : ∀ V ∈ ({K, L} : Finset (JetKernel p)),
      (∑' r : ℕ, ∑' d : G.branchingDatum h (r + 2),
        ((G.branching h (r + 2) d (fun _ => V)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)
          ).normAt κ ρ s) < ⊤) :
    (G.integration h K).LowEquivalentOn R' X' (G.integration h L) := by
  let B (V : JetKernel p) (r : ℕ) (d : G.branchingDatum h (r + 2)) :=
    (G.branching h (r + 2) d (fun _ => V)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)
  have hsf (V : JetKernel p) (hV : V ∈ ({K, L} : Finset (JetKernel p))) :
      (G.selfPart h V).FiniteAt κ ρ s :=
    (JetKernel.tsum_normAt_le _ κ ρ s).trans_lt (hsumSelf V hV)
  have hbf (V : JetKernel p) (hV : V ∈ ({K, L} : Finset (JetKernel p))) :
      (∑' r : ℕ, (JetKernel.tsum (B V r)).normAt κ ρ s) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun _ => JetKernel.tsum_normAt_le _ κ ρ s)).trans_lt
      (hsumBranch V hV)
  have hbf' (V : JetKernel p) (hV : V ∈ ({K, L} : Finset (JetKernel p))) :
      (G.branchingPart h V).FiniteAt κ ρ s :=
    (JetKernel.tsum_normAt_le _ κ ρ s).trans_lt (hbf V hV)
  have hmemK : K ∈ ({K, L} : Finset (JetKernel p)) := by simp
  have hmemL : L ∈ ({K, L} : Finset (JetKernel p)) := by simp
  have hsc : (G.selfPart h K).LowEquivalentOn R' X' (G.selfPart h L) :=
    JetKernel.LowEquivalentOn.tsum_of_norms hκ hρ hs
      (hsumSelf K hmemK) (hsumSelf L hmemL) hself
  have hbc : (G.branchingPart h K).LowEquivalentOn R' X' (G.branchingPart h L) := by
    apply JetKernel.LowEquivalentOn.tsum_of_norms hκ hρ hs (hbf K hmemK) (hbf L hmemL)
    intro r
    apply JetKernel.LowEquivalentOn.tsum_of_norms hκ hρ hs
    · exact (ENNReal.le_tsum r).trans_lt (hsumBranch K hmemK)
    · exact (ENNReal.le_tsum r).trans_lt (hsumBranch L hmemL)
    · intro d
      exact (hbranch r d).smul _
  have hlc := ((hKL.mono hX).of_smaller_radius hR).add_of_finiteAt hsc hK hL
    (hsf K hmemK) (hsf L hmemL) hκ hρ hs
  exact hlc.add_of_finiteAt hbc (JetKernel.FiniteAt.add hK (hsf K hmemK) hs.le)
    (JetKernel.FiniteAt.add hL (hsf L hmemL) hs.le) (hbf' K hmemK) (hbf' L hmemL) hκ hρ hs

private theorem jetWick_normalize_one {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

/-- The actual Gaussian cumulant integration descends to the next
spectral region. The primitive hypotheses are exactly Fourier realization,
(G1)–(G2), and the convergence regime of the branching series.
The carry is included exactly once. -/
theorem jetWickCanonicalIntegration_lowEquivalentOn
    {p : Fin 2 → ℝ × ℝ} (h : ℕ) (g : ℕ → JetKernelOneStepPairingData p)
    {R R' : ℝ} {X X' : Set ℂ} (hR : R < Real.pi) (hR' : R' ≤ R)
    (hX : IsCompact X) (hXR : ∀ q ∈ X, ‖q‖ ≤ R) (hXX : X' ⊆ X)
    (F : Fin 2 → ℝ × ℝ → ℂ) (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → q ∈ X)
    (hg : g h = jetKernelOneStepShellPairingData p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))))
    {κ ρ s c₁ cΓ : ℝ} (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (g h) κ s c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (K L : JetKernel p) (hKL : K.LowEquivalentOn R X L)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hK : K.normAt κ ρ s ≤ ENNReal.ofReal x) (hL : L.normAt κ ρ s ≤ ENNReal.ofReal x) :
    ((jetKernelCanonicalIntegration g).integration h K).LowEquivalentOn R' X'
      ((jetKernelCanonicalIntegration g).integration h L) := by
  let G := jetKernelCanonicalIntegration g
  have hKs : K.FiniteAt κ ρ s := hK.trans_lt ENNReal.ofReal_lt_top
  have hLs : L.FiniteAt κ ρ s := hL.trans_lt ENNReal.ofReal_lt_top
  have hhalf (V : JetKernel p) (hV : V.FiniteAt κ ρ s) : V.FiniteAt κ ρ (s / 2) := by
    apply V.finiteAt_half_of_pretrimNorm_lt_top S.kappa_nonneg S.scale_pos.le
    exact (V.pretrimNorm_le_twice_normAt κ ρ s hρ S.scale_pos).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hV)
  have hA := S.oneStepEstimate ρ 0 1 hρ (by norm_num)
  have hA' : G.OneStepEstimate h κ ρ s c₁ cΓ jetKernelOneStepSelfConstant 0 1 := hA
  have hcon (r : ℕ) (d : JetKernelOneStepColorDatum (r + 1)) :
      (JetKernel.oneStepColorContraction (g h) (r + 1) d (fun _ => K)).LowEquivalentOn R' X'
        (JetKernel.oneStepColorContraction (g h) (r + 1) d (fun _ => L)) := by
    have S' : JetKernelTreeShellControl (jetKernelOneStepShellPairingData p
        (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))) κ s c₁ cΓ := hg ▸ S
    rw [hg]
    exact (jetWickCanonicalDatum_lowEquivalentOn hR hX hXR F hF hsupp hρ S' d _ _
      (fun _ => hKs) (fun _ => hLs) (fun _ => hKL)).of_smaller_radius hR' |>.mono hXX
  apply G.integration_lowEquivalentOn_of_contractions h hXX S.kappa_nonneg hρ (half_pos S.scale_pos)
    hR' hKL (hhalf K hKs) (hhalf L hLs)
  · intro d
    exact hcon 0 d.datum
  · intro r d
    exact hcon (r + 1) d
  · intro V hV
    have hn : V.normAt κ ρ s ≤ ENNReal.ofReal x := by
      rcases Finset.mem_insert.mp hV with he | he
      · rwa [he]
      · rw [Finset.mem_singleton.mp he]
        exact hL
    have hself := (hA' (by simp) hreserve).2 V
    simp only [jetWick_normalize_one] at hself
    exact (ENNReal.tsum_le_tsum (fun d => (G.self h d V).normAt_half_le_pretrimNorm
      κ ρ s S.kappa_nonneg S.scale_pos.le)).trans_lt
      (hself.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hn.trans_lt ENNReal.ofReal_lt_top)))
  · intro V hV
    have hn : V.normAt κ ρ s ≤ ENNReal.ofReal x := by
      rcases Finset.mem_insert.mp hV with he | he
      · rwa [he]
      · rw [Finset.mem_singleton.mp he]
        exact hL
    have hb := G.branchingDatumSeries_bound_of_oneStepNormEstimate h κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant 0 1 hA' (by simp) hreserve V x hx hn
      (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
    simp only [jetWick_normalize_one] at hb
    apply lt_of_le_of_lt ?_ (hb.trans_lt ENNReal.ofReal_lt_top)
    apply ENNReal.tsum_le_tsum
    intro r
    apply ENNReal.tsum_le_tsum
    intro d
    exact JetKernel.normAt_half_le_pretrimNorm _ κ ρ s S.kappa_nonneg S.scale_pos.le

end TiltedIsing.Impl.RG
