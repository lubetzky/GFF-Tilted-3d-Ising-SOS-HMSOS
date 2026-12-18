-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDerivative
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
public import TiltedIsing.Impl.RG.JetKernelNorm
import Mathlib.Tactic

/-! # Signed local readout of canonical marked branching data -/

public section

namespace TiltedIsing.Impl.RG

/-- Express the ordinary kernel in coordinates relative to the same
marked site as the source derivative. Its ordinary Fermi character
remains part of the coefficients (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] def JetKernel.recenterSource {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (u : ℤ × ℤ) : JetKernel p where
  value n α x := V.value n α (fun l => x l + u)
  antisymmetric n α x π := V.antisymmetric n α (fun l => x l + u) π
  support n α h x := V.support n α h (fun l => x l + u)
  translate n α x z := by
    have hx : (fun l => x l + z + u) = (fun l => x l + u + z) :=
      funext fun l => add_right_comm (x l) z u
    rw [hx]
    exact V.translate n α (fun l => x l + u) z

/-- The unchanged ordinary endpoint factor at the marked origin. All
anchored spatial sums have the same absolute values as at the original
origin, including the full degree norm used for the input. -/
theorem JetKernel.recenterSource_normAt {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (u : ℤ × ℤ) (κ ρ s : ℝ) : (V.recenterSource u).normAt κ ρ s = V.normAt κ ρ s := by
  unfold JetKernel.normAt JetKernel.degreeNorm
  apply tsum_congr
  intro n
  congr 1
  congr 1
  apply tsum_congr
  intro α
  rw [JetKernel.sectorNorm_eq_at _ _ _ _ _ 0, JetKernel.sectorNorm_eq_at _ _ _ _ _ 0]
  simp only [add_zero, recenterSource, V.norm_translate]

set_option backward.isDefEq.respectTransparency false in
/-- A branching datum with too few pairs for a spanning tree is
identically zero on the actual signed contraction, before any norm
estimate (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_eq_zero_of_pairs_lt
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (h : d.pairs < r)
    (U : Fin (r + 1) → SourceRGRawKernel) :
    sourceRGRawColorContraction g (r + 1) d U = 0 := by
  have hEmpty : IsEmpty (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) := by
    refine ⟨fun x => ?_⟩
    have hc := wickSpanningTrees_card x.1.property
    have hl := (contractionHistoryBlack_nodup x.2.val).length_le_card
    rw [contractionHistoryBlack_length, Fintype.card_fin, Finset.length_toList] at hl
    rw [Fintype.card_fin] at hc
    change _ ≤ d.pairs at hl
    omega
  letI : IsEmpty (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) := hEmpty
  have hc (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :
      renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z) = 0 := by
    rw [renormalizedVertexCumulant_eq_sum_sourceRGWickHistory d.family
      (fun i => (d.length i).symm ▸ d.even i)]
    exact Finset.sum_of_isEmpty _
  let C := jetKernelOneStepContraction (q := d.pairs) (n := d.external) d.family g.value
    (sourceRGRawMaskedInput d.family d.mask U)
  have hC (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) : C α x = 0 := by
    change (∑' z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ),
      jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask U)
        (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z)) = 0
    simp only [hc, mul_zero, tsum_zero]
  funext n α x
  by_cases hn : n = d.external
  · subst n
    change sourceRGRawSector (n := d.external) _ d.external α x = 0
    simp only [sourceRGRawSector, dite_true]
    simp only [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, hC, C, mul_zero, Finset.sum_const_zero]
  · exact dite_eq_right hn

set_option backward.isDefEq.respectTransparency false in
/-- Translating each child before the signed contraction translates the
output by the same amount. The change of variables is a bijection of
internal positions and uses the actual shell covariance translation
law (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_translate_inputs
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (U : Fin r → SourceRGRawKernel) (u : ℤ × ℤ)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawColorContraction g r d U n α (fun i => x i + u) =
      sourceRGRawColorContraction g r d (fun i m a y => U i m a (fun l => y l + u)) n α x := by
  let Uc : Fin r → SourceRGRawKernel := fun i m a y => U i m a (fun l => y l + u)
  change _ = sourceRGRawColorContraction g r d Uc n α x
  by_cases hn : n = d.external
  · subst n
    let K := sourceRGRawMaskedInput d.family d.mask U
    let Kc := sourceRGRawMaskedInput d.family d.mask Uc
    have hK i a y : Kc i a y = K i a (fun l => y l + u) := by
      simp only [K, Kc, sourceRGRawMaskedInput, Uc]
    let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
    let E : Z ≃ Z := Equiv.piCongrRight fun _ =>
      Equiv.prodCongr (Equiv.refl JetLeg) (Equiv.addRight u)
    have hc (z : Z) : jetKernelOneStepCovariance g.value (E z) =
        jetKernelOneStepCovariance g.value z := by
      ext i j
      exact g.translate u _ _
    have hy (z : Z) (a : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ)
        (j : Fin (d.pairs + d.pairs + d.external)) :
        jetKernelOneStepOccurrences (E z) a (fun i => y i + u) j =
          ((jetKernelOneStepOccurrences z a y j).1,
            (jetKernelOneStepOccurrences z a y j).2 + u) := by
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp only [jetKernelOneStepOccurrences, Fin.append_left]
        rfl
      · intro i
        simp [jetKernelOneStepOccurrences]
    have hordered (a : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ) :
        jetKernelOneStepContraction (q := d.pairs) (n := d.external) d.family g.value K a (fun l => y l + u) =
          jetKernelOneStepContraction (q := d.pairs) (n := d.external) d.family g.value Kc a y := by
      unfold jetKernelOneStepContraction
      rw [← E.tsum_eq]
      apply tsum_congr
      intro z
      simp only [hc, jetKernelOneStepInputProduct, hy]
      congr 1
    change sourceRGRawSector (n := d.external) _ d.external α (fun i => x i + u) =
      sourceRGRawSector (n := d.external) _ d.external α x
    simp only [sourceRGRawSector, dite_true]
    change jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) d.family g.value K α (fun i => x i + u) =
      jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) d.family g.value Kc α x
    simp only [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, Function.comp_def, hordered]
  · change sourceRGRawSector (n := d.external) _ n α (fun i => x i + u) =
      sourceRGRawSector (n := d.external) _ n α x
    simp only [sourceRGRawSector, dite_eq_right hn]

set_option backward.isDefEq.respectTransparency false in
/-- The full signed marked contraction has the same translation law as
each color datum. Its arity factorial, marked slots, and signs are
unchanged when the output and every child use the marked chart
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawMarkedContraction_translate_inputs
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V U : SourceRGRawKernel) (u : ℤ × ℤ)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let center (K : SourceRGRawKernel) : SourceRGRawKernel :=
      fun m a y => K m a (fun l => y l + u)
    sourceRGRawMarkedContraction g V U n α (fun l => x l + u) =
      sourceRGRawMarkedContraction g (center V) (center U) n α x := by
  classical
  intro center
  unfold sourceRGRawMarkedContraction
  apply congrArg₂ (· + ·)
  · apply tsum_congr
    intro z
    exact sourceRGRawColorContraction_translate_inputs g z.datum (fun _ => U) u n α x
  · apply tsum_congr
    intro r
    apply tsum_congr
    intro d
    apply congrArg (((r + 2).factorial : ℂ)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro i _
    have he : (fun k => center (Function.update (fun _ : Fin (r + 2) => V) i U k)) =
        Function.update (fun _ => center V) i (center U) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hk]
    exact (sourceRGRawColorContraction_translate_inputs g d
      (Function.update (fun _ => V) i U) u n α x).trans
        (congrArg (fun W => sourceRGRawColorContraction g (r + 2) d W n α x) he)

/-- The four signed zero-momentum readouts are invariant under the
change to the marked positions. The translated row is a bijective
reindexing before taking the sum (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawBilinearReadout_translate (U : SourceRGRawKernel) (u : ℤ × ℤ)
    (w w' : Fin 2) :
    sourceRGRawBilinearReadout (fun n α x => U n α (fun l => x l + u)) w w' =
      sourceRGRawBilinearReadout U w w' :=
  (Equiv.addRight (fun _ : Fin 2 => u)).tsum_eq _

/-- The differentiated physical step in the marked chart. This identity
uses the causal normalization and recentered ordinary kernel in
both the free carry and the signed contraction (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawOneSource_centered_succ_of_contractedDerivative
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j : ℕ) (u : ℤ × ℤ)
    (hδ : ∀ n α x, DifferentiableAt ℂ
      (fun t : ℂ => sourceRGSourceFieldDifference D shells H V₀ δ₀ j (t • a) n α x) 0)
    (hK : CoefficientRgPhysicalSourceContractedDerivative D shells H V₀ δ₀ a j) :
    let U (k : ℕ) : SourceRGRawKernel := fun n α x => sourceRGRawOneSource
      (sourceRGSourceFieldDifference D shells H V₀ δ₀ k) a n α (fun l => x l + u)
    let V := (sourceRGSourceFreeInput D shells H V₀ j).recenterSource u
    U (j + 1) = sourceRGRawNormalize (H.normalization j)
      (sourceRGRawAdd (U j) (sourceRGRawMarkedContraction (sourceRGPairing D shells j) V.value (U j))) := by
  intro U V
  have he := sourceRGSourceFieldDifference_oneSource_succ_of_contractedDerivative
    D shells H V₀ δ₀ a j hδ hK
  funext n α x
  change sourceRGRawOneSource (sourceRGSourceFieldDifference D shells H V₀ δ₀ (j + 1)) a n α
    (fun l => x l + u) = _
  rw [he]
  simp only [sourceRGRawNormalize, sourceRGRawAdd, sourceRGRawMarkedContraction_translate_inputs]
  rfl

/-- The arity/mark/color/position mass required to exchange the
actual local branching readout. The normalization and arity
factorial have already been applied to each signed term. -/
@[expose] noncomputable def sourceRGRawCanonicalLocalTerm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (w w' : Fin 2)
    (v : (Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)) × (Fin 2 → ℤ × ℤ)) : ℂ :=
  ((v.1.1 + 2).factorial : ℂ)⁻¹ * (ζ⁻¹ * sourceRGRawColorContraction g (v.1.1 + 2) v.1.2.1
    (Function.update (fun _ => V) v.1.2.2 U) 2
    ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] v.2)

set_option backward.isDefEq.respectTransparency false in
/-- Absolute mass on the canonical marked data justifies taking
the physical local readout before or after the signed positive
branching sum, with every factor in the same position
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawBilinearReadout_branching_eq_tsum_of_canonicalMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (w w' : Fin 2)
    (h : Summable (fun v => ‖sourceRGRawCanonicalLocalTerm g ζ V U w w' v‖)) :
    ζ⁻¹ * sourceRGRawBilinearReadout (fun n α x =>
      ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
        ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
          sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V) i U) n α x)
      w w' =
    ∑' v, sourceRGRawCanonicalLocalTerm g ζ V U w w' v := by
  let I := Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)
  let X := Fin 2 → ℤ × ℤ
  let T := sourceRGRawCanonicalLocalTerm g ζ V U w w'
  have hT : Summable T := h.of_norm
  have hX (x : X) : Summable (fun u : I => T (u, x)) :=
    hT.comp_injective (fun _ _ he => congrArg Prod.fst he)
  have hI (r : ℕ) (x : X) :
      Summable (fun u : Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2) =>
        T (⟨r, u⟩, x)) :=
    (hX x).comp_injective (fun _ _ he => (Sigma.mk.inj he).2.eq)
  have hswap : Summable (fun u : X × I => T (u.2, u.1)) := hT.prod_symm
  rw [← (Equiv.prodComm X I).tsum_eq T]
  change _ = ∑' u : X × I, T (u.2, u.1)
  rw [hswap.tsum_prod]
  unfold sourceRGRawBilinearReadout
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  simp only [← tsum_mul_left]
  rw [(hX x).tsum_sigma]
  apply tsum_congr
  intro r
  rw [(hI r x).tsum_sigma]
  apply tsum_congr
  intro d
  rw [tsum_fintype, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [T, sourceRGRawCanonicalLocalTerm]
  ring

end TiltedIsing.Impl.RG
