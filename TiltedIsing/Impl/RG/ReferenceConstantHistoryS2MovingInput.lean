-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingDeterminant
import TiltedIsing.Impl.RG.CriticalDataMovingNormalization
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import TiltedIsing.Impl.RG.JetKernelTrimScalar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # All-degree transport of the reference input

See the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]. The determinant comparison for a
signed shell needs each inherited vertex at its full routed momentum,
including all orderings of the external fields.
-/

public section

open Classical Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem referenceLocalSymbol_eq_zero_of_value
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
    (h : ∀ (m : Fin (n + 1) → JetMultiIndex) x, K.value (n + 1) (fun i => (α i, m i)) x = 0) :
    K.symbol n α q = 0 := by
  simp only [JetKernel.symbol, h, zero_mul, tsum_zero, Finset.sum_const_zero]

private theorem referenceLocalQuartic_symbol_const
    {p : Fin 2 → ℝ × ℝ} (s : ℝ) (l : JetLocalCoefficients)
    (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ) :
    (JetKernel.localize p s l).symbol 3 α q = (JetKernel.localize p s l).symbol 3 α 0 := by
  let L := JetKernel.localize p s l
  rw [(JetKernel.localize_isOnsite p s l).symbol_eq,
    (JetKernel.localize_isOnsite p s l).symbol_eq]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : L.value 4 (fun i => (α i, m i)) (fun _ => 0) = 0
  · simp only [L] at h
    simp only [h, zero_mul]
  · have hm : ∀ i, m i = JetMultiIndex.zero :=
      (JetKernel.localize_degree_jets p s l 4 _ _ h).2 rfl
    simp only [jetWordMultiplier, hm, jetLegMultiplier_zero, Finset.prod_const_one]

private theorem referenceLocalQuartic_transport
    {p p' : Fin 2 → ℝ × ℝ} (s s' : ℝ) (l l' : JetLocalCoefficients)
    (c : ℂ) (hc : l.quartic = c * l'.quartic)
    (α : Fin 4 → Fin 4) (q q' : Fin 4 → ℝ × ℝ) :
    (JetKernel.localize p s l).symbol 3 α q =
      c * (JetKernel.localize p' s' l').symbol 3 α q' := by
  rw [referenceLocalQuartic_symbol_const s l α q,
    referenceLocalQuartic_symbol_const s' l' α q']
  let L := JetKernel.localize p s l
  let L' := JetKernel.localize p' s' l'
  by_cases ha : Function.Injective α
  · let π : Equiv.Perm (Fin 4) := Equiv.ofBijective α ⟨ha, Finite.surjective_of_injective ha⟩
    have hp (P : Fin 2 → ℝ × ℝ) :
        InfraredReciprocalMomentum
          (jetWordMomentum P (fun i => (id i, JetMultiIndex.zero)) + jetQuasiMomentum id 0) := by
      rw [← jetPhysicalMomentum_sum]
      exact (jetPhysicalCarrier_quartic_zero P 0 le_rfl).2
    change L.symbol 3 (id ∘ π) ((0 : Fin 4 → ℝ × ℝ) ∘ π) =
      c * L'.symbol 3 (id ∘ π) ((0 : Fin 4 → ℝ × ℝ) ∘ π)
    rw [L.symbol_permute 3 id 0 (hp p) π, L'.symbol_permute 3 id 0 (hp p') π,
      JetKernel.localize_quartic_symbol, JetKernel.localize_quartic_symbol, hc]
    ring
  · have hz (P : Fin 2 → ℝ × ℝ) (b : ℝ) (a : JetLocalCoefficients) :
        (JetKernel.localize P b a).symbol 3 α 0 = 0 := by
      apply referenceLocalSymbol_eq_zero_of_value
      intro m x
      by_cases hm : ∀ i, m i = JetMultiIndex.zero
      · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp ha
        by_contra hv
        have hsite : ∀ i j, x i = x j := by
          by_contra hx
          exact hv (JetKernel.localize_isOnsite P b a _ _ _ hx)
        exact hv ((JetKernel.localize P b a).value_eq_zero_of_repeated 4 _ x i j hne
          (Prod.ext hij ((hm i).trans (hm j).symm)) (hsite i j))
      · by_contra hn
        exact hm ((JetKernel.localize_degree_jets P b a 4 _ _ hn).2 rfl)
    rw [hz p s l, hz p' s' l', mul_zero]

private theorem referenceLocalQuadratic_isWord
    {p : Fin 2 → ℝ × ℝ} (s : ℝ) (l : JetLocalCoefficients)
    (α : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (x : Fin 2 → ℤ × ℤ)
    (hn : (JetKernel.localize p s l).value 2 (fun i => (α i, m i)) x ≠ 0) :
    ∃ (w : Fin 2) (π : Equiv.Perm (Fin 2)), α = jetQuadraticLabels w ∘ π := by
  have hword (w : Fin 2) (m' : JetMultiIndex) (c : ℂ)
      (he : (jetLocalQuadratic p w m' c).value 2 (fun i => (α i, m i)) x ≠ 0) :
      ∃ (w : Fin 2) (π : Equiv.Perm (Fin 2)), α = jetQuadraticLabels w ∘ π := by
    obtain ⟨h, π, hp⟩ := JetKernel.onsite_nonzero_word p 2 _ _ _ _ _ c 2 _ _ he
    refine ⟨w, π.symm, funext fun i => ?_⟩
    have hi := congrArg (fun b : Fin 2 → JetLeg => (b (π.symm i)).1) hp
    simp only [Function.comp_apply, Fin.cast_eq_self, Equiv.apply_symm_apply] at hi ⊢
    rw [hi]
    generalize π.symm i = a
    fin_cases a <;> rfl
  by_contra h
  have hq (w : Fin 2) (m' : JetMultiIndex) (c : ℂ) :
      (jetLocalQuadratic p w m' c).value 2 (fun i => (α i, m i)) x = 0 := by
    by_contra hz
    exact h (hword w m' c hz)
  have h4 : (jetLocalQuartic p l.quartic).value 2 (fun i => (α i, m i)) x = 0 := by
    simp [jetLocalQuartic, JetKernel.onsite]
  exact hn (by simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, hq, h4,
    Finset.sum_const_zero, add_zero])

private theorem referenceLocalQuadratic_transport
    {p p' : Fin 2 → ℝ × ℝ} (s s' : ℝ) (l l' : JetLocalCoefficients)
    (T : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ)
    (h : ∀ w q, (JetKernel.localize p s l).symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      (JetKernel.localize p' s' l').symbol 1 (jetQuadraticLabels w) (fun _ => T q))
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hq : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α q i))
    (hq' : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p' α (T ∘ q) i)) :
    (JetKernel.localize p s l).symbol 1 α q =
      (JetKernel.localize p' s' l').symbol 1 α (T ∘ q) := by
  by_cases hw : ∃ (w : Fin 2) (π : Equiv.Perm (Fin 2)), α = jetQuadraticLabels w ∘ π
  · obtain ⟨w, π, rfl⟩ := hw
    let u := q ∘ π.symm
    have ht (P : Fin 2 → ℝ × ℝ) (k : Fin 2 → ℝ × ℝ) :
        (∑ i, infraredPhysicalMomenta P (jetQuadraticLabels w ∘ π) (k ∘ π) i) =
          ∑ i, infraredPhysicalMomenta P (jetQuadraticLabels w) k i :=
      Equiv.sum_comp π (fun i => infraredPhysicalMomenta P (jetQuadraticLabels w) k i)
    have he : u ∘ π = q := by funext i; simp [u]
    have ht' : (T ∘ u) ∘ π = T ∘ q := congrArg (fun f => T ∘ f) he
    rw [← he, ht p u, jetPhysicalMomentum_sum] at hq
    rw [← ht', ht p' (T ∘ u), jetPhysicalMomentum_sum] at hq'
    rw [← ht', ← he, JetKernel.symbol_permute _ _ _ _ hq,
      JetKernel.symbol_permute _ _ _ _ hq']
    congr 1
    simpa only [JetKernel.localize_quadratic_symbol, Function.comp_apply] using h w (u 1)
  · have hz (P : Fin 2 → ℝ × ℝ) (b : ℝ) (a : JetLocalCoefficients) (k : Fin 2 → ℝ × ℝ) :
        (JetKernel.localize P b a).symbol 1 α k = 0 := by
      apply referenceLocalSymbol_eq_zero_of_value
      intro m x
      by_contra hne
      exact hw (referenceLocalQuadratic_isWord b a α m x hne)
    rw [hz p s l, hz p' s' l']

private theorem referenceLocalSymbol_transport
    {p p' : Fin 2 → ℝ × ℝ} (s s' : ℝ) (l l' : JetLocalCoefficients)
    (T : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) (c : ℂ)
    (h2 : ∀ w q, (JetKernel.localize p s l).symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      (JetKernel.localize p' s' l').symbol 1 (jetQuadraticLabels w) (fun _ => T q))
    (h4 : l.quartic = c * l'.quartic)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α q i))
    (hq' : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p' α (T ∘ q) i)) :
    (JetKernel.localize p s l).symbol (n + 1) α q =
      c ^ ((n + 2) / 2 - 1) * (JetKernel.localize p' s' l').symbol (n + 1) α (T ∘ q) := by
  rcases n with _ | _ | _ | n
  · simpa using referenceLocalQuadratic_transport s s' l l' T h2 α q hq hq'
  · have hz (P : Fin 2 → ℝ × ℝ) (b : ℝ) (a : JetLocalCoefficients) (u : Fin 3 → ℝ × ℝ) :
        (JetKernel.localize P b a).symbol 2 α u = 0 :=
      JetKernel.symbol_eq_zero_of_not_supported _ _ _ _ (fun h => (by decide : ¬ Even 3) h.2.1)
    rw [hz p s l, hz p' s' l', mul_zero]
  · simpa using referenceLocalQuartic_transport s s' l l' c h4 α q (T ∘ q)
  · have hz (P : Fin 2 → ℝ × ℝ) (b : ℝ) (a : JetLocalCoefficients)
        (u : Fin (n + 1 + 1 + 1 + 2) → ℝ × ℝ) :
        (JetKernel.localize P b a).symbol (n + 1 + 1 + 1 + 1) α u = 0 := by
      apply referenceLocalSymbol_eq_zero_of_value
      intro m x
      apply JetKernel.localize_value_eq_zero_of_four_lt
      omega
    rw [hz p s l, hz p' s' l', mul_zero]

/-- Statement (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
For two actual outer reference charts, compare the pre-trim symbols at
a conserved word in the smaller physical ellipses and compare the
quadratic germs and constant quartic at the origin. The same field ratio
normalizes both. The actual restart at every degree carries exactly
the pre-trim factor `c ^ (degree / 2 - 1)`, including permutations of
the external labels. -/
theorem criticalF54_referenceInput_trim_transport_of_symbols
    (D D' : AdaptedInfraredCutoffData) (k : ℕ)
    (U : JetKernel D.shell.p) (U' : JetKernel D'.shell.p)
    (ζ c : ℂ) (T : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ)
    {κ ρ s κ' ρ' s' : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hκ' : 0 < κ') (hρ' : 0 < ρ') (hs' : 0 < s')
    (hU : (U.normalize ζ).FiniteAt κ ρ s) (hU' : (U'.normalize ζ).FiniteAt κ' ρ' s')
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      ((U.normalize ζ).trim D.shell k).FiniteAt κ ρ s)
    (htrim' : letI : JetSamplingKernel := jetF54SamplingKernel D'
      ((U'.normalize ζ).trim D'.shell k).FiniteAt κ' ρ' s')
    (h2 : ∀ w, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      U.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
        U'.symbol 1 (jetQuadraticLabels w) (fun _ => T q))
    (h4 : U.symbol 3 id 0 = c * U'.symbol 3 id 0)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : SourceRGPhysicalMomenta D k α q)
    (hq' : SourceRGPhysicalMomenta D' k α (T ∘ q))
    (h : U.symbol (n + 1) α q = c ^ ((n + 2) / 2 - 1) * U'.symbol (n + 1) α (T ∘ q)) :
    (letI : JetSamplingKernel := jetF54SamplingKernel D;
      ((U.normalize ζ).trim D.shell k).symbol (n + 1) α q) =
      c ^ ((n + 2) / 2 - 1) * (letI : JetSamplingKernel := jetF54SamplingKernel D';
        ((U'.normalize ζ).trim D'.shell k).symbol (n + 1) α (T ∘ q)) := by
  rw [criticalF54_trim_symbol_eq_sub_adapted D k hU hκ hρ hs htrim n α q hq,
    criticalF54_trim_symbol_eq_sub_adapted D' k hU' hκ' hρ' hs' htrim' n α (T ∘ q) hq']
  let K := U.normalize ζ
  let K' := U'.normalize ζ
  let a := infraredScale D.shell k
  let a' := infraredScale D'.shell k
  have ha : 0 < a := div_pos D.shell.dStar.property (by positivity)
  have ha' : 0 < a' := div_pos D'.shell.dStar.property (by positivity)
  have hg (w : Fin 2) : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ),
      K.symbol 1 (jetQuadraticLabels w) (fun _ => v) =
        K'.symbol 1 (jetQuadraticLabels w) (fun _ => T v) := by
    filter_upwards [h2 w] with v hv
    simp only [K, K', JetKernel.symbol_normalize, hv]
  have ht (w : Fin 2) (v : ℝ × ℝ) :
      (JetKernel.localize D.shell.p a (K.localReadout a)).symbol 1 (jetQuadraticLabels w)
        (fun _ => v) =
      (JetKernel.localize D'.shell.p a' (K'.localReadout a')).symbol 1 (jetQuadraticLabels w)
        (fun _ => T v) :=
    criticalReferenceLocalizedQuadratic_move_of_symbol_germ K K' ha.ne' ha'.ne' T w (hg w)
      (hU'.referenceQuadratic_differentiableAt hκ' hρ' hs' w) v
  have hl : (K.localReadout a).quartic = c * (K'.localReadout a').quartic := by
    change K.symbol 3 id 0 = c * K'.symbol 3 id 0
    simp only [K, K', JetKernel.symbol_normalize, h4]
    ring
  rw [referenceLocalSymbol_transport a a' (K.localReadout a) (K'.localReadout a') T c
    ht hl n α q hq.2 hq'.2, JetKernel.symbol_normalize, JetKernel.symbol_normalize, h]
  ring

/-- The bare and renewed quartic endpoints have the same scaling in
every ordered symbol when the input quartics are expressed in their
respective determinant units (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalReferencePrescribedLocal_transport
    (D D' : AdaptedInfraredCutoffData) (l l' z : ℕ → ℝ) (k : ℕ)
    (c : ℂ) (T : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ)
    (hl : (l k : ℂ) = c * (l' k : ℂ))
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : SourceRGPhysicalMomenta D k α q)
    (hq' : SourceRGPhysicalMomenta D' k α (T ∘ q)) :
    (JetKernel.localize D.shell.p (infraredScale D.shell k)
      ((criticalPureReferenceHistory l z).localCoefficients k)).symbol (n + 1) α q =
    c ^ ((n + 2) / 2 - 1) * (JetKernel.localize D'.shell.p (infraredScale D'.shell k)
      ((criticalPureReferenceHistory l' z).localCoefficients k)).symbol (n + 1) α (T ∘ q) := by
  refine referenceLocalSymbol_transport _ _ _ _ T c ?_ hl n α q hq.2 hq'.2
  intro w v
  simp [JetKernel.localize_quadratic_symbol, criticalPureReferenceHistory]

/-- The coordinate change preserves the exact conserving carrier of
reference words whose signed Fermi centers cancel in both charts
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). This includes the routed vertex
words with separate conservation of each flavor charge. -/
theorem criticalMovingReferenceMomenta_transport
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y))
    (y y' : DressedSourceParameter F.s₀.val F.bStar)
    (j : ℕ) {n : ℕ} (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ)
    (hcenter : jetWordMomentum (D y).shell.p (fun i => (α i, JetMultiIndex.zero)) = 0)
    (hcenter' : jetWordMomentum (D y').shell.p (fun i => (α i, JetMultiIndex.zero)) = 0)
    (h : ∀ i, momentumNorm ((D y).A (q i)) ≤ 2 * infraredScale (D y).shell j)
    (hzero : ∑ i, infraredPhysicalMomenta (D y).shell.p α q i = 0) :
    let q' := fun i => (D y').A.symm ((D y).A (q i))
    (∀ i, momentumNorm ((D y').A (q' i)) ≤ 2 * infraredScale (D y').shell j) ∧
      (∑ i, infraredPhysicalMomenta (D y').shell.p α q' i) = 0 := by
  intro q'
  obtain ⟨hs, _⟩ := criticalMovingReferenceCharts_scale_profile F D hchart y y'
  let T := (D y).A.trans (D y').A.symm
  have he : q' = T ∘ q := rfl
  constructor
  · intro i
    have he' : infraredScale (D y).shell j = infraredScale (D y').shell j := by
      unfold infraredScale
      rw [hs]
    rw [← he']
    simpa only [q', ContinuousLinearEquiv.apply_symm_apply] using h i
  · rw [jetPhysicalMomentum_sum, hcenter, zero_add] at hzero
    rw [jetPhysicalMomentum_sum, hcenter', zero_add, he]
    have ht : jetQuasiMomentum α (T ∘ q) = T (jetQuasiMomentum α q) := by
      simp only [jetQuasiMomentum, Function.comp_apply, map_sum, map_smul]
    rw [ht, hzero, map_zero]

private theorem canonicalReferenceInput_zero_eq
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)).flowInput
      D.shell (criticalCanonicalReadoutHistory l z 0) (JetKernel.zero D.shell.p) 0 =
      JetKernel.localize D.shell.p (infraredScale D.shell 0)
        ((criticalPureReferenceHistory l z).localCoefficients 0) := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  let V := JetKernel.zero D.shell.p
  have hV : V.smul 0 = V := by
    apply JetKernel.ext_value
    funext n a x
    exact zero_mul _
  have htrim := V.trim_smul 0 D.shell 0
  rw [hV] at htrim
  have hz : (V.trim D.shell 0).smul 0 = V := by
    apply JetKernel.ext_value
    funext n a x
    exact zero_mul _
  rw [hz] at htrim
  change (JetKernel.localize D.shell.p (infraredScale D.shell 0)
    ((criticalPureReferenceHistory l z).localCoefficients 0)).add (V.trim D.shell 0) = _
  rw [htrim]
  apply JetKernel.ext_value
  funext n a x
  exact add_zero _

/-- At the first matching shell the actual input is the bare local
quartic. Its full symbol carries precisely the retained-degree
determinant factor (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalCanonicalReferenceInput_zero_transport
    (D D' : AdaptedInfraredCutoffData) (l l' z : ℕ → ℝ)
    (c : ℂ) (T : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ)
    (hl : (l 0 : ℂ) = c * (l' 0 : ℂ))
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : SourceRGPhysicalMomenta D 0 α q)
    (hq' : SourceRGPhysicalMomenta D' 0 α (T ∘ q)) :
    let input (P : AdaptedInfraredCutoffData) (a : ℕ → ℝ) :=
      letI : JetSamplingKernel := jetF54SamplingKernel P
      (jetKernelCanonicalIntegration (criticalCanonicalReferencePairing P z)).flowInput
        P.shell (criticalCanonicalReadoutHistory a z 0) (JetKernel.zero P.shell.p) 0
    (input D l).symbol (n + 1) α q =
      c ^ ((n + 2) / 2 - 1) * (input D' l').symbol (n + 1) α (T ∘ q) := by
  dsimp only
  rw [canonicalReferenceInput_zero_eq D l z, canonicalReferenceInput_zero_eq D' l' z]
  exact criticalReferencePrescribedLocal_transport D D' l l' z 0 c T hl n α q hq hq'

private theorem canonicalReferenceInput_succ_eq
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (j : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let G := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)
    let H := criticalCanonicalReadoutHistory l z (j + 1)
    G.flowInput D.shell H (JetKernel.zero D.shell.p) (j + 1) =
      (JetKernel.localize D.shell.p (infraredScale D.shell (j + 1))
        ((criticalPureReferenceHistory l z).localCoefficients (j + 1))).add
          (((criticalCanonicalReferenceUnrescaled D l z j).normalize
            (1 + (z (j + 1) : ℂ))).trim D.shell (j + 1)) := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  let g := criticalCanonicalReferencePairing D z
  let H := criticalCanonicalReadoutHistory l z (j + 1)
  let H' := criticalCanonicalReadoutHistory l z j
  have h := canonicalIrrelevantFlow_congr_prefix D.shell (JetKernel.zero D.shell.p)
    (g := g) (g' := g) (H := H) (H' := H') j (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k hk => by
      simp only [H, H', criticalCanonicalReadoutHistory, hk, hk.trans (Nat.lt_succ_self j),
        ite_true])
  change (jetKernelCanonicalIntegration g).flowInput D.shell H (JetKernel.zero D.shell.p) (j + 1) = _
  simp only [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow]
  rw [h]
  simp only [H, H', g, criticalCanonicalReferenceUnrescaled, JetKernelIntegration.flowInput,
    criticalCanonicalReadoutHistory, criticalPureReferenceHistory, Nat.lt_succ_self, ite_true]

/-- Statement (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
On the actual canonical prescribed histories, transport the entire
input at step `j + 1` from transport of the preceding unrescaled output.
The two charts use the same prescribed scalar history. The local
quartic is renewed in the two chart units and the inherited kernel is
normalized and trimmed once. Both Fourier words lie in the next
physical ellipses, including their boundary. -/
theorem criticalCanonicalReferenceInput_succ_transport_of_symbols
    (D D' : AdaptedInfraredCutoffData) (l l' z : ℕ → ℝ) (j : ℕ)
    (c : ℂ) (T : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ)
    (hl : (l (j + 1) : ℂ) = c * (l' (j + 1) : ℂ))
    {κ ρ s κ' ρ' s' : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hκ' : 0 < κ') (hρ' : 0 < ρ') (hs' : 0 < s')
    (hU : let U := criticalCanonicalReferenceUnrescaled D l z j
      (U.normalize (1 + (z (j + 1) : ℂ))).FiniteAt κ ρ s)
    (hU' : let U' := criticalCanonicalReferenceUnrescaled D' l' z j
      (U'.normalize (1 + (z (j + 1) : ℂ))).FiniteAt κ' ρ' s')
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      let U := criticalCanonicalReferenceUnrescaled D l z j
      ((U.normalize (1 + (z (j + 1) : ℂ))).trim D.shell (j + 1)).FiniteAt κ ρ s)
    (htrim' : letI : JetSamplingKernel := jetF54SamplingKernel D'
      let U' := criticalCanonicalReferenceUnrescaled D' l' z j
      ((U'.normalize (1 + (z (j + 1) : ℂ))).trim D'.shell (j + 1)).FiniteAt κ' ρ' s')
    (h2 : let U := criticalCanonicalReferenceUnrescaled D l z j
      let U' := criticalCanonicalReferenceUnrescaled D' l' z j
      ∀ w, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
        U.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
          U'.symbol 1 (jetQuadraticLabels w) (fun _ => T q))
    (h4 : (criticalCanonicalReferenceUnrescaled D l z j).symbol 3 id 0 =
      c * (criticalCanonicalReferenceUnrescaled D' l' z j).symbol 3 id 0)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : SourceRGPhysicalMomenta D (j + 1) α q)
    (hq' : SourceRGPhysicalMomenta D' (j + 1) α (T ∘ q))
    (h : (criticalCanonicalReferenceUnrescaled D l z j).symbol (n + 1) α q =
      c ^ ((n + 2) / 2 - 1) *
        (criticalCanonicalReferenceUnrescaled D' l' z j).symbol (n + 1) α (T ∘ q)) :
    let input (P : AdaptedInfraredCutoffData) (a : ℕ → ℝ) :=
      letI : JetSamplingKernel := jetF54SamplingKernel P
      (jetKernelCanonicalIntegration (criticalCanonicalReferencePairing P z)).flowInput
        P.shell (criticalCanonicalReadoutHistory a z (j + 1)) (JetKernel.zero P.shell.p) (j + 1)
    (input D l).symbol (n + 1) α q =
      c ^ ((n + 2) / 2 - 1) * (input D' l').symbol (n + 1) α (T ∘ q) := by
  dsimp only
  rw [canonicalReferenceInput_succ_eq D l z j, canonicalReferenceInput_succ_eq D' l' z j]
  let L := JetKernel.localize D.shell.p (infraredScale D.shell (j + 1))
    ((criticalPureReferenceHistory l z).localCoefficients (j + 1))
  let L' := JetKernel.localize D'.shell.p (infraredScale D'.shell (j + 1))
    ((criticalPureReferenceHistory l' z).localCoefficients (j + 1))
  have hL : L.FiniteAt κ ρ s :=
    (JetKernel.localize_isOnsite _ _ _).finiteAt_of_degree_bound 4
      (JetKernel.localize_value_eq_zero_of_four_lt _ _ _) κ ρ s
  have hL' : L'.FiniteAt κ' ρ' s' :=
    (JetKernel.localize_isOnsite _ _ _).finiteAt_of_degree_bound 4
      (JetKernel.localize_value_eq_zero_of_four_lt _ _ _) κ' ρ' s'
  rw [hL.symbol_add htrim hκ.le hρ hs, hL'.symbol_add htrim' hκ'.le hρ' hs',
    criticalReferencePrescribedLocal_transport D D' l l' z (j + 1) c T hl n α q hq hq',
    criticalF54_referenceInput_trim_transport_of_symbols D D' (j + 1) _ _ _ c T
      hκ hρ hs hκ' hρ' hs' hU hU' htrim htrim' h2 h4 n α q hq hq' h]
  ring

/-- The same moving momentum map on the loop integration plane has
Jacobian `|det A| / |det A'|` (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalReferenceLoop_change_det (D D' : AdaptedInfraredCutoffData) :
    let T := D.A.trans D'.A.symm
    let T₂ := referencePairCoordinates.trans (T.trans referencePairCoordinates.symm)
    |T₂.toLinearEquiv.toLinearMap.det| =
      |D.A.toLinearEquiv.toLinearMap.det| / |D'.A.toLinearEquiv.toLinearMap.det| := by
  intro T T₂
  have h : T₂.toLinearEquiv.toLinearMap.det = T.toLinearEquiv.toLinearMap.det :=
    LinearMap.det_conj T.toLinearEquiv.toLinearMap referencePairCoordinates.symm.toLinearEquiv
  rw [h]
  change |LinearMap.det (D'.A.symm.toLinearEquiv.toLinearMap.comp D.A.toLinearEquiv.toLinearMap)| = _
  rw [LinearMap.det_comp, ← LinearEquiv.coe_det, abs_mul, mul_comm]
  change |D.A.toLinearEquiv.toLinearMap.det| * |(↑(LinearEquiv.det D'.A.toLinearEquiv.symm) : ℝ)| = _
  rw [LinearEquiv.det_symm, map_inv, Units.val_inv_eq_inv_val, LinearEquiv.coe_det, abs_inv]
  rfl

private theorem referenceLoopIntegral_comp_equiv {L : Type*} [Fintype L]
    (T : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane)
    (f : (L → ReferenceSamplingPlane) → ℂ) :
    (∫ k : L → ReferenceSamplingPlane, f (fun e => T (k e))) =
      (|T.toLinearEquiv.toLinearMap.det|⁻¹ ^ Fintype.card L : ℝ) • ∫ k, f k := by
  let U : (L → ReferenceSamplingPlane) ≃L[ℝ] (L → ReferenceSamplingPlane) :=
    ContinuousLinearEquiv.piCongrRight (fun _ => T)
  have hU : U.toLinearEquiv.toLinearMap =
      LinearMap.pi (fun i => T.toLinearEquiv.toLinearMap ∘ₗ LinearMap.proj i) := by
    ext x i
    rfl
  have hdet : U.toLinearEquiv.toLinearMap.det = T.toLinearEquiv.toLinearMap.det ^ Fintype.card L := by
    rw [hU, LinearMap.det_pi, Finset.prod_const, Finset.card_univ]
  have hne : U.toLinearEquiv.toLinearMap.det ≠ 0 :=
    LinearEquiv.coe_det U.toLinearEquiv ▸ (LinearEquiv.det U.toLinearEquiv).ne_zero
  calc
    _ = ∫ k, f k ∂Measure.map U.toLinearEquiv.toLinearMap volume :=
      (integral_map_equiv U.toHomeomorph.toMeasurableEquiv f).symm
    _ = _ := by
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, integral_smul_measure,
        abs_inv, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), hdet, abs_pow, inv_pow]

private theorem referenceDatum_halfDegrees {r : ℕ} (a : JetKernelOneStepColorDatum r) :
    (∑ i, ((a.degree i + 2) / 2 - 1)) = a.pairs + a.external / 2 - r := by
  have hsum : (∑ i, (a.degree i + 2) / 2) = a.pairs + a.external / 2 := by
    have he (n : ℕ) (hn : Even n) : 2 * (n / 2) = n := by
      obtain ⟨k, rfl⟩ := hn
      omega
    have h : 2 * (∑ i, (a.degree i + 2) / 2) = a.pairs + a.pairs + a.external := by
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl (fun i _ => he _ (a.even i))).trans a.total_degree
    rw [← he _ a.external_even] at h
    omega
  have hsub := Finset.sum_tsub_distrib (s := (Finset.univ : Finset (Fin r)))
    (f := fun i => (a.degree i + 2) / 2) (g := fun _ => 1)
    (fun i _ => by omega)
  rw [hsub, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id]

/-- Statement (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
In an actual canonical self or branching datum `a`, the selected tree
lines give an injection from the non-root vertices into the original
paired occurrences. The complementary lines carry the independent
loop variables. If the signed integrands have the transported product
of degree factors at corresponding loop momenta, their full integrals
carry exactly the degree factor of the retained word. The statement
allows inherited vertices of every even degree and keeps the sign
and normalization inside the integrands. -/
theorem referenceDatum_loopIntegral_determinant_scaling_of_transport {r : ℕ}
    (a : JetKernelOneStepColorDatum r) (root : Fin r)
    (treeLine : {v : Fin r // v ≠ root} ↪ Fin a.pairs)
    (T : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane)
    (F F' : ({e : Fin a.pairs // e ∉ Set.range treeLine} → ReferenceSamplingPlane) → ℂ)
    (h : ∀ k, F k =
      (∏ i, ((|T.toLinearEquiv.toLinearMap.det| : ℝ) : ℂ) ^ ((a.degree i + 2) / 2 - 1)) *
        F' (fun e => T (k e))) :
    (∫ k, F k) = ((|T.toLinearEquiv.toLinearMap.det| : ℝ) : ℂ) ^ (a.external / 2 - 1) *
      (∫ k, F' k) := by
  let R := |T.toLinearEquiv.toLinearMap.det|
  let L := {e : Fin a.pairs // e ∉ Set.range treeLine}
  have hroot : Fintype.card {v : Fin r // v ≠ root} = r - 1 := by
    rw [Fintype.card_subtype_compl (· = root), Fintype.card_fin, Fintype.card_subtype_eq]
  have hL : Fintype.card L = a.pairs - (r - 1) := by
    dsimp only [L]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_range, hroot]
  have htree : r - 1 ≤ a.pairs := by
    simpa only [hroot, Fintype.card_fin] using Fintype.card_le_of_embedding treeLine
  have he : 2 ≤ a.external := a.nonconstant
  have hk : (∑ i, ((a.degree i + 2) / 2 - 1)) =
      Fintype.card L + (a.external / 2 - 1) := by
    rw [referenceDatum_halfDegrees a, hL]
    have hr := a.arity_pos
    omega
  have hR : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr
    (LinearEquiv.coe_det T.toLinearEquiv ▸ (LinearEquiv.det T.toLinearEquiv).ne_zero))
  simp_rw [h]
  rw [integral_const_mul, referenceLoopIntegral_comp_equiv T F', Finset.prod_pow_eq_pow_sum, hk]
  rw [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
  change ((R : ℂ) ^ (Fintype.card L + (a.external / 2 - 1))) *
    ((R : ℂ)⁻¹ ^ Fintype.card L * ∫ k, F' k) = _
  rw [pow_add, inv_pow]
  calc
    _ = ((R : ℂ) ^ Fintype.card L * ((R : ℂ) ^ Fintype.card L)⁻¹) *
        ((R : ℂ) ^ (a.external / 2 - 1) * ∫ k, F' k) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hR), one_mul]

/-- Statement (eq. (5.17) [`eq:reference-constant-history`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
The zero member of the actual physical moving family provides the S2
bound. The determinant identity is used on one common interval in
the rescaled coupling `u`, before quantifying over scales. The
determinant reserve then gives the physical radius `ε * Δmin` and
the physical constant `C / Δmin`. -/
theorem criticalMovingReferenceBeta_uniform_of_S2_and_smallCouplingScaling
    (S2 : TiltedIsing.Impl.RG.S2) (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y))
    (η : ℝ) (hη : 0 < η)
    (hscale :
      let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
        simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
      let Δ := fun y => |(D y).A.toLinearEquiv.toLinearMap.det|
      ∀ y u, |u| ≤ η → ∀ j,
        normalizedPureReferenceBeta (D y) (fun _ => Δ y * u) j =
          Δ y * (normalizedPureReferenceBeta (D y₀) (fun _ => Δ y₀ * u) j / Δ y₀)) :
    let Δmin := criticalMovingReferenceDetMin F.source
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ y t, |t| ≤ ε * Δmin → ∀ j,
        |normalizedPureReferenceBeta (D y) (fun _ => t) j| ≤
          (C / Δmin) * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
  let Δmin := criticalMovingReferenceDetMin F.source
  let Δ := fun y => |(D y).A.toLinearEquiv.toLinearMap.det|
  let B := fun y t j => normalizedPureReferenceBeta (D y) (fun _ => t) j
  let B₀ := fun u j => B y₀ (Δ y₀ * u) j / Δ y₀
  let decay := fun j : ℕ => (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)
  have hmin : 0 < Δmin := criticalMovingReferenceDetMin_pos F.source
  have hΔ (y) : Δmin ≤ Δ y := criticalMovingReferenceDetMin_le_of_physicalChart F y (D y) (hchart y)
  have hp (y) : 0 < Δ y := hmin.trans_le (hΔ y)
  obtain ⟨ε₀, C₀, hε₀, hC₀, hflat⟩ := s2At_of_S2 S2 w F hsource y₀ (D y₀) (hchart y₀)
  let ε := min η (ε₀ / Δ y₀)
  let C := C₀ * Δ y₀
  have hε : 0 < ε := lt_min hη (div_pos hε₀ (hp y₀))
  have hC : 0 < C := mul_pos hC₀ (hp y₀)
  have hbase (u : ℝ) (hu : |u| ≤ ε) (j : ℕ) :
      |B₀ u j| ≤ C * |u| ^ 2 * decay j := by
    have htu : |Δ y₀ * u| ≤ ε₀ := by
      rw [abs_mul, abs_of_pos (hp y₀), mul_comm]
      exact (le_div_iff₀ (hp y₀)).mp (hu.trans (min_le_right _ _))
    change |B y₀ (Δ y₀ * u) j / Δ y₀| ≤ C * |u| ^ 2 * decay j
    rw [abs_div, abs_of_pos (hp y₀)]
    have hb := hflat (Δ y₀ * u) htu j
    change |B y₀ (Δ y₀ * u) j| ≤ C₀ * |Δ y₀ * u| ^ 2 * decay j at hb
    rw [abs_mul, abs_of_pos (hp y₀)] at hb
    apply (div_le_iff₀ (hp y₀)).mpr
    exact hb.trans_eq (by dsimp only [C]; ring)
  let Bscale := fun y t j => Δ y * B₀ (t / Δ y) j
  have hbound := criticalMovingReferenceBeta_uniform_of_determinant_scaling
    Set.univ Δ Δmin ε C hmin hC.le (fun y _ => hΔ y)
    Bscale B₀ decay (fun _ => by dsimp [decay]; positivity) (fun _ _ _ _ => rfl) hbase
  refine ⟨ε, C, hε, hC, ?_⟩
  intro y t ht j
  let u := t / Δ y
  have hu : |u| ≤ η := by
    change |t / Δ y| ≤ η
    rw [abs_div, abs_of_pos (hp y)]
    apply (div_le_iff₀ (hp y)).mpr
    exact ht.trans (mul_le_mul (min_le_left _ _) (hΔ y) hmin.le hη.le)
  have ht' : Δ y * u = t := by
    change Δ y * (t / Δ y) = t
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hp y).ne']
  have hs : B y t j = Bscale y t j := by
    have hs : B y (Δ y * u) j = Δ y * B₀ u j := hscale y u hu j
    rw [ht'] at hs
    exact hs
  change |B y t j| ≤ _
  rw [hs]
  exact hbound y (Set.mem_univ y) t ht j

end TiltedIsing.Impl.RG
