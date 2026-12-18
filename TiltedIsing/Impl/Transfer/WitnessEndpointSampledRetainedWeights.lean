-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSelections
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import TiltedIsing.Impl.RG.FirstTreesPatchCovariance
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Rescaling the outgoing site words of the actual marked chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledRetainedWedge_smul {n d : ℕ} (t : ℂ)
    (v : Fin n → GeneratorSpace d) :
    ExteriorAlgebra.ιMulti ℂ n (fun i => t • v i) =
      t ^ n • ExteriorAlgebra.ιMulti ℂ n v := by
  let m := (ExteriorAlgebra.ιMulti ℂ n (M := GeneratorSpace d)).toMultilinearMap
  change m (fun i => t • v i) = t ^ n • m v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using m.map_smul_univ (fun _ => t) v

/-- In an actual sampled retained term the field rescaling can be moved
into the scalar row coefficient as `t ^ n` for outgoing degree `n`.
Choices above the Fourier exterior degree vanish before the active-mode
projection. This keeps the surviving spatial labels available for the
anchored norm (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedTerm_eq_rescaledSiteWedge
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace n)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1)) (t : ℂ)
    (a : Σ u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((u i).1.val + 2))) :
    let f i := (a.1 i).1.val + 2
    let slot := jetKernelOneStepInputEnum f
    let y i := finiteVolumeBBFSiteWordCoordinates Γ _ (a.1 i).2
    let coord k := y (slot.symm k).1 (slot.symm k).2
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let role := firstTreeChoiceRole (black ∘ coord)
      ((Finset.univ.sigma a.2).map slot.toEmbedding)ᶜ
    let k := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l) c mark root a =
      if k = 0 ∨ 2 * n < k then 0
      else if hb : firstTreeRoleCount role .fastWhite = q then
        let σ := firstTreeBalancedRoleEnum role hb
        let b' (i : Fin q) := b (coord (σ (Fin.castAdd k (Fin.castAdd q i))))
        let w' (i : Fin q) := w (coord (σ (Fin.castAdd k (Fin.natAdd q i))))
        let out (i : Fin k) := coord (σ (Fin.natAdd (q + q) i))
        let forest := gaussianMarkedTreeCoefficient
          (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ) id id
          (renormalizedExternalVectors k) (C.submatrix b' w') (renormalizedExternalMonomial k)
        ((∏ i, if i = root then mark (a.1 i) else c (a.1 i)) * forest * t ^ k) •
          ExteriorAlgebra.ιMulti ℂ k (v ∘ out)
      else 0 := by
  intro f slot y coord black role k q
  change (if k = 0 then 0 else (∏ i, if i = root then mark (a.1 i) else c (a.1 i)) •
    if hb : firstTreeRoleCount role .fastWhite = q then
      finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f) role hb
        (b ∘ coord) (w ∘ coord) ((fun l => t • v l) ∘ coord)
    else 0) = _
  by_cases hzero : k = 0
  · simp only [hzero, true_or, ite_true]
  by_cases hbal : firstTreeRoleCount role .fastWhite = q
  · simp only [hzero, false_or, ite_false, dite_eq_left hbal]
    have hfactor (x : Fin k → GeneratorSpace n) :
        ExteriorAlgebra.ιMulti ℂ k (fun i => t • x i) = t ^ k •
          ExteriorAlgebra.ιMulti ℂ k x := sampledRetainedWedge_smul t x
    dsimp only [finiteVolumeBBFChoicePolynomial, Function.comp_apply]
    rw [hfactor]
    by_cases hlarge : 2 * n < k
    · rw [ite_eq_left hlarge, retainedWedge_eq_zero_of_dimension_lt hlarge, smul_zero,
        smul_zero, smul_zero]
    · rw [ite_eq_right hlarge, smul_smul, smul_smul]
      rfl
  · simp only [hzero, false_or, dite_eq_right hbal, smul_zero, ite_self]

/-- Balanced fast contractions remove an even number of slots. -/
theorem sampledRetainedExternal_even {r : ℕ} (f : Fin r → ℕ)
    (role : Fin (Fintype.card (JetKernelOneStepInputSlots f)) → FirstTreeFieldRole)
    (hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (he : ∀ i, Even (f i)) :
    Even (firstTreeRoleCount role .external) := by
  have hc := Fintype.card_congr (firstTreeBalancedRoleEnum role hb)
  simp only [Fintype.card_fin] at hc
  have hslots : Fintype.card (JetKernelOneStepInputSlots f) = ∑ i, f i := by
    simp only [JetKernelOneStepInputSlots, Fintype.card_sigma, Fintype.card_fin]
  have hcount := hc.trans hslots
  choose a ha using he
  have htotal : (∑ i, f i) = (∑ i, a i) + ∑ i, a i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => ha i
  rw [htotal] at hcount
  exact ⟨(∑ i, a i) - firstTreeRoleCount role .fastBlack, by omega⟩

/-- Encode a nonempty external word using the first surviving site as origin. -/
@[expose] noncomputable def sampledRetainedSiteWordIndex
    (Γ : AddSubgroup (ℤ × ℤ)) {k n : ℕ} (h₂ : 2 ≤ k) (hn : k ≤ 2 * n)
    (out : Fin k → JetLeg × Q[Γ]) : FiniteVolumeBBFSiteWordIndex Γ n :=
  let l : Fin (2 * n) := ⟨k - 2, by omega⟩
  have hl : l.val + 2 = k := by dsimp only [l]; omega
  ⟨l, (finiteVolumeBBFSiteWordCoordinates Γ l).symm (out ∘ Fin.cast hl)⟩

private theorem sampledSiteWedge_index
    (Γ : AddSubgroup (ℤ × ℤ)) {k n : ℕ} (h₂ : 2 ≤ k) (hn : k ≤ 2 * n)
    (he : Even k) (out : Fin k → JetLeg × Q[Γ])
    (v : JetLeg × Q[Γ] → GeneratorSpace n) :
    ExteriorAlgebra.ιMulti ℂ k (v ∘ out) =
      ((finiteVolumeBBFSiteWord (sampledRetainedSiteWordIndex Γ h₂ hn out)).map
        (fun l => ExteriorAlgebra.ι ℂ (v l))).prod := by
  let l : Fin (2 * n) := ⟨k - 2, by omega⟩
  have hl : l.val + 2 = k := by dsimp only [l]; omega
  let i : FiniteVolumeBBFSiteWordIndex Γ n := sampledRetainedSiteWordIndex Γ h₂ hn out
  change ExteriorAlgebra.ιMulti ℂ k (v ∘ out) =
    ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod
  have hword : finiteVolumeBBFSiteWord i = List.ofFn out := by
    change (if Even (l.val + 2) then List.ofFn
      (finiteVolumeBBFSiteWordCoordinates Γ l
        ((finiteVolumeBBFSiteWordCoordinates Γ l).symm (out ∘ Fin.cast hl))) else []) = _
    rw [ite_eq_left (hl.symm ▸ he), Equiv.apply_symm_apply]
    exact (List.ofFn_congr hl.symm out).symm
  rw [hword, ExteriorAlgebra.ιMulti_apply, List.map_ofFn]
  rfl

private theorem sampledSiteWedge_encode
    (Γ : AddSubgroup (ℤ × ℤ)) {k n : ℕ} (h₂ : 2 ≤ k) (hn : k ≤ 2 * n)
    (he : Even k) (out : Fin k → JetLeg × Q[Γ])
    (v : JetLeg × Q[Γ] → GeneratorSpace n) :
    ∃ i : FiniteVolumeBBFSiteWordIndex Γ n, i.1.val + 2 = k ∧
      ExteriorAlgebra.ιMulti ℂ k (v ∘ out) =
        ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod :=
  ⟨sampledRetainedSiteWordIndex Γ h₂ hn out, by
    simp only [sampledRetainedSiteWordIndex]
    omega, sampledSiteWedge_index Γ h₂ hn he out v⟩

/-- Every nonzero signed selection in the actual marked shell produces
one word on the next shell's site-word carrier. The retained labels and
degree are those of the original signed contraction. Odd input sectors
have zero weight, and even input sectors lose equal numbers of fast
black and white occurrences (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedTerm_exists_siteWord
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace n)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ i, ¬ Even (i.1.val + 2) → c i = 0)
    (hm : ∀ i, ¬ Even (i.1.val + 2) → mark i = 0)
    (root : Fin (r + 1)) (t : ℂ)
    (a : Σ u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((u i).1.val + 2))) :
    let term := witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l) c mark root a
    term = 0 ∨ ∃ (i : FiniteVolumeBBFSiteWordIndex Γ n) (c' : ℂ), Even (i.1.val + 2) ∧
      term = c' • ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod := by
  intro term
  let f (i : Fin (r + 1)) := (a.1 i).1.val + 2
  let slot := jetKernelOneStepInputEnum f
  let coord k := finiteVolumeBBFSiteWordCoordinates Γ _ (a.1 (slot.symm k).1).2 (slot.symm k).2
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let role := firstTreeChoiceRole (black ∘ coord)
    ((Finset.univ.sigma a.2).map slot.toEmbedding)ᶜ
  let k := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  let weight := ∏ i, if i = root then mark (a.1 i) else c (a.1 i)
  by_cases he : ∀ i, Even (f i)
  · have h := witnessEndpoint_sampledRetainedTerm_eq_rescaledSiteWedge Γ C b w v c mark root t a
    by_cases hk : k = 0 ∨ 2 * n < k
    · exact Or.inl (h.trans (ite_eq_left hk))
    by_cases hb : firstTreeRoleCount role .fastWhite = q
    · let σ := firstTreeBalancedRoleEnum role hb
      let out (i : Fin k) := coord (σ (Fin.natAdd (q + q) i))
      have heven : Even k := sampledRetainedExternal_even f role hb he
      have ht : 2 ≤ k := by
        obtain ⟨l, hl⟩ := heven
        omega
      obtain ⟨i, hi, hout⟩ := sampledSiteWedge_encode Γ ht (by omega) heven out v
      let b' (l : Fin q) := b (coord (σ (Fin.castAdd k (Fin.castAdd q l))))
      let w' (l : Fin q) := w (coord (σ (Fin.castAdd k (Fin.natAdd q l))))
      let forest := gaussianMarkedTreeCoefficient
        (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ) id id
        (renormalizedExternalVectors k) (C.submatrix b' w') (renormalizedExternalMonomial k)
      refine Or.inr ⟨i, weight * forest * t ^ k, hi.symm ▸ heven, ?_⟩
      rw [← hout]
      exact h.trans (by rw [ite_eq_right hk, dite_eq_left hb])
    · exact Or.inl (h.trans (by rw [ite_eq_right hk, dite_eq_right hb]))
  · push Not at he
    obtain ⟨i, hi⟩ := he
    have hz : weight = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
      split
      · exact hm (a.1 i) hi
      · exact hc (a.1 i) hi)
    apply Or.inl
    unfold term witnessEndpointSampledRetainedTerm
    by_cases hk : k = 0
    · exact ite_eq_left hk
    · rw [ite_eq_right hk]
      change weight • _ = 0
      rw [hz, zero_smul]

/-- An entire centered order has an even site-row representative on the
outgoing carrier. The factorial is common to all retained choices, and
the outgoing active projection may be applied after the regrouping
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedOrder_exists_siteRows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace n)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ i, ¬ Even (i.1.val + 2) → c i = 0)
    (hm : ∀ i, ¬ Even (i.1.val + 2) → mark i = 0) (t : ℂ) :
    let word (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
      ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod
    ∃ coeff : FiniteVolumeBBFSiteWordIndex Γ n → ℂ,
      (∀ i, ¬ Even (i.1.val + 2) → coeff i = 0) ∧
      ((r + 1).factorial : ℂ)⁻¹ •
        (∑ root : Fin (r + 1), ∑ a,
          witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l) c mark root a) =
        ∑ i, coeff i • word i := by
  intro word
  let I := {i : FiniteVolumeBBFSiteWordIndex Γ n // Even (i.1.val + 2)}
  let B (i : I) := word i.val
  let S := Submodule.span ℂ (Set.range B)
  let Z := ((r + 1).factorial : ℂ)⁻¹ •
    (∑ root : Fin (r + 1), ∑ a,
      witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l) c mark root a)
  have hz : Z ∈ S := by
    apply S.smul_mem
    refine S.sum_mem fun root _ => S.sum_mem fun a _ => ?_
    rcases witnessEndpoint_sampledRetainedTerm_exists_siteWord Γ C b w v c mark hc hm root t a with
      hzero | ⟨i, z, hi, heq⟩
    · rw [hzero]
      exact S.zero_mem
    · rw [heq]
      exact S.smul_mem z (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz
  let coeff (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
    if hi : Even (i.1.val + 2) then f ⟨i, hi⟩ else 0
  have hzero (i : FiniteVolumeBBFSiteWordIndex Γ n) (hi : ¬ Even (i.1.val + 2)) :
      coeff i = 0 := dite_eq_right hi
  refine ⟨coeff, hzero, hf.symm.trans ?_⟩
  let U := (Finset.univ : Finset (FiniteVolumeBBFSiteWordIndex Γ n)).filter
    (fun i => Even (i.1.val + 2))
  have hU : ∀ i, i ∈ U ↔ Even (i.1.val + 2) := fun i => by simp [U]
  have heq : (∑ i : I, f i • B i) = ∑ i ∈ U, coeff i • word i := by
    calc
      _ = ∑ i : I, coeff i.val • word i.val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases i with ⟨i, hi⟩
        simp only [B, coeff, dite_eq_left hi]
      _ = _ := (Finset.sum_subtype U hU (fun i => coeff i • word i)).symm
  rw [heq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Even (i.1.val + 2)
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, hzero i hi, zero_smul]

/-- The ordered output row and signed coefficient of a sampled retained choice.
The output origin is its first surviving occurrence. Scalar, odd-input,
unbalanced-fast, and exterior-degree overflow choices have no outgoing row
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] noncomputable def witnessEndpointSampledRetainedRow
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1)) (t : ℂ)
    (a : Σ u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((u i).1.val + 2))) :
    Option (FiniteVolumeBBFSiteWordIndex Γ n × ℂ) :=
  let f i := (a.1 i).1.val + 2
  let slot := jetKernelOneStepInputEnum f
  let coord k := finiteVolumeBBFSiteWordCoordinates Γ _ (a.1 (slot.symm k).1).2 (slot.symm k).2
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let role := firstTreeChoiceRole (black ∘ coord)
    ((Finset.univ.sigma a.2).map slot.toEmbedding)ᶜ
  let k := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  if he : ∀ i, Even (f i) then
    if hk : k = 0 ∨ 2 * n < k then none
    else if hb : firstTreeRoleCount role .fastWhite = q then
      let σ := firstTreeBalancedRoleEnum role hb
      let b' (i : Fin q) := b (coord (σ (Fin.castAdd k (Fin.castAdd q i))))
      let w' (i : Fin q) := w (coord (σ (Fin.castAdd k (Fin.natAdd q i))))
      let out (i : Fin k) := coord (σ (Fin.natAdd (q + q) i))
      let forest := gaussianMarkedTreeCoefficient
        (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ) id id
        (renormalizedExternalVectors k) (C.submatrix b' w') (renormalizedExternalMonomial k)
      have hEven := sampledRetainedExternal_even f role hb he
      have htwo : 2 ≤ k := by obtain ⟨j, hj⟩ := hEven; omega
      some (sampledRetainedSiteWordIndex Γ htwo (by omega) out,
        (∏ i, if i = root then mark (a.1 i) else c (a.1 i)) * forest * t ^ k)
    else none
  else none

set_option backward.isDefEq.respectTransparency false in
/-- The explicit row evaluates to the signed retained selection, including
the zero branches of the centered and degree-truncated expansion. -/
theorem witnessEndpoint_sampledRetainedTerm_eq_row
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace n)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ i, ¬ Even (i.1.val + 2) → c i = 0)
    (hm : ∀ i, ¬ Even (i.1.val + 2) → mark i = 0)
    (root : Fin (r + 1)) (t : ℂ)
    (a : Σ u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((u i).1.val + 2))) :
    witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l) c mark root a =
      (witnessEndpointSampledRetainedRow Γ C b w (n := n) c mark root t a).elim 0
        (fun (i, z) => z •
          ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod) := by
  let f (i : Fin (r + 1)) := (a.1 i).1.val + 2
  let slot := jetKernelOneStepInputEnum f
  let coord k := finiteVolumeBBFSiteWordCoordinates Γ _ (a.1 (slot.symm k).1).2 (slot.symm k).2
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let role := firstTreeChoiceRole (black ∘ coord)
    ((Finset.univ.sigma a.2).map slot.toEmbedding)ᶜ
  let k := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  let weight := ∏ i, if i = root then mark (a.1 i) else c (a.1 i)
  have h := witnessEndpoint_sampledRetainedTerm_eq_rescaledSiteWedge Γ C b w v c mark root t a
  unfold witnessEndpointSampledRetainedRow
  by_cases he : ∀ i, Even (f i)
  · rw [dite_eq_left he]
    by_cases hk : k = 0 ∨ 2 * n < k
    · rw [dite_eq_left hk]
      exact h.trans (ite_eq_left hk)
    rw [dite_eq_right hk]
    by_cases hb : firstTreeRoleCount role .fastWhite = q
    · rw [dite_eq_left hb]
      let σ := firstTreeBalancedRoleEnum role hb
      let out (i : Fin k) := coord (σ (Fin.natAdd (q + q) i))
      have heven := sampledRetainedExternal_even f role hb he
      have htwo : 2 ≤ k := by obtain ⟨i, hi⟩ := heven; omega
      have hcap : k ≤ 2 * n := by omega
      let b' (j : Fin q) := b (coord (σ (Fin.castAdd k (Fin.castAdd q j))))
      let w' (j : Fin q) := w (coord (σ (Fin.castAdd k (Fin.natAdd q j))))
      let forest := gaussianMarkedTreeCoefficient
        (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ) id id
        (renormalizedExternalVectors k) (C.submatrix b' w') (renormalizedExternalMonomial k)
      have hterm : _ = (weight * forest * t ^ k) • ExteriorAlgebra.ιMulti ℂ k (v ∘ out) :=
        h.trans (by rw [ite_eq_right hk, dite_eq_left hb])
      exact hterm.trans (congrArg ((weight * forest * t ^ k) • ·)
        (sampledSiteWedge_index Γ htwo hcap heven out v))
    · rw [dite_eq_right hb]
      exact h.trans (by rw [ite_eq_right hk, dite_eq_right hb]; rfl)
  · rw [dite_eq_right he]
    push Not at he
    obtain ⟨i, hi⟩ := he
    have hz : weight = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
      split
      · exact hm (a.1 i) hi
      · exact hc (a.1 i) hi)
    unfold witnessEndpointSampledRetainedTerm
    by_cases hk : k = 0
    · exact ite_eq_left hk
    · rw [ite_eq_right hk]
      change weight • _ = 0
      rw [hz, zero_smul]

/-- Sum the signed sampled choices in each ordered output row, with the
common marked log factorial. -/
@[expose] noncomputable def witnessEndpointSampledRetainedCoefficients
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (i : FiniteVolumeBBFSiteWordIndex Γ n) : ℂ :=
  ((r + 1).factorial : ℂ)⁻¹ * ∑ root : Fin (r + 1), ∑ a,
    (witnessEndpointSampledRetainedRow Γ C b w (n := n) c mark root t a).elim 0
      (fun (j, z) => if j = i then z else 0)

private theorem sum_sampledOutput {I X : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid X] (row : Option (I × ℂ)) (eval : I → ℂ → X)
    (hzero : ∀ i, eval i 0 = 0) :
    (∑ i, eval i (row.elim 0 (fun (j, z) => if j = i then z else 0))) =
      row.elim 0 (fun (j, z) => eval j z) := by
  cases row with
  | none => simp [hzero]
  | some row =>
    obtain ⟨j, z⟩ := row
    simp only [Option.elim_some]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro i _ hij
      rw [ite_eq_right (Ne.symm hij), hzero]
    · simp

/-- The full centered retained order evaluates from the explicit signed row
sums. The Grassmann map to active modes can therefore act after regrouping. -/
theorem witnessEndpoint_sampledRetainedOrder_eq_coefficients
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace n)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ i, ¬ Even (i.1.val + 2) → c i = 0)
    (hm : ∀ i, ¬ Even (i.1.val + 2) → mark i = 0) (t : ℂ) :
    let word (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
      ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod
    ((r + 1).factorial : ℂ)⁻¹ • (∑ root : Fin (r + 1), ∑ a,
      witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l) c mark root a) =
      ∑ i, witnessEndpointSampledRetainedCoefficients Γ C b w (r := r) c mark t i • word i := by
  intro word
  let row := witnessEndpointSampledRetainedRow Γ C b w (r := r) (n := n) c mark
  let z root a i := (row root t a).elim (0 : ℂ) (fun (j, u) => if j = i then u else 0)
  let fac := ((r + 1).factorial : ℂ)⁻¹
  have h :
      (∑ root : Fin (r + 1), ∑ a, witnessEndpointSampledRetainedTerm Γ C b w
        (fun l => t • v l) c mark root a) = ∑ i, ∑ root, ∑ a, z root a i • word i := by
    calc
      _ = ∑ root, ∑ a, ∑ i, z root a i • word i := by
        refine Finset.sum_congr rfl fun root _ => Finset.sum_congr rfl fun a _ => ?_
        exact (witnessEndpoint_sampledRetainedTerm_eq_row Γ C b w v c mark hc hm root t a).trans
          (sum_sampledOutput (X := Algebra n) (row root t a)
            (fun i u => u • word i) (fun i => zero_smul _ _)).symm
      _ = ∑ root, ∑ i, ∑ a, z root a i • word i :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  refine (congrArg (fac • ·) h).trans ?_
  change fac • (∑ i, ∑ root, ∑ a, z root a i • word i) =
    ∑ i, (fac * ∑ root, ∑ a, z root a i) • word i
  simp only [Finset.sum_smul, mul_smul, Finset.smul_sum]

/-- Any nonnegative weight on the ordered outgoing word, including a
weight anchored at the source, can be charged to the original choices
before summing the signed fibres (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedCoefficients_weightedMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (W : FiniteVolumeBBFSiteWordIndex Γ n → ℝ) (hW : ∀ i, 0 ≤ W i) :
    (∑ i, W i * ‖witnessEndpointSampledRetainedCoefficients Γ C b w (r := r) c mark t i‖) ≤
      ‖((r + 1).factorial : ℂ)⁻¹‖ * ∑ root : Fin (r + 1), ∑ a,
        (witnessEndpointSampledRetainedRow Γ C b w (n := n) c mark root t a).elim 0
          (fun (j, z) => W j * ‖z‖) := by
  let row := witnessEndpointSampledRetainedRow Γ C b w (r := r) (n := n) c mark
  let z root a i := (row root t a).elim (0 : ℂ) (fun (j, u) => if j = i then u else 0)
  let fac := ((r + 1).factorial : ℂ)⁻¹
  have h (i : FiniteVolumeBBFSiteWordIndex Γ n) :
      W i * ‖fac * ∑ root, ∑ a, z root a i‖ ≤
        ‖fac‖ * ∑ root, ∑ a, W i * ‖z root a i‖ := by
    have htriangle : ‖∑ root, ∑ a, z root a i‖ ≤ ∑ root, ∑ a, ‖z root a i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    rw [norm_mul, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [Finset.mul_sum] using mul_le_mul_of_nonneg_left htriangle (hW i)
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply congrArg (‖fac‖ * ·)
  refine Finset.sum_congr rfl fun root _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    sum_sampledOutput (row root t a) (fun i u => W i * ‖u‖)
      (fun i => by rw [norm_zero, mul_zero])

set_option backward.isDefEq.respectTransparency false in
/-- The actual projected marked order, centered at its scalar term, is
the evaluation of the signed outgoing row coefficients. Incoming
representatives need only agree with the insertion on its active fields
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledMarkedOrder_centered_eq_coefficients_of_siteWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (c m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ u, ¬ Even (u.1.val + 2) → c u = 0)
    (hm : ∀ u, ¬ Even (u.1.val + 2) → m u = 0)
    (j : ℕ) (U Q : Algebra d) (hactive : active (j + 1) ⊆ active j)
    (hsupport : ∀ i, i ∉ active j →
      g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)) = 0) :
    let C k := Matrix.diagonal (fun i => g k (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let P := t j • finiteVolumeActiveModeProjection (active (j + 1))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀ Q₀
    let F := firstStepGaussianLinearGeneratorMap
      (fun i l => finiteVolumeBBFGridBlack Γ τ (site i) (grid l))
      (fun i l => finiteVolumeBBFGridWhite Γ τ (site i) (grid l))
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let v x := if black x then blackVector (idx x) else whiteVector (idx x)
    let word := finiteVolumeBBFSiteWord (Γ := Γ) (d := d)
    let node i := ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    U = ExteriorAlgebra.map F (∑ i, c i • node i) →
    Q = ExteriorAlgebra.map F (∑ i, m i • node i) →
    E j Q = E j (R j) →
    let Cq := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (site i) (site l)
    ∀ r : ℕ,
    let mark := deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
      (E j U + z • E j (R j)) (r + 1)) 0
    let node' (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      ((word i).map (fun x => ExteriorAlgebra.ι ℂ (F (v x)))).prod
    mark - grassmannScalarPart d mark • 1 =
      E (j + 1) (∑ i,
        witnessEndpointSampledRetainedCoefficients Γ Cq idx idx (r := r) c m (t j) i • node' i) := by
  intro C E P R F black idx v word node hU hQ hR Cq r mark node'
  let term root := witnessEndpointSampledRetainedTerm Γ Cq idx idx
    (((t j • LinearMap.id).comp F) ∘ v) c m (r := r) root
  have h := witnessEndpoint_sampledMarkedOrder_centered_eq_retainedSelections_of_siteWords
    Γ τ hτ g grid site active t correction Z₀ Q₀ c m hc hm j U Q hactive hsupport hU hQ hR r
  calc
    _ = E (j + 1) (((r + 1).factorial : ℂ)⁻¹ • ∑ root, ∑ a, term root a) := by
      refine h.trans (congrArg (fun X : Algebra d => E (j + 1)
        (((r + 1).factorial : ℂ)⁻¹ • X)) ?_)
      exact Finset.sum_congr rfl fun root _ =>
        (finiteVolumeBBF_sum_siteWordSelections Γ d (r + 1) (term root)).symm
    _ = _ := congrArg (E (j + 1)) (witnessEndpoint_sampledRetainedOrder_eq_coefficients
      Γ Cq idx idx (F ∘ v) c m hc hm (r := r) (t j))

/-- Colour charge of an ordered row, with black counted positively and white
negatively. The charge vanishes exactly at equal black and white degree. -/
@[expose] noncomputable def witnessEndpointSiteWordColourCharge
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (i : FiniteVolumeBBFSiteWordIndex Γ n) : ℤ :=
  ∑ j, if (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 j).1.1.val % 2 = 0
    then 1 else -1

private theorem sampledExternal_charge {N : ℕ} (black : Fin N → Bool) (S : Finset (Fin N))
    (h : firstTreeRoleCount (firstTreeChoiceRole black S) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole black S) .fastBlack) :
    let role := firstTreeChoiceRole black S
    let q := firstTreeRoleCount role .fastBlack
    let σ := firstTreeBalancedRoleEnum role h
    (∑ i : Fin (firstTreeRoleCount role .external),
      if black (σ (Fin.natAdd (q + q) i)) then (1 : ℤ) else -1) =
      ∑ i, if black i then (1 : ℤ) else -1 := by
  intro role q σ
  let f (i : Fin N) : ℤ := if black i then 1 else -1
  change (∑ i, f (σ (Fin.natAdd (q + q) i))) = ∑ i, f i
  have hb (i : Fin q) : f (σ (Fin.castAdd (firstTreeRoleCount role .external)
      (Fin.castAdd q i))) = 1 := by
    have hc := firstTreeBalancedRoleEnum_black role h i
    exact ite_eq_left (firstTreeChoiceRole_black_colour black S _ hc)
  have hw (i : Fin q) : f (σ (Fin.castAdd (firstTreeRoleCount role .external)
      (Fin.natAdd q i))) = -1 := by
    have hc := firstTreeBalancedRoleEnum_white role h i
    exact ite_eq_right (by
      rw [firstTreeChoiceRole_white_colour black S _ hc]
      decide)
  rw [← σ.sum_comp f]
  simp only [Fin.sum_univ_add]
  change (∑ i, f (σ (Fin.natAdd (q + q) i))) =
    ((∑ i : Fin q, f (σ (Fin.castAdd (firstTreeRoleCount role .external) (Fin.castAdd q i)))) +
      ∑ i : Fin q, f (σ (Fin.castAdd (firstTreeRoleCount role .external) (Fin.natAdd q i)))) +
      ∑ i, f (σ (Fin.natAdd (q + q) i))
  simp only [hb, hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem sampledRetainedSiteWordIndex_charge
    (Γ : AddSubgroup (ℤ × ℤ)) {n k : ℕ} (htwo : 2 ≤ k) (hcap : k ≤ 2 * n)
    (out : Fin k → JetLeg × Q[Γ]) :
    witnessEndpointSiteWordColourCharge Γ (sampledRetainedSiteWordIndex Γ htwo hcap out) =
      ∑ j, if (out j).1.1.val % 2 = 0 then (1 : ℤ) else -1 := by
  let l : Fin (2 * n) := ⟨k - 2, by omega⟩
  have hl : l.val + 2 = k := by dsimp only [l]; omega
  change (∑ j, if ((finiteVolumeBBFSiteWordCoordinates Γ l)
    ((finiteVolumeBBFSiteWordCoordinates Γ l).symm (out ∘ Fin.cast hl)) j).1.1.val % 2 = 0
      then (1 : ℤ) else -1) = _
  rw [Equiv.apply_symm_apply]
  simp only [Function.comp_apply]
  rw [show (∑ j, if (out (Fin.cast hl j)).1.1.val % 2 = 0 then (1 : ℤ) else -1) =
      ∑ j, if (out j).1.1.val % 2 = 0 then (1 : ℤ) else -1 from
    (finCongr hl).sum_comp (fun j : Fin k =>
      if (out j).1.1.val % 2 = 0 then (1 : ℤ) else -1)]

set_option backward.isDefEq.respectTransparency false in
/-- An outgoing row with a nonzero signed coefficient has equal colour
degree if the two input coefficient families are supported on rows of
equal colour degree. This is a statement on the spatial row itself
(Lemma 5.47 [`lem:one-insertion-rg`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedRow_colourCharge_eq_zero
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ i, c i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0)
    (hm : ∀ i, mark i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0)
    (root : Fin (r + 1)) (t : ℂ)
    (a : Σ u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((u i).1.val + 2)))
    (i : FiniteVolumeBBFSiteWordIndex Γ n) (z : ℂ)
    (hrow : witnessEndpointSampledRetainedRow Γ C b w c mark root t a = some (i, z))
    (hz : z ≠ 0) :
    witnessEndpointSiteWordColourCharge Γ i = 0 := by
  let f (i : Fin (r + 1)) := (a.1 i).1.val + 2
  let slot := jetKernelOneStepInputEnum f
  let y (j : Fin (r + 1)) := finiteVolumeBBFSiteWordCoordinates Γ _ (a.1 j).2
  let coord k := y (slot.symm k).1 (slot.symm k).2
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let role := firstTreeChoiceRole (black ∘ coord)
    ((Finset.univ.sigma a.2).map slot.toEmbedding)ᶜ
  let k := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  let weight := ∏ j, if j = root then mark (a.1 j) else c (a.1 j)
  dsimp only [witnessEndpointSampledRetainedRow] at hrow
  split at hrow
  case isFalse => contradiction
  rename_i he
  split at hrow
  case isTrue => contradiction
  rename_i hk
  have hk' : ¬ (k = 0 ∨ 2 * n < k) := hk
  split at hrow
  case isFalse => contradiction
  rename_i hb
  let σ := firstTreeBalancedRoleEnum role hb
  let out (j : Fin k) := coord (σ (Fin.natAdd (q + q) j))
  have hEven := sampledRetainedExternal_even f role hb he
  have htwo : 2 ≤ k := by obtain ⟨u, hu⟩ := hEven; omega
  have hcap : k ≤ 2 * n := by omega
  let b' (j : Fin q) := b (coord (σ (Fin.castAdd k (Fin.castAdd q j))))
  let w' (j : Fin q) := w (coord (σ (Fin.castAdd k (Fin.natAdd q j))))
  let forest := gaussianMarkedTreeCoefficient
    (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ) id id
    (renormalizedExternalVectors k) (C.submatrix b' w') (renormalizedExternalMonomial k)
  let i' : FiniteVolumeBBFSiteWordIndex Γ n :=
    sampledRetainedSiteWordIndex Γ htwo hcap out
  change some (i', weight * forest * t ^ k) = some (i, z) at hrow
  obtain ⟨hi, hz'⟩ := Prod.mk.inj (Option.some.inj hrow)
  have hweight : weight ≠ 0 := by
    intro hzero
    rw [← hz', hzero, zero_mul, zero_mul] at hz
    exact hz rfl
  have hinput (j : Fin (r + 1)) : witnessEndpointSiteWordColourCharge Γ (a.1 j) = 0 := by
    have h := Finset.prod_ne_zero_iff.mp hweight j (Finset.mem_univ _)
    by_cases hj : j = root
    · exact hm _ (by simpa only [ite_eq_left hj] using h)
    · exact hc _ (by simpa only [ite_eq_right hj] using h)
  have hcharge := sampledExternal_charge (black ∘ coord)
    ((Finset.univ.sigma a.2).map slot.toEmbedding)ᶜ hb
  rw [← hi, sampledRetainedSiteWordIndex_charge]
  simp only [Function.comp_apply, black, decide_eq_true_eq] at hcharge
  rw [show (∑ j, if (out j).1.1.val % 2 = 0 then (1 : ℤ) else -1) =
      ∑ j, if (coord j).1.1.val % 2 = 0 then (1 : ℤ) else -1 from hcharge]
  rw [← slot.sum_comp (fun j => if (coord j).1.1.val % 2 = 0 then (1 : ℤ) else -1),
    Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hslot (x : Fin (f j)) : coord (slot ⟨j, x⟩) = y j x := by
    dsimp only [coord]
    rw [slot.symm_apply_apply]
  simp only [hslot]
  exact hinput j

/-- After the signed fibre sums, colour balance still holds on the
spatial coefficients that are passed to the next shell. -/
theorem witnessEndpoint_sampledRetainedCoefficients_eq_zero_of_colourCharge
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ i, c i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0)
    (hm : ∀ i, mark i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0)
    (t : ℂ) (i : FiniteVolumeBBFSiteWordIndex Γ n)
    (hi : witnessEndpointSiteWordColourCharge Γ i ≠ 0) :
    witnessEndpointSampledRetainedCoefficients Γ C b w (r := r) c mark t i = 0 := by
  unfold witnessEndpointSampledRetainedCoefficients
  suffices h : (∑ root : Fin (r + 1), ∑ a,
    (witnessEndpointSampledRetainedRow Γ C b w c mark root t a).elim 0
      (fun (j, z) => if j = i then z else 0)) = 0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero fun root _ => Finset.sum_eq_zero fun a _ => ?_
  cases hrow : witnessEndpointSampledRetainedRow Γ C b w (n := n) c mark root t a with
  | none => rfl
  | some row =>
    obtain ⟨j, z⟩ := row
    by_cases hji : j = i
    · subst j
      have hz : z = 0 := by
        by_contra h
        exact hi (witnessEndpoint_sampledRetainedRow_colourCharge_eq_zero
          Γ C b w c mark hc hm root t a i z hrow h)
      change (if i = i then z else 0) = 0
      rw [ite_eq_left rfl, hz]
    · exact ite_eq_right hji

end TiltedIsing.Impl.Transfer
