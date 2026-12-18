-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSingletonSplit
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSectors
import TiltedIsing.Impl.RG.TruncatedExpectationPhysical
import all TiltedIsing.Impl.RG.FirstTreesActualChoices
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSelections
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledSingleton
import all TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # Zero covariance and the carry of a sampled marked word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledCumulant_zero_of_fastPair {q k : ℕ} (hq : 0 < q)
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + k))
    (heven : ∀ i, Even (a.words i).length) :
    renormalizedVertexCumulant a (0 : Matrix (Fin q) (Fin q) ℂ) = 0 := by
  let hNonempty : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [renormalizedVertexCumulant,
    a.physical_cumulant id id (renormalizedExternalVectors k) _ heven]
  have hzero : ∀ (b w : Fin q → Fin 1),
      gaussianReplicaConnectedMoment b w (0 : Matrix (Fin q) (Fin q) ℂ) = 0 := by
    intro b w
    unfold gaussianReplicaConnectedMoment
    apply Finset.sum_eq_zero
    intro P _
    have hP : gaussianReplicaMatrix P b w 0 = 0 := by
      ext i j
      simp [gaussianReplicaMatrix]
    simp [hP]
  simp [show (0 : Matrix (Fin q) (Fin q) ℂ).submatrix id id = 0 from rfl, hzero]

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. With zero covariance a retained choice keeps
its signed coefficient exactly when it retains all fields. A proper
retained subset needs a fast pair to have any nonzero coefficient. -/
private theorem sampledSingletonRow_zero_eq_fullRetention
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (i : FiniteVolumeBBFSiteWordIndex Γ n)
    (a : Σ u : Fin 1 → FiniteVolumeBBFSiteWordIndex Γ d,
      (j : Fin 1) → Finset (Fin ((u j).1.val + 2))) :
    let read (A : Matrix (Fin m) (Fin m) ℂ) :=
      (witnessEndpointSampledRetainedRow Γ A b w (n := n) c mark 0 t a).elim 0
        (fun (j, z) => if j = i then z else 0)
    read 0 = if a.2 0 = Finset.univ then read C else 0 := by
  intro read
  let f (i : Fin 1) := (a.1 i).1.val + 2
  let slot := jetKernelOneStepInputEnum f
  let coord k := finiteVolumeBBFSiteWordCoordinates Γ _ (a.1 (slot.symm k).1).2 (slot.symm k).2
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let keep := (Finset.univ.sigma a.2).map slot.toEmbedding
  let R := firstTreeChoiceRole (black ∘ coord) keepᶜ
  let k := firstTreeRoleCount R .external
  let q := firstTreeRoleCount R .fastBlack
  have hkeep : k = (a.2 0).card := by
    have h₁ : k = keep.card := by
      unfold k
      rw [firstTreeRoleCount, Fintype.card_subtype]
      congr 1
      ext u
      by_cases hu : u ∈ keep <;> cases hc : black (coord u) <;>
        simp [R, firstTreeChoiceRole, hu, hc]
    rw [h₁]
    simp only [keep, Finset.card_map, Finset.card_sigma, Fin.sum_univ_one]
  by_cases he : ∀ i, Even (f i)
  · by_cases hk : k = 0 ∨ 2 * n < k
    · have hnone (A : Matrix (Fin m) (Fin m) ℂ) :
          witnessEndpointSampledRetainedRow Γ A b w (n := n) c mark 0 t a = none := by
        unfold witnessEndpointSampledRetainedRow
        rw [dite_eq_left he, dite_eq_left hk]
      simp only [read, hnone, Option.elim_none, ite_self]
    by_cases hb : firstTreeRoleCount R .fastWhite = q
    · let σ := firstTreeBalancedRoleEnum R hb
      let fam := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
      let bv (j : Fin q) := b (coord (σ (Fin.castAdd k (Fin.castAdd q j))))
      let wv (j : Fin q) := w (coord (σ (Fin.castAdd k (Fin.natAdd q j))))
      have htotal : f 0 = q + q + k := by
        have hh := (Fintype.card_congr σ).symm
        simpa only [Fintype.card_fin, JetKernelOneStepInputSlots, Fintype.card_sigma,
          Fin.sum_univ_one] using hh
      have htwo : 2 ≤ k := by
        obtain ⟨l, hl⟩ := sampledRetainedExternal_even f R hb he
        change k = l + l at hl
        omega
      have hcap : k ≤ 2 * n := by omega
      let out (i : Fin k) := coord (σ (Fin.natAdd (q + q) i))
      let j := sampledRetainedSiteWordIndex Γ htwo hcap out
      let weight := ∏ l : Fin 1, if l = 0 then mark (a.1 l) else c (a.1 l)
      have hread (A : Matrix (Fin m) (Fin m) ℂ) :
          read A = if j = i then weight * renormalizedVertexCumulant fam (A.submatrix bv wv) * t ^ k
            else 0 := by
        unfold read
        rw [witnessEndpoint_sampledRetainedRow_eq_cumulant_of_balanced_fast Γ A b w c mark 0 t a
          (n := n) he hk hb htwo hcap]
        rfl
      by_cases ha : a.2 0 = Finset.univ
      · have hfull : k = f 0 := by
          rw [hkeep, ha, Finset.card_univ, Fintype.card_fin]
        have hz : q = 0 := by omega
        have hC : (0 : Matrix (Fin m) (Fin m) ℂ).submatrix bv wv = C.submatrix bv wv := by
          ext u v
          exact Fin.elim0 (Fin.cast hz u)
        rw [ite_eq_left ha, hread, hread, hC]
      · have hlt : k < f 0 := by
          rw [hkeep]
          simpa only [Finset.card_univ, Fintype.card_fin, f] using
            Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.subset_univ _) ha)
        have hpos : 0 < q := by omega
        have hfam (l : Fin 1) : Even (fam.words l).length := by
          simpa only [fam, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
            jetKernelOneStepInputWords, List.length_map, List.length_ofFn] using he l
        have hzero : (0 : Matrix (Fin m) (Fin m) ℂ).submatrix bv wv = 0 := rfl
        rw [ite_eq_right ha, hread, hzero, sampledCumulant_zero_of_fastPair hpos fam hfam]
        simp
    · have hnone (A : Matrix (Fin m) (Fin m) ℂ) :
          witnessEndpointSampledRetainedRow Γ A b w (n := n) c mark 0 t a = none := by
        unfold witnessEndpointSampledRetainedRow
        rw [dite_eq_left he, dite_eq_right hk, dite_eq_right hb]
      simp only [read, hnone, Option.elim_none, ite_self]
  · have hnone (A : Matrix (Fin m) (Fin m) ℂ) :
        witnessEndpointSampledRetainedRow Γ A b w (n := n) c mark 0 t a = none := by
      unfold witnessEndpointSampledRetainedRow
      rw [dite_eq_right he]
    simp only [read, hnone, Option.elim_none, ite_self]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The full signed singleton coefficients are the
zero-covariance carry plus the same-vertex contraction coefficients.
All three coefficients use exactly the same site indexing and field
normalization. -/
theorem witnessEndpoint_sampledSingletonCoefficients_eq_zeroCovariance_add_contraction
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (i : FiniteVolumeBBFSiteWordIndex Γ n) :
    witnessEndpointSampledRetainedCoefficients Γ C b w (r := 0) c mark t i =
      witnessEndpointSampledRetainedCoefficients Γ (0 : Matrix (Fin m) (Fin m) ℂ)
        b w (r := 0) c mark t i +
      witnessEndpointSampledSingletonContraction Γ C b w c mark t i := by
  refine (witnessEndpoint_sampledSingletonCoefficients_split Γ C b w c mark t i).trans ?_
  apply congrArg (· + witnessEndpointSampledSingletonContraction Γ C b w c mark t i)
  symm
  let Row := Σ u : Fin 1 → FiniteVolumeBBFSiteWordIndex Γ d,
    (j : Fin 1) → Finset (Fin ((u j).1.val + 2))
  let read (A : Matrix (Fin m) (Fin m) ℂ) (r : Fin 1) (a : Row) :=
    (witnessEndpointSampledRetainedRow Γ A b w (n := n) c mark r t a).elim 0
      (fun (j, z) => if j = i then z else 0)
  change ((1 : ℕ).factorial : ℂ)⁻¹ * (∑ r : Fin 1, ∑ a, read 0 r a) =
    ∑ a : Row, if a.2 0 = Finset.univ then read C 0 a else 0
  rw [Fin.sum_univ_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  exact Finset.sum_congr rfl fun a _ =>
    sampledSingletonRow_zero_eq_fullRetention Γ C b w c mark t i a

private theorem sampledZeroCovarianceSingleton {m d : ℕ}
    (F : Fin 1 → GaussianExternalAlgebra m d) :
    gaussianCovarianceJointCumulant (0 : Matrix (Fin m) (Fin m) ℂ) F =
      ExteriorAlgebra.map (LinearMap.snd ℂ (GeneratorSpace m) (GeneratorSpace d)) (F 0) := by
  rw [gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
    externalCovarianceFunctional_doubled, sampledSingleton_zeroCovariance]

set_option backward.isDefEq.respectTransparency false in
private theorem sampledZeroCovarianceWordPolynomial
    {X : Type*} {m d : ℕ} (words : Fin 1 → List X)
    (heven : ∀ i, Even (words i).length)
    (black : X → Bool) (b w : X → Fin m) (v : X → GeneratorSpace d) :
    let L := firstTreeInputSlotLabel words
    finiteVolumeBBFWordPolynomial (0 : Matrix (Fin m) (Fin m) ℂ)
      (r := 0) (firstTreeInputWordFamily words) (black ∘ L) (b ∘ L) (w ∘ L) (v ∘ L) =
      ((words 0).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod := by
  intro L
  let P := LinearMap.snd ℂ (GeneratorSpace m) (GeneratorSpace d)
  let V (x : X) : GeneratorSpace m × GeneratorSpace d :=
    (if black x then blackVector (b x) else whiteVector (w x), v x)
  have hv (x : X) : P (V x) = v x := rfl
  have heven' (i : Fin 1) : Even ((firstTreeInputWordFamily words).words i).length := by
    simpa only [firstTreeInputWordFamily, firstTreeInputSlotWord, List.length_ofFn] using heven i
  let fast := firstTreeOriginalFastVectors (d := d) (black ∘ L) (b ∘ L) (w ∘ L)
  let delayed := fast + (fun i => (0, (v ∘ L) i))
  let family := firstTreeInputWordFamily words
  let F := family.insertion delayed
  have hdelayed : delayed = V ∘ L := by
    funext i
    simp only [delayed, fast, Pi.add_apply, firstTreeOriginalFastVectors, Prod.mk_add_mk,
      Function.comp_apply, add_zero, zero_add, V]
  have hF : F 0 = ((words 0).map (fun l => ExteriorAlgebra.ι ℂ (V l))).prod :=
    (congrArg (fun u => family.insertion u 0) hdelayed).trans
      (firstTreeInputWordFamily_insertion words V 0)
  have hEval :
      ExteriorAlgebra.map P ((words 0).map (fun l => ExteriorAlgebra.ι ℂ (V l))).prod =
        ((words 0).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod := by
    simp only [map_list_prod, List.map_map, Function.comp_def, ExteriorAlgebra.map_apply_ι, hv]
  calc
    _ = gaussianCovarianceJointCumulant (0 : Matrix (Fin m) (Fin m) ℂ) F :=
      finiteVolumeBBFWordPolynomial_eq_cumulant (0 : Matrix (Fin m) (Fin m) ℂ)
        family heven' (black ∘ L) (b ∘ L) (w ∘ L) (v ∘ L)
    _ = ExteriorAlgebra.map P (F 0) := sampledZeroCovarianceSingleton F
    _ = _ := (congrArg (ExteriorAlgebra.map P) hF).trans hEval

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The signed zero-covariance singleton evaluates
to rescaling the original ordered site words. It can therefore be
replaced by the same-word carry when iterating the sampled recurrence.
The equality holds before outgoing active restriction. -/
theorem witnessEndpoint_sampledSingletonCarry_eval_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d : ℕ}
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace d)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ i, ¬ Even (i.1.val + 2) → c i = 0)
    (hm : ∀ i, ¬ Even (i.1.val + 2) → mark i = 0) (t : ℂ) :
    let word := finiteVolumeBBFSiteWord (Γ := Γ) (d := d)
    let node (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      ((word i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod
    (∑ i, witnessEndpointSampledRetainedCoefficients Γ (0 : Matrix (Fin m) (Fin m) ℂ)
      b w (r := 0) c mark t i • node i) = ∑ i, (t ^ (i.1.val + 2) * mark i) • node i := by
  intro word node
  let I := FiniteVolumeBBFSiteWordIndex Γ d
  let C : Matrix (Fin m) (Fin m) ℂ := 0
  let v' (l : JetLeg × Q[Γ]) := t • v l
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let W (u : Fin 1 → I) :=
    let words := word ∘ u
    let L := firstTreeInputSlotLabel words
    finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words)
      (black ∘ L) (b ∘ L) (w ∘ L) (v' ∘ L)
  let term (root : Fin 1) := witnessEndpointSampledRetainedTerm Γ C b w v' c mark root
  have hcoeff := witnessEndpoint_sampledRetainedOrder_eq_coefficients Γ C b w v c mark hc hm
    (r := 0) t
  change ((1 : ℕ).factorial : ℂ)⁻¹ • (∑ root : Fin 1, ∑ a, term root a) =
    (∑ i, witnessEndpointSampledRetainedCoefficients Γ C b w (r := 0) c mark t i • node i) at hcoeff
  rw [Fin.sum_univ_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at hcoeff
  have hterms := sampledRetainedWord_sum_siteSelections Γ C b w v' c mark hc hm (r := 0) 0
  change (∑ u : Fin 1 → I, (∏ l : Fin 1, if l = 0 then mark (u l) else c (u l)) •
    (W u - grassmannScalarPart d (W u) • 1)) = (∑ a, term 0 a) at hterms
  simp only [Fin.prod_univ_one, ite_true] at hterms
  refine (hterms.trans hcoeff).symm.trans ?_
  rw [← (Equiv.funUnique (Fin 1) I).sum_comp
    (fun i : I => (t ^ (i.1.val + 2) * mark i) • node i)]
  apply Finset.sum_congr rfl
  intro u _
  change mark (u 0) • (W u - grassmannScalarPart d (W u) • 1) =
    (t ^ ((u 0).1.val + 2) * mark (u 0)) • node (u 0)
  by_cases he : Even ((u 0).1.val + 2)
  · have hW : W u = ((word (u 0)).map (fun l => ExteriorAlgebra.ι ℂ (v' l))).prod :=
      sampledZeroCovarianceWordPolynomial (word ∘ u) (fun i => by
        rw [Fin.fin_one_eq_zero i]
        simpa only [Function.comp_apply, word, finiteVolumeBBFSiteWord, ite_eq_left he,
          List.length_ofFn] using he) black b w v'
    let l := (u 0).1.val + 2
    let y := finiteVolumeBBFSiteWordCoordinates Γ (u 0).1 (u 0).2
    have hword : word (u 0) = List.ofFn y := ite_eq_left he
    have hnode : node (u 0) = ExteriorAlgebra.ιMulti ℂ l (v ∘ y) := by
      simp only [node, hword, ExteriorAlgebra.ιMulti_apply, List.map_ofFn, Function.comp_def]
      rfl
    have hwedge : W u = t ^ l • node (u 0) := by
      rw [hW, hnode]
      have hv' : ((word (u 0)).map (fun x => ExteriorAlgebra.ι ℂ (v' x))).prod =
          ExteriorAlgebra.ιMulti ℂ l (fun i => t • v (y i)) := by
        simp only [hword, v', ExteriorAlgebra.ιMulti_apply, List.map_ofFn, Function.comp_def]
        rfl
      rw [hv']
      let G := (ExteriorAlgebra.ιMulti ℂ l (M := GeneratorSpace d)).toMultilinearMap
      change G (fun i => t • v (y i)) = t ^ l • G (v ∘ y)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Function.comp_apply]
        using G.map_smul_univ (fun _ => t) (v ∘ y)
    have hscalar : grassmannScalarPart d (node (u 0)) = 0 := by
      rw [grassmannScalarPart_eq_algebraMapInv, hnode, ExteriorAlgebra.ιMulti_apply]
      change (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
        (List.ofFn fun i : Fin l => ExteriorAlgebra.ι ℂ ((v ∘ y) i)).prod = 0
      rw [map_list_prod]
      simp only [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv,
        ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const, List.prod_replicate]
      exact zero_pow (by dsimp [l]; omega)
    rw [hwedge, map_smul, hscalar, smul_zero, zero_smul, sub_zero, smul_smul]
    exact congrArg (fun z : ℂ => z • node (u 0)) (mul_comm (mark (u 0)) (t ^ l))

  · simp only [hm _ he, zero_smul, mul_zero]

end TiltedIsing.Impl.Transfer
