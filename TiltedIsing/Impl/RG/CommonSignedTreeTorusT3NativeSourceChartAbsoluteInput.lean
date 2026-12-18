-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAbsoluteVacuum
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellIncomingWords
import Mathlib.Tactic

/-! # Absolute input words on the common finite shell index -/

public section

open Classical
namespace TiltedIsing.Impl.RG
open Grassmann Transfer

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Put a physical even word on the common site-word index. The inverse
coordinate table records the zeroth site as an origin and leaves every
ordered leg and every absolute site intact. -/
@[expose] noncomputable def finiteVolumeBBFAbsoluteWordEmbedding
    (Γ : AddSubgroup (ℤ × ℤ)) (d : ℕ) :
    HmsosSampledShellAbsoluteWord Γ d ↪ FiniteVolumeBBFSiteWordIndex Γ d where
  toFun p :=
    let k : Fin (2 * d) := ⟨2 * p.1.val, by omega⟩
    ⟨k, (finiteVolumeBBFSiteWordCoordinates Γ k.val).symm
      (p.2 ∘ Fin.cast (by dsimp [k]; omega))⟩
  inj' := by
    rintro ⟨i, y⟩ ⟨j, z⟩ h
    have hij : i = j := by
      apply Fin.ext
      have hdegree := congrArg (fun p : FiniteVolumeBBFSiteWordIndex Γ d => p.1.val) h
      change 2 * i.val = 2 * j.val at hdegree
      omega
    subst j
    congr 1
    have hcoords := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have heq := (finiteVolumeBBFSiteWordCoordinates Γ (2 * i.val)).symm.injective hcoords
    funext q
    let q' : Fin (2 * i.val + 2) := Fin.cast (by omega) q
    have hq := congrFun heq q'
    simpa only [Function.comp_apply, q', Fin.cast_cast, Fin.cast_refl, id_eq] using hq

theorem finiteVolumeBBFSiteWord_absoluteWordEmbedding
    (Γ : AddSubgroup (ℤ × ℤ)) (d : ℕ) (p : HmsosSampledShellAbsoluteWord Γ d) :
    finiteVolumeBBFSiteWord (finiteVolumeBBFAbsoluteWordEmbedding Γ d p) = List.ofFn p.2 := by
  let k : Fin (2 * d) := ⟨2 * p.1.val, by omega⟩
  have hEven : Even (k.val + 2) := ⟨p.1.val + 1, by dsimp [k]; omega⟩
  let hlen : k.val + 2 = 2 * (p.1.val + 1) := by dsimp [k]; omega
  change (if Even (k.val + 2) then
    List.ofFn (finiteVolumeBBFSiteWordCoordinates Γ k.val
      ((finiteVolumeBBFSiteWordCoordinates Γ k.val).symm (p.2 ∘ Fin.cast hlen))) else []) = _
  rw [ite_eq_left hEven, Equiv.apply_symm_apply]
  simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq] using
    List.ofFn_congr hlen (p.2 ∘ Fin.cast hlen)

/-- Extending a finite word table by zero to a larger index preserves the
complete signed order polynomial. -/
theorem finiteVolumeBBFOrderPolynomial_extend_wordEmbedding
    {X I J : Type*} [Fintype I] [Fintype J] {m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (emb : I ↪ J) (word : J → List X) (c : I → ℂ)
    (black : X → Bool) (b w : X → Fin m) (e : X → GeneratorSpace d) (r : ℕ) :
    finiteVolumeBBFOrderPolynomial C word (Function.extend emb c 0) black b w e r =
      finiteVolumeBBFOrderPolynomial C (word ∘ emb) c black b w e r := by
  classical
  let E : (Fin (r + 1) → I) ↪ (Fin (r + 1) → J) :=
    ⟨fun p => emb ∘ p, fun _ _ h => funext fun i => emb.injective (congrFun h i)⟩
  unfold finiteVolumeBBFOrderPolynomial
  calc
    _ = ∑ p ∈ Finset.univ.map E, ((r + 1).factorial : ℂ)⁻¹ •
          let words := word ∘ p
          let a := firstTreeInputWordFamily words
          let label := firstTreeInputSlotLabel words
          (∏ i, Function.extend emb c 0 (p i)) •
            finiteVolumeBBFWordPolynomial C a (black ∘ label) (b ∘ label)
              (w ∘ label) (e ∘ label) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      have hmissing : ∃ i, ¬ ∃ a, emb a = p i := by
        by_contra! h
        choose q hq using h
        exact hp (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, funext hq⟩)
      obtain ⟨i, hi⟩ := hmissing
      have hzero : Function.extend emb c 0 (p i) = 0 :=
        Function.extend_apply' c (fun _ : J => 0) (p i) hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_smul, smul_zero]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro p _
      have hE : E p = emb ∘ p := rfl
      have hc (i : Fin (r + 1)) : Function.extend emb c 0 ((emb ∘ p) i) = c (p i) :=
        emb.injective.extend_apply c (fun _ : J => 0) (p i)
      rw [hE]
      simp only [hc, Function.comp_assoc]

/-- The absolute input row extended to the common index vanishes in
odd degree. No volume or phase factor is introduced by the embedding. -/
theorem finiteVolumeBBFAbsoluteWord_extend_odd_eq_zero
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ}
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) (p : FiniteVolumeBBFSiteWordIndex Γ d)
    (hp : ¬ Even (p.1.val + 2)) :
    Function.extend (finiteVolumeBBFAbsoluteWordEmbedding Γ d) K 0 p = 0 := by
  apply Function.extend_apply' K (fun _ : FiniteVolumeBBFSiteWordIndex Γ d => 0)
  rintro ⟨q, rfl⟩
  apply hp
  exact ⟨q.1.val + 1, by
    change 2 * q.1.val + 2 = q.1.val + 1 + (q.1.val + 1)
    omega⟩

/-- The physical absolute polynomial has the same value on the common
site-word index, after its coefficients are extended by zero. -/
theorem finiteVolumeBBF_absoluteWordSum_eq_siteWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d j : ℕ}
    (v : JetLeg × Q[Γ] → GeneratorSpace j) (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    (∑ p, K p • ExteriorAlgebra.ιMulti ℂ _ (v ∘ p.2)) =
      ∑ p : FiniteVolumeBBFSiteWordIndex Γ d,
        Function.extend (finiteVolumeBBFAbsoluteWordEmbedding Γ d) K 0 p •
          ((finiteVolumeBBFSiteWord p).map (ExteriorAlgebra.ι ℂ ∘ v)).prod := by
  let E := finiteVolumeBBFAbsoluteWordEmbedding Γ d
  let c := Function.extend E K (fun _ => 0)
  let term (p : FiniteVolumeBBFSiteWordIndex Γ d) : Algebra j :=
    c p • ((finiteVolumeBBFSiteWord p).map (ExteriorAlgebra.ι ℂ ∘ v)).prod
  change _ = ∑ p, term p
  calc
    _ = ∑ p ∈ Finset.univ.map E, term p := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro p _
      have hc : c (E p) = K p := E.injective.extend_apply K (fun _ => 0) p
      dsimp only [term]
      rw [hc, finiteVolumeBBFSiteWord_absoluteWordEmbedding, List.map_ofFn,
        ExteriorAlgebra.ιMulti_apply]
      rfl
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      have hmissing : ¬ ∃ q, E q = p := by
        rintro ⟨q, rfl⟩
        exact hp (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩)
      have hc : c p = 0 := Function.extend_apply' K (fun _ => 0) p hmissing
      simp only [term, hc, zero_smul]

/-- The absolute polynomial on the physical site fields written on the
common site-word index. -/
theorem finiteVolumeBBF_absoluteWordPolynomial_eq_siteWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (v : JetLeg × Q[Γ] → GeneratorSpace d) (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    hmsosSampledShell_absoluteWordPolynomial Γ v K =
      ∑ p : FiniteVolumeBBFSiteWordIndex Γ d,
        Function.extend (finiteVolumeBBFAbsoluteWordEmbedding Γ d) K 0 p •
          ((finiteVolumeBBFSiteWord p).map (ExteriorAlgebra.ι ℂ ∘ v)).prod :=
  finiteVolumeBBF_absoluteWordSum_eq_siteWords Γ v K

/-- The ordinary and sourced physical inputs of the sampled shell can
use one finite site-word index, with the two original coefficients added
on each word. The exterior readout and the Fourier generator map stay
the same. -/
theorem hmsosSampledShell_incomingWords_commonIndex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s : ℝ) (U : FiniteVolumeJetChart Γ)
    (hU : ∀ k (α : Fin (k + 2) → Fin 4), ¬ InfraredBalancedLabels α →
      ∀ (m : Fin (k + 2) → JetMultiIndex) x,
        finiteVolumeJetChartDecode Γ κ ρ s U k (fun i => (α i, m i)) x = 0)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let B i a := finiteVolumeBBFGridBlack Γ τ (site i) (grid a)
    let W i a := finiteVolumeBBFGridWhite Γ τ (site i) (grid a)
    let M := firstStepGaussianLinearGeneratorMap B W
    let field (l : JetLeg × Q[Γ]) :=
      let j := site.symm (finiteVolumeBBFSiteLeg Γ l)
      if l.1.1.val % 2 = 0 then blackVector j else whiteVector j
    let wave (l : JetLeg × Q[Γ]) :=
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
    let cB := finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
      (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)) (d := d)
    let cS := Function.extend (finiteVolumeBBFAbsoluteWordEmbedding Γ d) K 0
    finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U +
        hmsosSampledShell_absoluteWordPolynomial Γ wave K =
      ExteriorAlgebra.map M (∑ i, (cB i + cS i) •
        ((finiteVolumeBBFSiteWord i).map (ExteriorAlgebra.ι ℂ ∘ field)).prod) := by
  intro τ B W M field wave cB cS
  obtain ⟨_, h⟩ :=
    hmsosSampledShell_incomingWords_of_ordinaryAndAbsolute Γ p θ hθ grid site κ ρ s U hU K
  dsimp only at h
  rw [h]
  apply congrArg (ExteriorAlgebra.map M)
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, List.map_ofFn, Function.comp_def]
  have hsource := finiteVolumeBBF_absoluteWordSum_eq_siteWords Γ field K
  simp only [ExteriorAlgebra.ιMulti_apply, Function.comp_def] at hsource
  rw [hsource, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (add_smul (cB i) (cS i) _).symm

end TiltedIsing.Impl.RG
