-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalTaylorReadout
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import Mathlib.Tactic

/-! # Incoming ordinary and fixed-source words on the sampled grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Complete signed words with all positions on the quotient. A fixed
source requires every position, including the first, to be retained. -/
abbrev HmsosSampledShellAbsoluteWord (Γ : AddSubgroup (ℤ × ℤ)) (d : ℕ) :=
  Σ k : Fin d, Fin (2 * (k.val + 1)) → JetLeg × Q[Γ]

/-- Read a signed absolute coefficient against the physical site
fields of the numbered shifted grid. The active projection can be
included in the field table. -/
@[expose] noncomputable def hmsosSampledShell_absoluteWordPolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (v : JetLeg × Q[Γ] → GeneratorSpace d)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) : Algebra d :=
  ∑ i, K i • ExteriorAlgebra.ιMulti ℂ _ (v ∘ i.2)

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary balanced quotient rows, the source-independent kinetic
correction contained in those rows, and the absolute sourced rows give
one finite incoming word sum. An ordinary word has its relative-row
factorial and gauge. An absolute word already has its signed coefficient
and has no origin average or momentum-conservation test
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_incomingWords_of_ordinaryAndAbsolute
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
    let I := FiniteVolumeBBFSiteWordIndex Γ d ⊕ HmsosSampledShellAbsoluteWord Γ d
    let word : I → List (JetLeg × Q[Γ]) :=
      Sum.elim finiteVolumeBBFSiteWord (fun i => List.ofFn i.2)
    let c : I → ℂ := Sum.elim
      (finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
        (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ))) K
    (∀ i, Even (word i).length) ∧
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U +
        hmsosSampledShell_absoluteWordPolynomial Γ wave K =
      ExteriorAlgebra.map M (∑ i, c i • ((word i).map (ExteriorAlgebra.ι ℂ ∘ field)).prod) := by
  classical
  intro τ B W M field wave I word c
  refine ⟨?_, ?_⟩
  · intro i
    cases i with
    | inl i =>
      change Even (finiteVolumeBBFSiteWord i).length
      unfold finiteVolumeBBFSiteWord
      split_ifs with h
      · simpa only [List.length_ofFn] using h
      · simp
    | inr i =>
      change Even (List.ofFn i.2).length
      rw [List.length_ofFn]
      exact ⟨i.1.val + 1, by omega⟩
  have hw (l : JetLeg × Q[Γ]) : M (field l) = wave l :=
    finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site l
  simp only [map_sum, map_smul, map_list_prod, List.map_map, Function.comp_def,
    ExteriorAlgebra.map_apply_ι, hw]
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [finiteVolumeBBFGridChartPolynomial, finiteVolumeJetRowPolynomial_eq_siteWords Γ p θ hθ
      _ _ _ hU]
    symm
    change (∑ i : FiniteVolumeBBFSiteWordIndex Γ d, c (Sum.inl i) •
        ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ (wave l))).prod) = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr k.isLt)
      (fun k _ l _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) ?_
    intro k _
    simp only [Fintype.sum_prod_type, Finset.smul_sum, ← mul_smul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h : Even (k.val + 2)
    · simp only [finiteVolumeBBFSiteWord, h, ite_true, List.map_ofFn,
        Function.comp_def, c, Sum.elim_inl, finiteVolumeBBFSiteWordCoefficient,
        ExteriorAlgebra.ιMulti_apply]
      rfl
    · have hb : ¬ InfraredBalancedLabels α := by
        intro ha
        obtain ⟨j, hj⟩ := infraredBalancedLabels_even α ha
        exact h ⟨j, by omega⟩
      have hz := hU k.val α hb m x
      simp [c, finiteVolumeBBFSiteWordCoefficient, hz]
  · unfold hmsosSampledShell_absoluteWordPolynomial
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [word, c, Sum.elim_inr, List.map_ofFn, Function.comp_def,
      ExteriorAlgebra.ιMulti_apply]

set_option backward.isDefEq.respectTransparency false in
/-- An incoming presentation need only agree on the active modes of
the physical sampled shell. The projection fixes both its contracted
modes and its outgoing modes, so the equality holds at every connected
order after adding the kinetic correction (eq. (5.40) [`eq:finite-source-shell-difference`]). -/
theorem HmsosCanonicalSampledShells.logOrder_eq_of_activeInput
    {d : ℕ} (G : HmsosCanonicalSampledShells d) (j r : ℕ) (U V : Algebra d)
    (hnest : G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ i, i ∉ G.active j → G.eigenvalue j i = 0) :
    let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
    P (U + bilinearForm d (G.kinetic j)) = P (V + bilinearForm d (G.kinetic j)) →
    G.logOrder j U r = G.logOrder j V r := by
  intro P he
  let K := bilinearForm d (G.kinetic j)
  unfold HmsosCanonicalSampledShells.logOrder
  congr 1
  ext k
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ContinuousLinearMap.coe_coe]
  have h (W : Algebra d) : G.expectation j (P W) = G.expectation j W :=
    G.expectation_project j hnest hcov W
  change (k.factorial : ℂ)⁻¹ • G.expectation j ((U + K) ^ k) =
    (k.factorial : ℂ)⁻¹ • G.expectation j ((V + K) ^ k)
  rw [← h ((U + K) ^ k), ← h ((V + K) ^ k), map_pow P, map_pow P, he]

end TiltedIsing.Impl.Transfer

end
