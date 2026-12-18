-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalIncoming
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrderReadout
import Mathlib.Tactic

/-! # Vacuum and retained rows on the same sampled grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The vacuum of the numbered-grid connected order in the same signed
word presentation as `hmsosSampledShell_gridOrderRow`. The empty
outgoing word requires no field rescaling (eq. (5.40) [`eq:finite-source-shell-difference`]). -/
@[expose] noncomputable def hmsosSampledShell_gridVacuumRow
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (κ ρ s : ℝ) (U : FiniteVolumeJetChart Γ) (K : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (r : ℕ) : ℂ :=
  let B i a := finiteVolumeBBFGridBlack Γ τ (site i) (grid a)
  let W i a := finiteVolumeBBFGridWhite Γ τ (site i) (grid a)
  let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
  let slot (x : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ x)
  let I := FiniteVolumeBBFSiteWordIndex Γ d ⊕ HmsosSampledShellAbsoluteWord Γ d
  let word : I → List (JetLeg × Q[Γ]) :=
    Sum.elim finiteVolumeBBFSiteWord (fun i => List.ofFn i.2)
  let c : I → ℂ := Sum.elim
    (finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
      (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ))) K
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l =>
    ∑ a, B i a * G.eigenvalue j a * W l a
  grassmannScalarPart d (finiteVolumeBBFOrderPolynomial C word c black slot slot
    (fun _ => 0) r)

private theorem sampledBBF_scalar_independent_of_output
    {X I : Type*} [Fintype I] {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (word : I → List X) (c : I → ℂ) (black : X → Bool) (b w : X → Fin n)
    (v : X → GeneratorSpace d) (r : ℕ) :
    grassmannScalarPart d (finiteVolumeBBFOrderPolynomial C word c black b w v r) =
      grassmannScalarPart d (finiteVolumeBBFOrderPolynomial C word c black b w (fun _ => 0) r) := by
  classical
  unfold finiteVolumeBBFOrderPolynomial
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro p _
  congr 2
  rw [finiteVolumeBBFWordPolynomial_vacuum_eq_sum, finiteVolumeBBFWordPolynomial_vacuum_eq_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hExt := (Finset.mem_filter.mp hS).2
  dsimp only at hExt ⊢
  split_ifs with h
  · simp only [finiteVolumeBBFChoicePolynomial, map_smul]
    congr 1
    apply congrArg (grassmannScalarPart d)
    apply congrArg (ExteriorAlgebra.ιMulti ℂ _)
    funext i
    exact Fin.elim0 (Fin.cast hExt i)
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- Assemble one sampled order from the vacuum and the complete
positive-degree rows of the split incoming chart. The scalar
identity uses the same covariance and inputs as the retained row.
The two parts are read before summing the connected orders
(Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.logOrder_eq_gridVacuum_add_words_of_activeInput
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (j r : ℕ) (V : Algebra d)
    (hnest : G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ i, i ∉ G.active j → G.eigenvalue j i = 0)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let wave (l : JetLeg × Q[Γ]) :=
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
    let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
    E (V + bilinearForm d (G.kinetic j)) = E
      (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U +
        hmsosSampledShell_absoluteWordPolynomial Γ wave K) →
    let P := G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))
    G.logOrder j V (r + 1) =
      hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U K r • 1 +
        hmsosSampledShell_absoluteWordPolynomial Γ (P ∘ wave)
          (hmsosSampledShell_gridOrderRow Γ τ grid site G j κ ρ s U K r) := by
  classical
  intro τ wave E hV P
  let B i a := finiteVolumeBBFGridBlack Γ τ (site i) (grid a)
  let W i a := finiteVolumeBBFGridWhite Γ τ (site i) (grid a)
  let M := firstStepGaussianLinearGeneratorMap B W
  let black (x : JetLeg × Q[Γ]) := decide (x.1.1.val % 2 = 0)
  let slot (x : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ x)
  let field (x : JetLeg × Q[Γ]) := if black x then blackVector (slot x) else whiteVector (slot x)
  let I := FiniteVolumeBBFSiteWordIndex Γ d ⊕ HmsosSampledShellAbsoluteWord Γ d
  let word : I → List (JetLeg × Q[Γ]) := Sum.elim finiteVolumeBBFSiteWord (fun i => List.ofFn i.2)
  let c : I → ℂ := Sum.elim
    (finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
      (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ))) K
  let input := ExteriorAlgebra.map M (∑ i, c i • ((word i).map (ExteriorAlgebra.ι ℂ ∘ field)).prod)
  have hp : (∀ i, Even (word i).length) ∧
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U +
        hmsosSampledShell_absoluteWordPolynomial Γ wave K = input := by
    simpa only [input, field, black, slot, M, B, W, wave, word, c, decide_eq_true_eq] using
      hmsosSampledShell_incomingWords_of_ordinaryAndAbsolute Γ p θ hθ grid site κ ρ s U
        (fun k a ha m x =>
          (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
            k (fun i => (a i, m i)) ha x) K
  let V' := input - bilinearForm d (G.kinetic j)
  have hin : V' + bilinearForm d (G.kinetic j) = input := sub_add_cancel _ _
  have he := G.logOrder_eq_of_activeInput j (r + 1) V V' hnest hcov (by
    rw [hin, ← hp.2]; exact hV)
  have hlog := G.logOrder_eq_colourWords_of_wordSum j r word black slot slot B W c hp.1 V' hin
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l => ∑ a, B i a * G.eigenvalue j a * W l a
  have hw : (P.comp M) ∘ field = P ∘ wave := by
    funext x
    change P (M (field x)) = P (wave x)
    congr 1
    simpa only [field, black, slot, M, B, W, wave, decide_eq_true_eq] using
      finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site x
  change G.logOrder j V' (r + 1) =
    finiteVolumeBBFOrderPolynomial C word c black slot slot ((P.comp M) ∘ field) r at hlog
  rw [he, hlog, hw]
  let L := finiteVolumeBBFOrderPolynomial C word c black slot slot (P ∘ wave) r
  have hv : grassmannScalarPart d L = hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U K r :=
    sampledBBF_scalar_independent_of_output C word c black slot slot (P ∘ wave) r
  have hpos : L - grassmannScalarPart d L • 1 =
      hmsosSampledShell_absoluteWordPolynomial Γ (P ∘ wave)
        (hmsosSampledShell_gridOrderRow Γ τ grid site G j κ ρ s U K r) :=
    hmsosSampledShell_orderPolynomial_eq_absoluteRows Γ C word c hp.1 black slot slot (P ∘ wave) r
  change L = _
  rw [← hv, ← hpos]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- Absolute convergence of the signed vacuum and each complete retained
row gives the Banach summability of the physical connected orders.
This uses finiteness at a fixed torus only for convergence, with no
volume-dependent constant in a comparison estimate (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_orderNorm_summable_of_vacuum_and_words
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (v : JetLeg × Q[Γ] → GeneratorSpace d)
    (vacuum : ℕ → ℂ) (row : ℕ → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (L : ℕ → Algebra d) (hv : Summable fun r => ‖vacuum r‖)
    (hrow : ∀ q, Summable fun r => ‖row r q‖)
    (hL : ∀ r, L (r + 1) = vacuum r • 1 + hmsosSampledShell_absoluteWordPolynomial Γ v (row r)) :
    Summable fun r => ‖L r‖ := by
  classical
  let F (q : HmsosSampledShellAbsoluteWord Γ d) : Algebra d :=
    ExteriorAlgebra.ιMulti ℂ (2 * (q.1.val + 1)) (v ∘ q.2)
  let e := ‖(1 : Algebra d)‖
  have h (r : ℕ) : ‖L (r + 1)‖ ≤ ‖vacuum r‖ * e + ∑ q, ‖row r q‖ * ‖F q‖ := by
    rw [hL]
    refine (norm_add_le _ _).trans (add_le_add (norm_smul_le (vacuum r) (1 : Algebra d)) ?_)
    change ‖∑ q, row r q • F q‖ ≤ _
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => norm_smul_le (row r q) (F q))
  have hsum : Summable (fun r => ‖vacuum r‖ * e + ∑ q, ‖row r q‖ * ‖F q‖) :=
    (hv.mul_right e).add (summable_sum fun q _ => (hrow q).mul_right (‖F q‖))
  exact (summable_nat_add_iff 1).mp (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) h)

end TiltedIsing.Impl.Transfer

end
