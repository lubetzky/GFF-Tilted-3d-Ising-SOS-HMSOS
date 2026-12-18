-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartCenteredOrder
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalTaylorReadout

/-! # The physical sampled order on the common mixed-child index -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Transfer Weak51

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The split active input determines the sampled logarithm on the common
site-word index, with the same covariance and outgoing field map. -/
theorem HmsosCanonicalSampledShells.logOrder_eq_commonIndex_of_activeInput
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
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l =>
      ∑ a, finiteVolumeBBFGridBlack Γ τ (site i) (grid a) *
        G.eigenvalue j a * finiteVolumeBBFGridWhite Γ τ (site l) (grid a)
    let slot (x : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ x)
    let P := G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))
    let cB := (SourcedBBFChild.bulk U).siteWordCoefficient (d := d) τ κ ρ s
    let cS := Function.extend (finiteVolumeBBFAbsoluteWordEmbedding Γ d) K 0
    G.logOrder j V (r + 1) =
      finiteVolumeBBFOrderPolynomial C finiteVolumeBBFSiteWord (cB + cS)
        (fun x => decide (x.1.1.val % 2 = 0)) slot slot (P ∘ wave) r := by
  intro τ wave E hV C slot P cB cS
  let B i a := finiteVolumeBBFGridBlack Γ τ (site i) (grid a)
  let W i a := finiteVolumeBBFGridWhite Γ τ (site i) (grid a)
  let M := firstStepGaussianLinearGeneratorMap B W
  let black (x : JetLeg × Q[Γ]) := decide (x.1.1.val % 2 = 0)
  let field (x : JetLeg × Q[Γ]) := if black x then blackVector (slot x) else whiteVector (slot x)
  let I := FiniteVolumeBBFSiteWordIndex Γ d
  let word : I → List (JetLeg × Q[Γ]) := finiteVolumeBBFSiteWord
  let input : Algebra d := ExteriorAlgebra.map M
    (∑ i : I, (cB i + cS i) • ((word i).map (ExteriorAlgebra.ι ℂ ∘ field)).prod)
  have hsplit : finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U +
      hmsosSampledShell_absoluteWordPolynomial Γ wave K = input := by
    have h := hmsosSampledShell_incomingWords_commonIndex Γ p θ hθ grid site κ ρ s U
      (fun k a ha m x => (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
        k (fun i => (a i, m i)) ha x) K
    dsimp only at h
    simpa only [input, cB, cS, SourcedBBFChild.siteWordCoefficient, word, field, black,
      slot, M, B, W, wave, decide_eq_true_eq] using h
  let V' := input - bilinearForm d (G.kinetic j)
  have hin : V' + bilinearForm d (G.kinetic j) = input := sub_add_cancel _ _
  have he := G.logOrder_eq_of_activeInput j (r + 1) V V' hnest hcov (by
    rw [hin, ← hsplit]
    exact hV)
  have heven (i : I) : Even (word i).length := by
    unfold word finiteVolumeBBFSiteWord
    split <;> simp_all
  have hlog := G.logOrder_eq_colourWords_of_wordSum j r word black slot slot B W
    (cB + cS) heven V' hin
  have hw : (P.comp M) ∘ field = P ∘ wave := by
    funext x
    change P (M (field x)) = P (wave x)
    congr 1
    simpa only [field, black, slot, M, B, W, wave, decide_eq_true_eq] using
      finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site x
  change G.logOrder j V' (r + 1) =
    finiteVolumeBBFOrderPolynomial C word (cB + cS) black slot slot ((P.comp M) ∘ field) r at hlog
  rw [he, hlog, hw]

end TiltedIsing.Impl.RG.Packet3
