-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartChildReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartGridCentered
import Mathlib.Tactic

/-! # Absolute word readout for an even quotient chart -/

public section

namespace TiltedIsing.Impl.RG

open Classical Grassmann Transfer

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem evenAbsoluteWordMemRange
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (p : FiniteVolumeBBFSiteWordIndex Γ d)
    (hp : Even (p.1.val + 2)) :
    ∃ q, finiteVolumeBBFAbsoluteWordEmbedding Γ d q = p := by
  rcases p with ⟨⟨n, hn⟩, z⟩
  change Even (n + 2) at hp
  obtain ⟨k, hk⟩ := hp
  have hl : n = 2 * (k - 1) := by omega
  subst n
  let l : Fin d := ⟨k - 1, by omega⟩
  let y := finiteVolumeBBFSiteWordCoordinates Γ (2 * (k - 1)) z
  let q : HmsosSampledShellAbsoluteWord Γ d := ⟨l, y ∘ Fin.cast (by dsimp [l]; omega)⟩
  refine ⟨q, ?_⟩
  change (⟨(⟨2 * (k - 1), hn⟩ : Fin (2 * d)),
    (finiteVolumeBBFSiteWordCoordinates Γ (2 * (k - 1))).symm
      ((y ∘ Fin.cast _) ∘ Fin.cast _)⟩ : FiniteVolumeBBFSiteWordIndex Γ d) = _
  apply congrArg (Sigma.mk (⟨2 * (k - 1), hn⟩ : Fin (2 * d)))
  apply (finiteVolumeBBFSiteWordCoordinates Γ (2 * (k - 1))).injective
  rw [Equiv.apply_symm_apply]
  funext j
  apply congrArg y
  exact Fin.ext rfl

/-- A carried even quotient chart supplies the absolute word input of
a sampled shell. The coefficient already contains its word factorial. -/
theorem sourcedJetChartPolynomial_eq_absoluteWord_of_even
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → Q[Γ]) (κ ρ s : ℝ)
    (v : SourcedJetChart Γ)
    (hEven : ∀ n (a : Fin (n + 2) → JetLeg) x, ¬ Even (n + 2) →
      sourcedJetChartDecode Γ e 2 κ ρ s v n a x = 0) :
    let coeff := (SourcedBBFChild.sourced m e v).siteWordCoefficient (d := d) τ κ ρ s
    let K := coeff ∘ finiteVolumeBBFAbsoluteWordEmbedding Γ d
    coeff = Function.extend (finiteVolumeBBFAbsoluteWordEmbedding Γ d) K 0 ∧
    ∀ ψ : JetLeg × Q[Γ] → GeneratorSpace d,
      hmsosSampledShell_absoluteWordPolynomial Γ ψ K =
        sourcedJetChartPolynomial Γ e κ ρ s (2 * d) (fun l x => ψ (l, x)) v := by
  intro coeff K
  have hc : coeff = Function.extend (finiteVolumeBBFAbsoluteWordEmbedding Γ d) K 0 := by
    funext p
    by_cases hp : Even (p.1.val + 2)
    · obtain ⟨q, rfl⟩ := evenAbsoluteWordMemRange Γ p hp
      rw [(finiteVolumeBBFAbsoluteWordEmbedding Γ d).injective.extend_apply]
      rfl
    · rw [finiteVolumeBBFAbsoluteWord_extend_odd_eq_zero Γ K p hp]
      dsimp only [coeff, SourcedBBFChild.siteWordCoefficient]
      rw [hEven _ _ _ hp, mul_zero]
  refine ⟨hc, ?_⟩
  intro ψ
  rw [finiteVolumeBBF_absoluteWordPolynomial_eq_siteWords, ← hc]
  rw [Fintype.sum_sigma]
  change _ = ∑ n : Fin (2 * d), ∑ a, ∑ x, _
  refine Finset.sum_congr rfl fun n _ => ?_
  let E := (finiteVolumeBBFSiteWordCoordinates Γ n.val).trans
    (Equiv.arrowProdEquivProdArrow (Fin (n.val + 2)) (fun _ => JetLeg) (fun _ => Q[Γ]))
  let F (y : (Fin (n.val + 2) → JetLeg) × (Fin (n.val + 2) → Q[Γ])) :=
    (sourcedJetChartDecode Γ e 2 κ ρ s v n.val y.1 y.2 / ((n.val + 2).factorial : ℂ)) •
      ExteriorAlgebra.ιMulti ℂ (n.val + 2) (fun j => ψ (y.1 j, y.2 j))
  refine (Fintype.sum_equiv E _ F ?_).trans (Fintype.sum_prod_type F)
  intro z
  by_cases hn : Even (n.val + 2)
  · simp only [coeff, SourcedBBFChild.siteWordCoefficient, finiteVolumeBBFSiteWord,
      ite_eq_left hn, ExteriorAlgebra.ιMulti_apply, List.map_ofFn, F, div_eq_inv_mul]
    rfl
  · simp only [F, coeff, SourcedBBFChild.siteWordCoefficient, hEven _ _ _ hn, mul_zero, zero_smul,
      zero_div]

namespace Packet3

/-- The retained connected orders of the sampled shell accept any
even sourced chart representing the incoming active polynomial. -/
theorem HmsosCanonicalSampledShells.logOrder_sub_eq_carriedChart_add_scalar_of_even
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (j r : ℕ) (V₁ V₀ : Algebra d)
    (hnest : G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ i, i ∉ G.active j → G.eigenvalue j i = 0)
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (e : Fin m → Q[Γ]) (V : SourcedJetChart Γ)
    (hEven : ∀ n (a : Fin (n + 2) → JetLeg) x, ¬ Even (n + 2) →
      sourcedJetChartDecode Γ e 2 κ ρ s V n a x = 0)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    (∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))) →
    let wave (l : JetLeg × Q[Γ]) :=
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
    let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
    let bulk := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    E (V₁ + bilinearForm d (G.kinetic j)) = E
      (bulk + sourcedJetChartPolynomial Γ e κ ρ s (2 * d) (fun l z => wave (l, z)) V) →
    E (V₀ + bilinearForm d (G.kinetic j)) = E bulk →
    let P := G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let value := G.logOrder j V₁ (r + 1) - G.logOrder j V₀ (r + 1)
    let chart := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      sourcedBBFGridOrderChart Γ (2 * d) τ e κ ρ s cg hρ hs 1 J
        (fun i => if a i then .sourced m e V else .bulk U)
    value = sourcedJetChartPolynomial Γ e κ ρ (s / 2) (2 * d) (fun l z => P (wave (l, z)))
      chart + grassmannScalarPart d value • 1 := by
  intro τ hg wave E bulk hV₁ hV₀ P J value chart
  let K := (SourcedBBFChild.sourced m e V).siteWordCoefficient τ κ ρ s ∘
    finiteVolumeBBFAbsoluteWordEmbedding Γ d
  obtain ⟨hc, hread⟩ := sourcedJetChartPolynomial_eq_absoluteWord_of_even
    Γ (d := d) τ e κ ρ s V hEven
  exact HmsosCanonicalSampledShells.logOrder_sub_eq_mixedChart_add_scalar_of_activeInput
    Γ p θ hθ grid site G j r V₁ V₀ hnest hcov κ ρ s cg hρ hs hcg U hU e V e K g hg hc
    (by rw [hread wave]; exact hV₁) hV₀

end Packet3

end TiltedIsing.Impl.RG
