-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellVacuumRows
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSuccessorWords
import Mathlib.Tactic

/-! # Signed vacuum and action identities through the sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
private theorem sampledShell_scalar_sum_of_rows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (v : JetLeg × Q[Γ] → GeneratorSpace d)
    (vacuum : ℕ → ℂ) (row : ℕ → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (L : ℕ → Algebra d) (h0 : L 0 = 0) (hs : Summable L)
    (hL : ∀ r, L (r + 1) = vacuum r • 1 + hmsosSampledShell_absoluteWordPolynomial Γ v (row r)) :
    grassmannScalarPart d (∑' r, L r) = ∑' r, vacuum r := by
  classical
  let ε : Algebra d →L[ℂ] ℂ := (grassmannScalarPart d).toContinuousLinearMap
  have he (X : Algebra d) : ε X = grassmannScalarPart d X := rfl
  have hε (r : ℕ) : ε (L (r + 1)) = vacuum r := by
    have hone : grassmannScalarPart d (1 : Algebra d) = 1 := by
      rw [grassmannScalarPart_eq_augmentation]
      exact map_one (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
    have hp : grassmannScalarPart d (hmsosSampledShell_absoluteWordPolynomial Γ v (row r)) = 0 := by
      unfold hmsosSampledShell_absoluteWordPolynomial
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro q _
      rw [map_smul, sampledShell_positiveWedge _ (by omega), smul_zero]
    rw [he, hL, map_add, hp, add_zero, map_smul, hone, smul_eq_mul, mul_one]
  calc
    _ = ∑' r, ε (L r) := ε.map_tsum hs
    _ = ε (L 0) + ∑' r, ε (L (r + 1)) := by
      simpa only [Finset.sum_range_one] using ((ε.summable hs).sum_add_tsum_nat_add 1).symm
    _ = _ := by simp only [h0, map_zero, zero_add, hε]

set_option backward.isDefEq.respectTransparency false in
/-- Absolute signed vacuum and retained-row bounds suffice for the
actual sourced connected prefix. The scalar difference is the sum of
the same signed vacuum rows used at each step of the incoming-word
history (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.gridWordHistory_of_summedRows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (J : ℕ) (seed base : Algebra d)
    (hnest : ∀ j < J, G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ j < J, ∀ i, i ∉ G.active j → G.eigenvalue j i = 0)
    (κ ρ : ℝ) (s : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j < J, 0 < s j)
    (U : ℕ → FiniteVolumeJetChart Γ) (hU : ∀ j < J, WitnessGridChartBalanced (U j))
    (K₀ : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let wave (l : JetLeg × Q[Γ]) :=
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
    let E i := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active i))
    let poly := hmsosSampledShell_absoluteWordPolynomial Γ wave
    let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κ ρ s U K₀
    let row j := hmsosSampledShell_gridOrderRow Γ τ grid site G j κ ρ (s j) (U j)
    let vacuum j := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ (s j) (U j)
    E 0 (seed - base) = E 0 (poly K₀) →
    (∀ j < J, E j (G.action base j + bilinearForm d (G.kinetic j)) =
      E j (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j) (U j))) →
    (∀ j < J, ∀ q, Summable (fun r => ‖row j (K j) r q‖) ∧
      Summable (fun r => ‖row j 0 r q‖)) →
    (∀ j < J, Summable (fun r => ‖vacuum j (K j) r‖) ∧
      Summable (fun r => ‖vacuum j 0 r‖)) →
    (∀ j ≤ J, E j (G.action seed j - G.action base j) = E j (poly (K j))) ∧
    ∀ j < J, G.action seed (j + 1) - G.action base (j + 1) = E (j + 1) (poly (K (j + 1))) ∧
      (Summable (fun r => ‖G.logOrder j (G.action seed j) r‖) ∧
        Summable (fun r => ‖G.logOrder j (G.action base j) r‖)) ∧
      G.shellLog seed j - G.shellLog base j = ∑' r, (vacuum j (K j) r - vacuum j 0 r) := by
  intro τ wave E poly K row vacuum hseed hbase hrow hvac
  let I j := E j (G.action seed j - G.action base j) = E j (poly (K j))
  have step (j : ℕ) (hj : j < J) (hi : I j) :
      G.action seed (j + 1) - G.action base (j + 1) = E (j + 1) (poly (K (j + 1))) ∧
      (Summable (fun r => ‖G.logOrder j (G.action seed j) r‖) ∧
        Summable (fun r => ‖G.logOrder j (G.action base j) r‖)) ∧
      G.shellLog seed j - G.shellLog base j = ∑' r, (vacuum j (K j) r - vacuum j 0 r) := by
    let chart := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j) (U j)
    let wave' := (G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))) ∘ wave
    have hseedInput : E j (G.action seed j + bilinearForm d (G.kinetic j)) = E j (chart + poly (K j)) := by
      have hb : E j (G.action base j + bilinearForm d (G.kinetic j)) = E j chart := hbase j hj
      change E j (G.action seed j - G.action base j) = E j (poly (K j)) at hi
      calc
        _ = E j ((G.action base j + bilinearForm d (G.kinetic j)) +
            (G.action seed j - G.action base j)) := by congr 1; abel
        _ = _ := by rw [map_add, map_add (E j) chart, hb, hi]
    have hbaseInput : E j (G.action base j + bilinearForm d (G.kinetic j)) = E j (chart + poly 0) := by
      simpa only [poly, hmsosSampledShell_absoluteWordPolynomial, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero, add_zero] using hbase j hj
    have hread (V : Algebra d) (L : HmsosSampledShellAbsoluteWord Γ d → ℂ)
        (hin : E j (V + bilinearForm d (G.kinetic j)) = E j (chart + poly L))
        (hr : ∀ q, Summable (fun r => ‖row j L r q‖))
        (hv : Summable (fun r => ‖vacuum j L r‖)) :
        (Summable fun r => ‖G.logOrder j V r‖) ∧
        grassmannScalarPart d (∑' r, G.logOrder j V r) = ∑' r, vacuum j L r := by
      have he r := G.logOrder_eq_gridVacuum_add_words_of_activeInput Γ p θ hθ grid site j r V
        (hnest j hj) (hcov j hj) κ ρ (s j) hρ (hs j hj) (U j) (hU j hj) L hin
      have hl := hmsosSampledShell_orderNorm_summable_of_vacuum_and_words Γ wave'
        (vacuum j L) (row j L) (G.logOrder j V) hv hr he
      refine ⟨hl, sampledShell_scalar_sum_of_rows Γ wave' (vacuum j L) (row j L)
        (G.logOrder j V) ?_ hl.of_norm he⟩
      simp [HmsosCanonicalSampledShells.logOrder, firstSourceOrdinaryLogCoefficient]
    obtain ⟨hs₁, hz₁⟩ := hread (G.action seed j) (K j) hseedInput (fun q => (hrow j hj q).1) (hvac j hj).1
    obtain ⟨hs₀, hz₀⟩ := hread (G.action base j) 0 hbaseInput (fun q => (hrow j hj q).2) (hvac j hj).2
    refine ⟨?_, ⟨hs₁, hs₀⟩, ?_⟩
    · have h := G.action_succ_sub_eq_gridWords_of_splitIncoming Γ p θ hθ grid site j seed base
        (hnest j hj) (hcov j hj) κ ρ (s j) hρ (hs j hj) (U j) (hU j hj) (K j)
        (hbase j hj) hi (fun q => (hrow j hj q).1) (fun q => (hrow j hj q).2) hs₁ hs₀
      let next (q : HmsosSampledShellAbsoluteWord Γ d) := (G.fieldScale j) ^ (2 * (q.1.val + 1)) *
        (∑' r, (row j (K j) r q - row j 0 r q))
      change G.action seed (j + 1) - G.action base (j + 1) = E (j + 1) (poly next) at h
      rw [h, show poly (K (j + 1)) = poly next from
        hmsosSampledShell_alternatingAbsoluteRow_readout Γ next wave]
    · change grassmannScalarPart d (∑' r, G.logOrder j (G.action seed j) r) -
        grassmannScalarPart d (∑' r, G.logOrder j (G.action base j) r) = _
      rw [hz₁, hz₀, (hvac j hj).1.of_norm.tsum_sub (hvac j hj).2.of_norm]
  have hI (j : ℕ) (hj : j ≤ J) : I j := by
    induction j with
    | zero => exact hseed
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      change E (j + 1) (G.action seed (j + 1) - G.action base (j + 1)) = E (j + 1) (poly (K (j + 1)))
      rw [(step j hj' (ih hj'.le)).1]
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)]
  exact ⟨hI, fun j hj => step j hj (hI j hj.le)⟩

end TiltedIsing.Impl.Transfer

end
