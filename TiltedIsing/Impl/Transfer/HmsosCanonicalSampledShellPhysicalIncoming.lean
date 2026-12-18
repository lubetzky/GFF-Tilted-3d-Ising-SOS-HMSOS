-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalSuccessor
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAlternatingWords
public import TiltedIsing.Impl.Transfer.WitnessGridChartProjectedHistory
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import Mathlib.Tactic

/-! # The sampled successor on the same physical incoming grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The signed connected row of the sampled shell on the ordinary
incoming chart plus the absolute-position source coefficient. Both
summands use the numbered Fourier grid and the same covariance
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_gridOrderRow
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (κ ρ s : ℝ) (U : FiniteVolumeJetChart Γ)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    ℕ → HmsosSampledShellAbsoluteWord Γ d → ℂ :=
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
  hmsosSampledShell_orderAbsoluteRow Γ C word c black slot slot

set_option backward.isDefEq.respectTransparency false in
/-- The source increment advances on the same shifted grid as the ordinary
sampled chart, including the common kinetic term. The successor coefficient
is the signed difference of the connected sums, with the physical field
scale absorbed at the complete retained degree. Its wave table is the
same unscaled grid table at both shells (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.action_succ_sub_eq_gridWords_of_splitIncoming
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (j : ℕ) (seed base : Algebra d)
    (hnest : G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ i, i ∉ G.active j → G.eigenvalue j i = 0)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let wave (l : JetLeg × Q[Γ]) :=
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
    let E i := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active i))
    let row := hmsosSampledShell_gridOrderRow Γ τ grid site G j κ ρ s U
    E j (G.action base j + bilinearForm d (G.kinetic j)) =
      E j (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) →
    E j (G.action seed j - G.action base j) =
      E j (hmsosSampledShell_absoluteWordPolynomial Γ wave K) →
    (∀ q, Summable (fun r => ‖row K r q‖)) →
    (∀ q, Summable (fun r => ‖row 0 r q‖)) →
    Summable (fun r => ‖G.logOrder j (G.action seed j) r‖) →
    Summable (fun r => ‖G.logOrder j (G.action base j) r‖) →
    let next (q : HmsosSampledShellAbsoluteWord Γ d) :=
      (G.fieldScale j) ^ (2 * (q.1.val + 1)) * (∑' r, (row K r q - row 0 r q))
    G.action seed (j + 1) - G.action base (j + 1) =
      E (j + 1) (hmsosSampledShell_absoluteWordPolynomial Γ wave next) := by
  intro τ wave E row hbase hdiff hK hzero hlogK hlog0 next
  let B i a := finiteVolumeBBFGridBlack Γ τ (site i) (grid a)
  let W i a := finiteVolumeBBFGridWhite Γ τ (site i) (grid a)
  let black (l : JetLeg × Q[Γ]) : Bool := decide (l.1.1.val % 2 = 0)
  let slot (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
  let I := FiniteVolumeBBFSiteWordIndex Γ d ⊕ HmsosSampledShellAbsoluteWord Γ d
  let word : I → List (JetLeg × Q[Γ]) :=
    Sum.elim finiteVolumeBBFSiteWord (fun i => List.ofFn i.2)
  let c (L : HmsosSampledShellAbsoluteWord Γ d → ℂ) : I → ℂ := Sum.elim
    (finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
      (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ))) L
  let M := firstStepGaussianLinearGeneratorMap B W
  let field (x : JetLeg × Q[Γ]) := if black x then blackVector (slot x) else whiteVector (slot x)
  let P := finiteVolumeActiveModeProjection (G.active (j + 1))
  let v := (((G.fieldScale j) • P).comp M) ∘ field
  let chart := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
  let wordSum (L : HmsosSampledShellAbsoluteWord Γ d → ℂ) :=
    ∑ i, c L i • ((word i).map (ExteriorAlgebra.ι ℂ ∘ field)).prod
  have hp (L : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
      (∀ i, Even (word i).length) ∧
        chart + hmsosSampledShell_absoluteWordPolynomial Γ wave L =
          ExteriorAlgebra.map M (wordSum L) := by
    simpa only [wordSum, field, black, slot, M, B, W, wave, chart, word, c, decide_eq_true_eq] using
      hmsosSampledShell_incomingWords_of_ordinaryAndAbsolute Γ p θ hθ grid site κ ρ s U
        (fun k a ha m x =>
          (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
            k (fun i => (a i, m i)) ha x) L
  have hU₁ : E j (G.action seed j + bilinearForm d (G.kinetic j)) =
      E j (ExteriorAlgebra.map M (wordSum K)) := by
    rw [← (hp K).2, map_add (E j) chart, ← hbase, ← hdiff, ← map_add]
    congr 1
    abel
  have hU₀ : E j (G.action base j + bilinearForm d (G.kinetic j)) =
      E j (ExteriorAlgebra.map M (wordSum 0)) := by
    rw [← (hp 0).2]
    simpa [hmsosSampledShell_absoluteWordPolynomial] using hbase
  have hw (x : JetLeg × Q[Γ]) : M (field x) = wave x :=
    by
      simpa only [field, black, slot, M, B, W, wave, decide_eq_true_eq] using
        finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site x
  have hout (u : Algebra d) (L : HmsosSampledShellAbsoluteWord Γ d → ℂ)
      (hinput : E j (G.action u j + bilinearForm d (G.kinetic j)) =
        E j (ExteriorAlgebra.map M (wordSum L)))
      (hrow : ∀ q, Summable (fun r => ‖row L r q‖))
      (hlog : Summable (fun r => ‖G.logOrder j (G.action u j) r‖)) :
      G.action u (j + 1) = hmsosSampledShell_absoluteWordPolynomial Γ v (fun q => ∑' r, row L r q) :=
    G.action_succ_eq_of_activeWords j u hnest hcov Γ word (c L) (hp L).1 black slot slot B W
      hinput hrow hlog
  rw [hout seed K hU₁ hK hlogK, hout base 0 hU₀ hzero hlog0]
  simp only [hmsosSampledShell_absoluteWordPolynomial, ← Finset.sum_sub_distrib, map_sum, map_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hv : v ∘ q.2 = fun i => (G.fieldScale j) • P (wave (q.2 i)) := by
    funext i
    simp only [v, Function.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, hw]
  have hscale (k : ℕ) (u : Fin k → GeneratorSpace d) :
      ExteriorAlgebra.ιMulti ℂ k (fun i => (G.fieldScale j) • u i) =
        (G.fieldScale j) ^ k • ExteriorAlgebra.ιMulti ℂ k u := by
    simpa using (ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap.map_smul_univ
      (fun _ => G.fieldScale j) u
  have hext :
      E (j + 1) (ExteriorAlgebra.ιMulti ℂ (2 * (q.1.val + 1)) (wave ∘ q.2)) =
        ExteriorAlgebra.ιMulti ℂ (2 * (q.1.val + 1)) (P ∘ wave ∘ q.2) :=
    ExteriorAlgebra.map_apply_ιMulti P _
  rw [hext, ← sub_smul, hv, hscale, smul_smul]
  congr 1
  unfold next
  rw [(hK q).of_norm.tsum_sub (hzero q).of_norm, mul_comm]

/-- Compute the signed finite mixed word at successive sampled shells.
Following the ordinary chart at each scale keeps the zero-source terms
out of the absolute-position coefficient. The field-change factor at
the retained degree is part of the outgoing coefficient. The
alternating projection uses the same absolute ordered-word chart at
each shell (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_gridWordHistory
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d)
    (κ ρ : ℝ) (s : ℕ → ℝ) (U : ℕ → FiniteVolumeJetChart Γ)
    (K₀ : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    ℕ → HmsosSampledShellAbsoluteWord Γ d → ℂ
  | 0 => K₀
  | j + 1 =>
      let row := hmsosSampledShell_gridOrderRow Γ τ grid site G j κ ρ (s j) (U j)
      let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κ ρ s U K₀ j
      hmsosSampledShell_alternatingAbsoluteRow Γ (fun q =>
        (G.fieldScale j) ^ (2 * (q.1.val + 1)) * (∑' r, (row K r q - row 0 r q)))

set_option backward.isDefEq.respectTransparency false in
/-- The signed word history represents the actual source increment on
every active grid through the sampled stop. At scale zero use the
physical ultraviolet presentation. On subsequent shells the scalar
subtractions and common kinetic correction are exactly those of
`HmsosCanonicalSampledShells.action` (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.action_sub_eq_gridWordHistory_of_summable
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
    E 0 (seed - base) = E 0 (poly K₀) →
    (∀ j < J, E j (G.action base j + bilinearForm d (G.kinetic j)) =
      E j (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j) (U j))) →
    (∀ j < J, ∀ q, Summable (fun r => ‖row j (K j) r q‖) ∧
      Summable (fun r => ‖row j 0 r q‖)) →
    (∀ j < J, Summable (fun r => ‖G.logOrder j (G.action seed j) r‖) ∧
      Summable (fun r => ‖G.logOrder j (G.action base j) r‖)) →
    ∀ j ≤ J, E j (G.action seed j - G.action base j) = E j (poly (K j)) := by
  intro τ wave E poly K row hseed hbase hrow hlog j
  induction j with
  | zero =>
    intro _
    exact hseed
  | succ j ih =>
    intro hj
    have hlt : j < J := Nat.lt_of_succ_le hj
    have h := G.action_succ_sub_eq_gridWords_of_splitIncoming Γ p θ hθ grid site j seed base
      (hnest j hlt) (hcov j hlt) κ ρ (s j) hρ (hs j hlt) (U j) (hU j hlt) (K j)
      (hbase j hlt) (ih hlt.le) (fun q => (hrow j hlt q).1) (fun q => (hrow j hlt q).2)
      (hlog j hlt).1 (hlog j hlt).2
    let next (q : HmsosSampledShellAbsoluteWord Γ d) :=
      (G.fieldScale j) ^ (2 * (q.1.val + 1)) * (∑' r, (row j (K j) r q - row j 0 r q))
    change G.action seed (j + 1) - G.action base (j + 1) = E (j + 1) (poly next) at h
    have hnext : poly (K (j + 1)) = poly next :=
      hmsosSampledShell_alternatingAbsoluteRow_readout Γ next wave
    rw [h, ← hnext]
    change (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active (j + 1))))
      ((ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active (j + 1))))
        (poly (K (j + 1)))) = _
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)]

end TiltedIsing.Impl.Transfer

end
