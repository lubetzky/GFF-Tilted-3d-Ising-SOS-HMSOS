-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellExactOrderRows
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalTaylorReadout
import Mathlib.Tactic

/-! # The signed successor of an active sampled-shell presentation -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- At one connected order, an incoming presentation on the active
grid yields the complete positive outgoing word row of the sampled
recursion. The covariance and field map are the actual ones of that
shell, with its source-independent kinetic correction in the incoming
presentation (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.positiveLogOrder_eq_of_activeWords
    {d n : ℕ} (G : HmsosCanonicalSampledShells d) (j r : ℕ) (U : Algebra d)
    (hnest : G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ i, i ∉ G.active j → G.eigenvalue j i = 0)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {I : Type*} [Fintype I] (word : I → List (JetLeg × Q[Γ])) (c : I → ℂ)
    (heven : ∀ i, Even (word i).length) (black : JetLeg × Q[Γ] → Bool)
    (b w : JetLeg × Q[Γ] → Fin n) (B W : Fin n → Fin d → ℂ) :
    let M := firstStepGaussianLinearGeneratorMap B W
    let field (x : JetLeg × Q[Γ]) := if black x then blackVector (b x) else whiteVector (w x)
    let input : Algebra n := ∑ i, c i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod
    let Q := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
    let P := G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l => ∑ a, B i a * G.eigenvalue j a * W l a
    Q (U + bilinearForm d (G.kinetic j)) = Q (ExteriorAlgebra.map M input) →
    let L := G.logOrder j U (r + 1)
    L - grassmannScalarPart d L • 1 =
      hmsosSampledShell_absoluteWordPolynomial Γ ((P.comp M) ∘ field)
        (hmsosSampledShell_orderAbsoluteRow Γ C word c black b w r) := by
  intro M field input Q P C hU L
  let U' := ExteriorAlgebra.map M input - bilinearForm d (G.kinetic j)
  have hv : U' + bilinearForm d (G.kinetic j) = ExteriorAlgebra.map M input :=
    sub_add_cancel _ _
  have hlog := G.logOrder_eq_of_activeInput j (r + 1) U U' hnest hcov (hv ▸ hU)
  have hword := G.logOrder_eq_colourWords_of_wordSum j r word black b w B W c heven U' hv
  change G.logOrder j U' (r + 1) =
    finiteVolumeBBFOrderPolynomial C word c black b w ((P.comp M) ∘ field) r at hword
  unfold L
  rw [hlog, hword]
  exact hmsosSampledShell_orderPolynomial_eq_absoluteRows Γ C word c heven
    black b w ((P.comp M) ∘ field) r

set_option backward.isDefEq.respectTransparency false in
/-- The absolutely summed physical outgoing row presents the next
sampled action. The output coefficient is the exact signed connected
sum on the shell's current word presentation (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.action_succ_eq_of_activeWords
    {d n : ℕ} (G : HmsosCanonicalSampledShells d) (j : ℕ) (seed : Algebra d)
    (hnest : G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ i, i ∉ G.active j → G.eigenvalue j i = 0)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {I : Type*} [Fintype I] (word : I → List (JetLeg × Q[Γ])) (c : I → ℂ)
    (heven : ∀ i, Even (word i).length) (black : JetLeg × Q[Γ] → Bool)
    (b w : JetLeg × Q[Γ] → Fin n) (B W : Fin n → Fin d → ℂ) :
    let M := firstStepGaussianLinearGeneratorMap B W
    let field (x : JetLeg × Q[Γ]) := if black x then blackVector (b x) else whiteVector (w x)
    let input : Algebra n := ∑ i, c i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod
    let Q := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
    let P := G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l => ∑ a, B i a * G.eigenvalue j a * W l a
    let K := hmsosSampledShell_orderAbsoluteRow Γ C word c black b w (d := d)
    Q (G.action seed j + bilinearForm d (G.kinetic j)) = Q (ExteriorAlgebra.map M input) →
    (∀ q, Summable (fun r => ‖K r q‖)) →
    Summable (fun r => ‖G.logOrder j (G.action seed j) r‖) →
    G.action seed (j + 1) = hmsosSampledShell_absoluteWordPolynomial Γ ((P.comp M) ∘ field)
      (fun q => ∑' r, K r q) := by
  intro M field input Q P C K hU hK hlog
  let R : ℕ → HmsosSampledShellAbsoluteWord Γ d → ℂ
    | 0 => fun _ => 0
    | r + 1 => K r
  have hR (q : HmsosSampledShellAbsoluteWord Γ d) : Summable (fun r => ‖R r q‖) :=
    (summable_nat_add_iff 1).mp (hK q)
  have hT (q : HmsosSampledShellAbsoluteWord Γ d) :
      (∑' r, R r q) = ∑' r, K r q := by
    have he := (hR q).of_norm.sum_add_tsum_nat_add 1
    simpa only [Finset.sum_range_one, R, zero_add] using he.symm
  rw [← funext hT]
  apply G.action_succ_eq_absoluteWords_of_orderRows Γ seed j _ R hR hlog
  intro r
  cases r with
  | zero =>
    simp [HmsosCanonicalSampledShells.logOrder, firstSourceOrdinaryLogCoefficient,
      hmsosSampledShell_absoluteWordPolynomial, R]
  | succ r =>
    exact G.positiveLogOrder_eq_of_activeWords j r (G.action seed j) hnest hcov Γ word c heven
      black b w B W hU

end TiltedIsing.Impl.Transfer

end
