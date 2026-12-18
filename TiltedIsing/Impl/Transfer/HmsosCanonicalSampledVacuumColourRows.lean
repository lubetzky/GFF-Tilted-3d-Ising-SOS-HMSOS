-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCompleteOrders
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCanonicalSlots
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumCompleteWords
import Mathlib.Tactic

/-! # Fixed degrees and colours in the physical vacuum row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Number a word by its half-degree and its ordered positions. -/
@[expose] noncomputable def hmsosSampledShell_vacuumWordTuples
    (Γ : AddSubgroup (ℤ × ℤ)) {d r : ℕ} :
    ((Fin (r + 1) → Bool) ×
      (Σ k : Fin (r + 1) → Fin d,
        (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ])) ≃
      (Fin (r + 1) → Bool × HmsosSampledShellAbsoluteWord Γ d) where
  toFun p i := (p.1 i, ⟨p.2.1 i, p.2.2 i⟩)
  invFun p := (fun i => (p i).1, ⟨fun i => (p i).2.1, fun i => (p i).2.2⟩)
  left_inv := by rintro ⟨a, k, y⟩; rfl
  right_inv := by intro p; funext i; rfl

/-- The complete connected vacuum cumulant at fixed slot colours. -/
@[expose] noncomputable def hmsosSampledShell_vacuumColourCumulant
    {X : Type*} {r n : ℕ} {f : Fin (r + 1) → ℕ}
    (y : (i : Fin (r + 1)) → Fin (f i) → X)
    (colour : (i : Fin (r + 1)) → Fin (f i) → Bool)
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : X → Fin n) : ℂ :=
  let slot := (jetKernelOneStepInputEnum f).symm
  let role := firstTreeChoiceRole (fun j => colour (slot j).1 (slot j).2) Finset.univ
  let m := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  if h : firstTreeRoleCount role .fastWhite = q then
    let σ := firstTreeBalancedRoleEnum role h
    let coord j := y (slot j).1 (slot j).2
    renormalizedVertexCumulant (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ)
      (C.submatrix (fun i => b (coord (σ (Fin.castAdd m (Fin.castAdd q i)))))
        (fun i => w (coord (σ (Fin.castAdd m (Fin.natAdd q i))))))
  else 0

/-- Reading a complete vacuum word with a fixed colour assignment gives
the signed connected cumulant. The indicator discards any assignment
other than the actual colour of each slot (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumScalar_eq_sum_colours
    {X : Type*} {r n d : ℕ} {f : Fin (r + 1) → ℕ}
    (y : (i : Fin (r + 1)) → Fin (f i) → X) (black : X → Bool)
    (hEven : ∀ i, Even (f i))
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : X → Fin n) :
    let words := fun i => List.ofFn (y i)
    let label := firstTreeInputSlotLabel words
    grassmannScalarPart d (finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words)
      (black ∘ label) (b ∘ label) (w ∘ label) (fun _ => 0)) =
      ∑ colour : (i : Fin (r + 1)) → Fin (f i) → Bool,
        if ∀ i j, black (y i j) = colour i j then hmsosSampledShell_vacuumColourCumulant y colour C b w
        else 0 := by
  classical
  intro words label
  let actual (i : Fin (r + 1)) (j : Fin (f i)) := black (y i j)
  rw [Finset.sum_eq_single actual]
  · rw [ite_eq_left (fun _ _ => rfl)]
    exact hmsosSampledShell_vacuumWord_eq_canonicalColours y black actual
      (fun _ _ => rfl) hEven C b w
  · intro colour _ hne
    rw [ite_eq_right (fun h => hne (funext fun i => funext fun j => (h i j).symm))]
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- Reindex the actual marked increment before estimating its coordinates.
A mask, a half-degree and a colour at each slot fix the Wick family
independently of the positions within the innermost sum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridVacuumRow_sub_eq_colourRows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) (r : ℕ) :
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l =>
      ∑ a, finiteVolumeBBFGridBlack Γ τ (site i) (grid a) * G.eigenvalue j a *
        finiteVolumeBBFGridWhite Γ τ (site l) (grid a)
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let slot (x : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ x)
    let coeff := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K
    let row k := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U k r
    row K - row 0 =
      ∑ mark : Fin (r + 1) → Bool with ∃ i, mark i,
        ∑ k : Fin (r + 1) → Fin d,
          ∑ colour : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool,
            ∑ y : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ],
              ((r + 1).factorial : ℂ)⁻¹ * (∏ i, coeff (mark i, ⟨k i, y i⟩)) *
                if ∀ i t, black (y i t) = colour i t then
                  hmsosSampledShell_vacuumColourCumulant y colour C slot slot
                else 0 := by
  classical
  intro C black slot coeff row
  let W := HmsosSampledShellAbsoluteWord Γ d
  let F (p : Fin (r + 1) → Bool × W) :=
    let words i := List.ofFn (p i).2.2
    let l := firstTreeInputSlotLabel words
    ((r + 1).factorial : ℂ)⁻¹ * (∏ i, coeff (p i)) *
      grassmannScalarPart d (finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words)
        (black ∘ l) (slot ∘ l) (slot ∘ l) (fun _ => 0))
  have hMarked : row K - row 0 = ∑ p : Fin (r + 1) → Bool × W with ∃ i, (p i).1, F p := by
    dsimp only [row]
    rw [hmsosSampledShell_gridVacuumRow_sub_eq_markedCumulants Γ τ grid site G j κ ρ s hρ hs U hU K r]
    apply Finset.sum_congr rfl
    intro p _
    let words i := List.ofFn (p i).2.2
    have hEven : ∀ i, Even ((firstTreeInputWordFamily words).words i).length :=
      firstTreeInputWordFamily_even words (fun i => by
        rw [List.length_ofFn]; exact even_two_mul _)
    dsimp only [F]
    rw [witnessLastMode_wordVacuum_eq_fullSelection C (firstTreeInputWordFamily words) hEven]
  rw [hMarked, Finset.sum_filter, ← (hmsosSampledShell_vacuumWordTuples Γ).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro mark _
  by_cases hm : ∃ i, mark i
  · simp only [hmsosSampledShell_vacuumWordTuples, Equiv.coe_fn_mk, hm, ite_true]
    apply Finset.sum_congr rfl
    intro k _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [F]
    rw [hmsosSampledShell_vacuumScalar_eq_sum_colours y black (fun _ => even_two_mul _),
      Finset.mul_sum]
  · simp only [hmsosSampledShell_vacuumWordTuples, Equiv.coe_fn_mk, hm, ite_false,
      Finset.sum_const_zero]

end TiltedIsing.Impl.Transfer
