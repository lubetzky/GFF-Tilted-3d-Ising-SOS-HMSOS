-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrderReadout
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLogReindex
import Mathlib.Tactic

/-! # The signed vacuum sector of the shifted-grid shell logarithm -/

public section

open Classical

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The only selection with no retained fields. -/
@[expose] def referenceVacuumSelection {r : ℕ} (f : Fin r → ℕ) :
    JetKernelOneStepSelections (fun i => f i + 2) (fun _ => 0) :=
  fun _ => ⟨∅, Finset.card_empty⟩

/-- The signed contribution of one complete degree vector to the finite
vacuum. The scalar extraction keeps the original word and log factorials
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def coefficientRgReferenceVacuumDegree
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) {m r : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (f : Fin (r + 1) → ℕ)
    (u : FiniteVolumeJetChart Γ) : ℂ :=
  ∑ color, ∑ y, grassmannScalarPart 0
    (finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w
      (fun _ => (0 : GeneratorSpace 0)) f (fun _ => u)
      (referenceVacuumSelection f) color y)

private theorem referenceVacuumSelection_unique {r : ℕ} (f : Fin r → ℕ)
    (S : JetKernelOneStepSelections (fun i => f i + 2) (fun _ => 0)) :
    S = referenceVacuumSelection f := by
  funext i
  apply Subtype.ext
  exact Finset.card_eq_zero.mp (S i).property

private theorem referenceVacuumChoice_scalar {r N m d e : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) (v : Fin N → GeneratorSpace d) (v' : Fin N → GeneratorSpace e) :
    grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C a role h b w v) =
      grassmannScalarPart e (finiteVolumeBBFChoicePolynomial C a role h b w v') := by
  by_cases hz : firstTreeRoleCount role .external = 0
  · have hzero {n k : ℕ} (hn : n = 0) (x : Fin n → GeneratorSpace k) :
        ExteriorAlgebra.ιMulti ℂ n x = 1 := by
      subst n
      exact ExteriorAlgebra.ιMulti_zero_apply x
    simp only [finiteVolumeBBFChoicePolynomial, hzero hz, grassmannScalarPart_eq_augmentation,
      AlgHom.toLinearMap_apply, map_smul, map_one, smul_eq_mul, mul_one]
  · rw [finiteVolumeBBFChoicePolynomial_vacuum_eq_zero C a role h b w v hz,
      finiteVolumeBBFChoicePolynomial_vacuum_eq_zero C a role h b w v' hz]

private theorem referenceVacuumSelection_scalar {r m d : ℕ}
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace d)
    (f e : Fin (r + 1) → ℕ) (u : FiniteVolumeJetChart Γ)
    (S : JetKernelOneStepSelections (fun i => f i + 2) e)
    (color : (i : Fin (r + 1)) → Fin (f i + 2) → Bool)
    (y : (i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × Q[Γ]) :
    grassmannScalarPart d (finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w v
      f (fun _ => u) S color y) =
    if e = 0 then grassmannScalarPart 0
      (finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w (fun _ => 0)
        f (fun _ => u) S color y) else 0 := by
  let role := jetKernelOneStepInputRole S
    (fun i j => jetKernelOneStepColorRepresentative (color i j))
  by_cases he : e = 0
  · simp only [ite_eq_left he, finiteVolumeBBFSelectionPolynomial, map_smul]
    split_ifs with hb
    · rw [referenceVacuumChoice_scalar C _ _ hb]
    · rw [map_zero, map_zero]
  · rw [ite_eq_right he]
    have hf : firstTreeRoleCount role .external ≠ 0 := by
      rw [jetKernelOneStepInputRole_external_count]
      intro hz
      exact he (funext fun i => (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Nat.zero_le (e j))).mp hz i (Finset.mem_univ _))
    simp only [finiteVolumeBBFSelectionPolynomial, map_smul]
    split_ifs with hb
    · rw [finiteVolumeBBFChoicePolynomial_vacuum_eq_zero C _ role hb _ _ _ hf, smul_zero]
    · rw [map_zero, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The scalar of the actual shifted-grid log is the sum over original
degree vectors of the completely integrated selections. The covariance
is the original Fourier covariance transferred to unit-pairing coordinates,
and the identity holds for any retained substitution
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceGridVacuum_eq_sum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s cΓ : ℝ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (u : FiniteVolumeJetChart Γ)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0) (r : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let U := finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s)
    let a := Fintype.equivFin (JetLeg × Q[Γ])
    let C := Matrix.of (fun i j =>
      let l := a.symm i
      let m := a.symm j
      ((cΓ * s * s ^ (l.1.2.order + m.1.2.order) : ℝ) : ℂ) * U l m)
    grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ grid g) P
      (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u) (r + 1)) =
      ∑ f : Fin (r + 1) → Fin (2 * d),
        coefficientRgReferenceVacuumDegree Γ τ κ ρ s C a a (fun i => (f i).val) u := by
  intro τ U a C
  let K := finiteVolumeJetChartDecode Γ κ ρ s u
  let weight (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
  let B i j := finiteVolumeBBFGridBlack Γ τ (site i) (grid j)
  let W i j := finiteVolumeBBFGridWhite Γ τ (site i) (grid j)
  let M := firstStepGaussianLinearGeneratorMap B W
  let ξ := fun l => site.symm (finiteVolumeBBFSiteLeg Γ l)
  let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
  let v := (P.comp M) ∘ fun l => if black l then blackVector (ξ l) else whiteVector (ξ l)
  let C' := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
  have hK k (α : Fin (k + 2) → Fin 4) (hα : ¬ InfraredBalancedLabels α)
      (m : Fin (k + 2) → JetMultiIndex) x :
      K k (fun i => (α i, m i)) x = 0 := hu k _ hα x
  have hlog := finiteVolumeBBFOrderPolynomial_eq_chartLogCoefficient Γ p θ hθ
    g grid site P weight K hK r
  change finiteVolumeBBFOrderPolynomial C' (finiteVolumeBBFSiteWord (d := d))
    (finiteVolumeBBFSiteWordCoefficient Γ τ K weight) black ξ ξ v r =
      finiteVolumeBBFGridLogCoefficient (finiteVolumeBBFGridCovariance Γ τ grid g) P
        (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u) (r + 1) at hlog
  have hcov (l z : JetLeg × Q[Γ]) (hl : black l = true) (hz : black z = false) :
      C (a l) (a z) = C' (ξ l) (ξ z) := by
    have hb : l.1.1.val % 2 = 0 := of_decide_eq_true hl
    have hw : z.1.1.val % 2 = 1 := by
      have hn : z.1.1.val % 2 ≠ 0 := of_decide_eq_false hz
      omega
    simp only [C, C', Matrix.of_apply, Equiv.symm_apply_apply, ξ, site.apply_symm_apply]
    exact (finiteVolumeBBFGridPairing_eq_scaled_unit Γ τ g s (cΓ * s)
      hs (mul_pos hcΓ hs) l z hb hw).symm
  rw [← hlog, ← orderPolynomial_congr_covariance C C' _ _ black a a ξ ξ v r hcov]
  have hsel := siteOrder_eq_selectionBlocks Γ τ κ ρ s C a a v u hu (r := r)
  dsimp only at hsel
  rw [hsel, map_sum]
  apply Finset.sum_congr rfl
  intro f _
  simp only [map_sum]
  let e₀ : {e // e ∈ Fintype.piFinset
      (fun i : Fin (r + 1) => Finset.range ((f i).val + 2 + 1))} :=
    ⟨0, Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr (by simp))⟩
  rw [Finset.sum_eq_single e₀]
  · let : Unique (JetKernelOneStepSelections (fun i => (f i).val + 2) (fun _ => 0)) :=
      { default := referenceVacuumSelection (fun i => (f i).val)
        uniq := referenceVacuumSelection_unique (fun i => (f i).val) }
    change (∑ S : JetKernelOneStepSelections (fun i => (f i).val + 2) (fun _ => 0),
        ∑ color, ∑ y, grassmannScalarPart d
          (finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C a a v _ _ S color y)) = _
    rw [Fintype.sum_unique]
    unfold coefficientRgReferenceVacuumDegree
    apply Finset.sum_congr rfl
    intro color _
    apply Finset.sum_congr rfl
    intro y _
    change grassmannScalarPart d (finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C a a v
      (fun i => (f i).val) (fun _ => u) (referenceVacuumSelection _) color y) = _
    have h := referenceVacuumSelection_scalar Γ τ κ ρ s C a a v
      (fun i => (f i).val) 0 u (referenceVacuumSelection _) color y
    rw [ite_eq_left (rfl : (0 : Fin (r + 1) → ℕ) = 0)] at h
    exact h
  · intro b _ hb
    have hn : b.val ≠ 0 := fun he => hb (Subtype.ext he)
    refine Finset.sum_eq_zero (fun S _ => Finset.sum_eq_zero (fun color _ =>
      Finset.sum_eq_zero (fun y _ => ?_)))
    simpa only [ite_eq_right hn] using
      referenceVacuumSelection_scalar Γ τ κ ρ s C a a v (fun i => (f i).val) b.val u S color y
  · simp

end TiltedIsing.Impl.RG
