-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartDegree
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSiteReadout
import TiltedIsing.Impl.RG.JetKernelOneStepConservation
public import TiltedIsing.Impl.RG.JetKernelOneStepCarrier
import Mathlib.Tactic

/-! # The anchored quotient chart of a selected signed contraction -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The actual signed selected row in the relative Fourier chart. Undo
the surviving leg gauge and account for the prescribed output weight. -/
noncomputable def finiteVolumeBBFSelectedRelativeRow
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (weight : ℂ) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) : ℂ :=
  ((Fintype.card Q[Γ] : ℂ) / weight) *
    (∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (x j))⁻¹ *
    jetKernelOneStepContraction a g K α (Fin.cons 0 x)

/-- The finite Fourier polynomial of the encoded output row is exactly
the complete finite signed contraction tested on the surviving fields.
The row is obtained by anchoring its actual coefficients. -/
theorem finiteVolumeBBFSelectedRelativeRow_polynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {r q n d : ℕ} (hn : n < 2 * d) (weight : ℕ → ℂ) (hw : weight n ≠ 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ t i α x, K i α (fun j => x j + t) = K i α x)
    (hcharge : ∀ l m, g l m ≠ 0 →
      jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0)
    (hKbal : ∀ i α x, ¬ InfraredBalancedLabels (fun j => (α j).1) → K i α x = 0)
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let R := finiteVolumeBBFSelectedRelativeRow Γ τ (weight n) a g K
    finiteVolumeJetRowPolynomial Γ p (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
      (fun v => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor v.1, v.2))
      (fun v => ψ v.1 v.2) weight (finiteVolumeJetRowsOfDegree Γ n R) =
      ∑ α : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 2) → Q[Γ],
        jetKernelOneStepContraction a g K α x •
          ExteriorAlgebra.ιMulti ℂ (n + 2)
            (fun i => finiteVolumeBBFSiteField Γ τ ψ (α i).1 (α i).2 (x i)) := by
  intro τ R
  have hτ : ∀ w z, ‖τ w z‖ = 1 := by
    intro w z
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z * θ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hRn (a' : (Fin (n + 2) → JetLeg)) (x : Fin (n + 1) → Q[Γ]) :
      finiteVolumeJetRowsOfDegree Γ n R n a' x = R a' x := by
    simp [finiteVolumeJetRowsOfDegree]
  have hRbal (k : ℕ) (α : Fin (k + 2) → Fin 4) (hα : ¬ InfraredBalancedLabels α)
      (m : Fin (k + 2) → JetMultiIndex) (x : Fin (k + 1) → Q[Γ]) :
      finiteVolumeJetRowsOfDegree Γ n R k (fun i => (α i, m i)) x = 0 := by
    by_cases hk : k = n
    · subst k
      rw [hRn]
      have hz := jetKernelOneStepContraction_charge_support a heven g
        jetKernelOneStepColorCharge hcharge K
        (fun i α x hn => (jetKernelOneStep_balanced_iff_charge α).mp
          (Classical.byContradiction fun h => hn (hKbal i α x h)))
        (fun i => (α i, m i)) (Fin.cons 0 x)
        (fun h => hα ((jetKernelOneStep_balanced_iff_charge (fun i => (α i, m i))).mpr h))
      simp only [R, finiteVolumeBBFSelectedRelativeRow, hz, mul_zero]
    · simp [finiteVolumeJetRowsOfDegree, Ne.symm hk]
  rw [finiteVolumeJetRowPolynomial_eq_siteWords Γ p θ hθ ψ weight _ hRbal]
  rw [Finset.sum_eq_single n]
  · simp_rw [hRn]
    let T (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :=
      ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => finiteVolumeBBFSiteField Γ τ ψ
        (α i).1 (α i).2 (x i))
    have heq := finiteVolumeJet_selectedRows_anchor a heven g (fun _ _ => 1) hg
      (fun _ _ _ _ => one_mul 1) K
      (fun t i α x => by simp [hK t i α x]) (0 : Fin (n + 2)) T
    change _ = ∑ α : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 2) → Q[Γ],
      jetKernelOneStepContraction a g K α x • T α x
    rw [heq]
    simp only [Finset.prod_const_one, one_smul]
    letI : DecidablePred (fun (x : Fin (n + 2) → Q[Γ]) => x 0 = 0) :=
      fun _ => Classical.propDecidable _
    let e : (Fin (n + 1) → Q[Γ]) ≃ {x : Fin (n + 2) → Q[Γ] // x 0 = 0} :=
      { toFun := fun x => ⟨Fin.cons 0 x, rfl⟩
        invFun := fun x => Fin.tail x.val
        left_inv := by intro x; simp
        right_inv := fun x => Subtype.ext (by
          change Fin.cons 0 (Fin.tail x.val) = x.val
          exact (congrArg (fun v => Fin.cons v (Fin.tail x.val)) x.property.symm).trans
            (Fin.cons_self_tail x.val)) }
    let lequiv := Equiv.arrowProdEquivProdArrow (Fin (n + 2))
      (fun _ => Fin 4) (fun _ => JetMultiIndex)
    rw [← lequiv.symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro α _
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    let F (u : {x : Fin (n + 2) → Q[Γ] // x 0 = 0}) :=
      ∑ t : Q[Γ], jetKernelOneStepContraction a g K (fun i => (α i, m i)) u.val •
        T (fun i => (α i, m i)) (fun j => u.val j + t)
    change _ = ∑ u, F u
    rw [← e.sum_comp F]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [F]
    simp only [← Finset.smul_sum]
    let G := ∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ) (x j)
    let J := jetKernelOneStepContraction a g K (fun i => (α i, m i)) (Fin.cons 0 x)
    change (weight n / (Fintype.card Q[Γ] : ℂ)) • (R (fun i => (α i, m i)) x * G) •
        (∑ t, T (fun i => (α i, m i)) (fun j => (Fin.cons 0 x : Fin (n + 2) → Q[Γ]) j + t)) =
      J • (∑ t, T (fun i => (α i, m i)) (fun j => (Fin.cons 0 x : Fin (n + 2) → Q[Γ]) j + t))
    have hG : G ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      intro hz
      have hg' := finiteVolumeBBFLegGauge_norm Γ τ hτ (α j.succ) (x j)
      simp [hz] at hg'
    have hvol : (Fintype.card Q[Γ] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_smul]
    congr 1
    change weight n / (Fintype.card Q[Γ] : ℂ) *
      (((Fintype.card Q[Γ] : ℂ) / weight n * G⁻¹ * J) * G) = J
    field_simp [hw, hvol, hG]
  · intro k _ hk
    simp [finiteVolumeJetRowsOfDegree, Ne.symm hk]
  · simp [hn]

/-- The same relative row has exactly the geometric weighted norm of
the signed contraction, with only the explicit volume normalization.
The phase change introduces no loss in any degree. -/
theorem finiteVolumeBBFSelectedRelativeRow_chart_norm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (weight : ℂ) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ) :
    ‖finiteVolumeJetChartOfDegree Γ κ ρ s hρ hs n
      (finiteVolumeBBFSelectedRelativeRow Γ τ weight a g K)‖ =
      ‖(Fintype.card Q[Γ] : ℂ) / weight‖ *
        ∑ α : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 1) → Q[Γ],
          finiteVolumeJetChartWeight Γ κ ρ s ⟨n, α, x⟩ *
            ‖jetKernelOneStepContraction a g K α (Fin.cons 0 x)‖ := by
  rw [finiteVolumeJetChartOfDegree_norm]
  simp only [finiteVolumeBBFSelectedRelativeRow, norm_mul, norm_inv, norm_prod,
    finiteVolumeBBFLegGauge_norm Γ τ hτ, Finset.prod_const_one, inv_one, mul_one,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro x _
  ring

end TiltedIsing.Impl.RG
