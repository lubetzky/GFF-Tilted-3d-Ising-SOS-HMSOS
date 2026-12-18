-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOccurrenceSum
import Mathlib.Tactic

/-! # Finite Fourier readout of the quotient site words -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The surviving Fourier field of one quotient site and jet. The vector
table can encode the slow support and the prescribed field rescaling. -/
noncomputable def finiteVolumeBBFSiteField
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d : ℕ}
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d)
    (α : Fin 4) (m : JetMultiIndex) (x : Q[Γ]) : GeneratorSpace d :=
  ∑ χ : AddChar Q[Γ] ℂ,
    (jetLegMultiplier α m (finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor α, χ)) *
      finiteVolumeBBFCharge α χ x) • ψ α χ

/-- The origin-averaged site word has one term per conserved Fourier
word. On a balanced input the projection agrees with physical momentum
conservation in the original twisted lattice, including both flavours. -/
theorem finiteVolumeBBFSiteWord_origin_sum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {n d : ℕ} (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d)
    (α : Fin n → Fin 4) (hbal : InfraredBalancedLabels α)
    (m : Fin n → JetMultiIndex) (x : Fin n → Q[Γ]) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let q (χ : Fin n → AddChar Q[Γ] ℂ) i :=
      finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α i), χ i)
    (∑ t : Q[Γ], ExteriorAlgebra.ιMulti ℂ n
      (fun i => finiteVolumeBBFSiteField Γ τ ψ (α i) (m i) (x i + t))) =
      ∑ χ : Fin n → AddChar Q[Γ] ℂ,
        if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α (q χ) i) then
          ((Fintype.card Q[Γ] : ℂ) *
            (∏ i, finiteVolumeBBFCharge (α i) (χ i) (x i)) *
            jetWordMultiplier α m (q χ)) •
            ExteriorAlgebra.ιMulti ℂ n (fun i => ψ (α i) (χ i))
        else 0 := by
  intro τ q
  let f := (ExteriorAlgebra.ιMulti ℂ n (M := GeneratorSpace d)).toMultilinearMap
  let H (χ : Fin n → AddChar Q[Γ] ℂ) i := finiteVolumeBBFCharge (α i) (χ i)
  have hword (t : Q[Γ]) :
      ExteriorAlgebra.ιMulti ℂ n (fun i => finiteVolumeBBFSiteField Γ τ ψ (α i) (m i) (x i + t)) =
        ∑ χ : Fin n → AddChar Q[Γ] ℂ, jetWordMultiplier α m (q χ) •
          (∏ i, H χ i (x i + t)) • ExteriorAlgebra.ιMulti ℂ n (fun i => ψ (α i) (χ i)) := by
    change f (fun i => ∑ χ : AddChar Q[Γ] ℂ,
      (jetLegMultiplier (α i) (m i)
        (finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α i), χ)) *
        finiteVolumeBBFCharge (α i) χ (x i + t)) • ψ (α i) χ) = _
    rw [f.map_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [f.map_smul_univ, Finset.prod_mul_distrib, mul_smul]
    rfl
  simp_rw [hword]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  rw [← Finset.smul_sum]
  have hsum := finiteVolumeJet_anchor_character_sum (H χ) (fun _ => 1) x
    (ExteriorAlgebra.ιMulti ℂ n (fun i => ψ (α i) (χ i)))
  simp only [AddChar.one_apply, Finset.prod_const_one, one_mul] at hsum
  have hcons : (∏ i, H χ i) = 1 ↔
      InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α (q χ) i) :=
    finiteVolumeBBFGrid_product_eq_one_iff Γ p θ hθ α χ hbal
  rw [hsum]
  by_cases h : (∏ i, H χ i) = 1
  · rw [ite_eq_left h, ite_eq_left (hcons.mp h), ← mul_smul,
      mul_comm (jetWordMultiplier α m (q χ))]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hcons.mpr h')), smul_zero]

/-- The relative row readout at a balanced flavour word is the complete
finite site-word sum. This includes all jet labels and all quotient
positions at the given degree. The factor is exactly the number of
possible origins of the original vertex. -/
theorem finiteVolumeBBFSiteRows_eq_orderedSymbol
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d)
    (K : FiniteVolumeJetRows Γ) (n : ℕ) (α : Fin (n + 2) → Fin 4)
    (hbal : InfraredBalancedLabels α) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let q (χ : Fin (n + 2) → AddChar Q[Γ] ℂ) i :=
      finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α i), χ i)
    (∑ m : Fin (n + 2) → JetMultiIndex, ∑ x : Fin (n + 1) → Q[Γ],
      (K n (fun i => (α i, m i)) x * ∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ) (x j)) •
        ∑ t : Q[Γ], ExteriorAlgebra.ιMulti ℂ (n + 2)
          (fun i => finiteVolumeBBFSiteField Γ τ ψ (α i) (m i) ((Fin.cons 0 x : Fin (n + 2) → Q[Γ]) i + t))) =
    ∑ χ : Fin (n + 2) → AddChar Q[Γ] ℂ,
      if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α (q χ) i) then
        ((Fintype.card Q[Γ] : ℂ) * finiteVolumeJetRowSymbol Γ K n α (q χ)) •
          ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => ψ (α i) (χ i))
      else 0 := by
  intro τ q
  have hτ : ∀ w z, ‖τ w z‖ = 1 := by
    intro w z
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z * θ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  let G (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ]) :=
    K n (fun i => (α i, m i)) x * ∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ) (x j)
  let F (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ])
      (χ : Fin (n + 2) → AddChar Q[Γ] ℂ) :=
    G m x • (if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α (q χ) i)
      then ((Fintype.card Q[Γ] : ℂ) *
        (∏ j, finiteVolumeBBFCharge (α j.succ) (χ j.succ) (x j)) *
        jetWordMultiplier α m (q χ)) •
          ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => ψ (α i) (χ i))
      else 0)
  calc
    _ = ∑ m, ∑ x, ∑ χ, F m x χ := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro x _
      rw [finiteVolumeBBFSiteWord_origin_sum Γ p θ hθ ψ α hbal, Finset.smul_sum]
      have htail (χ : Fin (n + 2) → AddChar Q[Γ] ℂ) :
          (∏ i, finiteVolumeBBFCharge (α i) (χ i) ((Fin.cons 0 x : Fin (n + 2) → Q[Γ]) i)) =
            ∏ j, finiteVolumeBBFCharge (α j.succ) (χ j.succ) (x j) := by
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, AddChar.map_zero_eq_one, one_mul]
      simp_rw [htail]
      rfl
    _ = ∑ m, ∑ χ, ∑ x, F m x χ := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ χ, ∑ m, ∑ x, F m x χ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      by_cases h : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α (q χ) i)
      · rw [ite_eq_left h, finiteVolumeJetRowSymbol_eq_gauged Γ τ hτ K n α χ]
        simp only [F, ite_eq_left h, ← mul_smul, Finset.mul_sum, Finset.sum_mul,
          Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        dsimp only [G]
        ring
      · simp [F, h]

/-- The finite mode polynomial of an entire balanced quotient chart
can be evaluated as a sum of site words. All label, position and
origin sums are finite at every degree, including the engineering
and arity weight carried by the polynomial. -/
theorem finiteVolumeJetRowPolynomial_eq_siteWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d)
    (weight : ℕ → ℂ) (K : FiniteVolumeJetRows Γ)
    (hK : ∀ n (α : Fin (n + 2) → Fin 4), ¬ InfraredBalancedLabels α →
      ∀ (m : Fin (n + 2) → JetMultiIndex) x, K n (fun i => (α i, m i)) x = 0) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    finiteVolumeJetRowPolynomial Γ p
      (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
      (fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2))
      (fun a => ψ a.1 a.2) weight K =
      ∑ n ∈ Finset.range (2 * d), ∑ α : Fin (n + 2) → Fin 4,
        (weight n / (Fintype.card Q[Γ] : ℂ)) •
          ∑ m : Fin (n + 2) → JetMultiIndex, ∑ x : Fin (n + 1) → Q[Γ],
            (K n (fun i => (α i, m i)) x * ∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ) (x j)) •
              ∑ t : Q[Γ], ExteriorAlgebra.ιMulti ℂ (n + 2)
                (fun i => finiteVolumeBBFSiteField Γ τ ψ (α i) (m i)
                  ((Fin.cons 0 x : Fin (n + 2) → Q[Γ]) i + t)) := by
  intro τ
  have hcard : (Fintype.card Q[Γ] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold finiteVolumeJetRowPolynomial
  apply Finset.sum_congr rfl
  intro n _
  let e := Equiv.arrowProdEquivProdArrow (Fin (n + 2)) (fun _ => Fin 4) (fun _ => AddChar Q[Γ] ℂ)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  let q (χ : Fin (n + 2) → AddChar Q[Γ] ℂ) i :=
    finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α i), χ i)
  change (∑ χ : Fin (n + 2) → AddChar Q[Γ] ℂ,
    if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α (q χ) i) then
      (weight n * finiteVolumeJetRowSymbol Γ K n α (q χ)) •
        ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => ψ (α i) (χ i))
    else 0) = _
  by_cases hbal : InfraredBalancedLabels α
  · rw [finiteVolumeBBFSiteRows_eq_orderedSymbol Γ p θ hθ ψ K n α hbal, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hc : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α (q χ) i)
    · rw [ite_eq_left hc, ite_eq_left hc, ← mul_smul]
      congr 1
      field_simp [hcard]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc, smul_zero]
  · have hz u : finiteVolumeJetRowSymbol Γ K n α u = 0 := by
      simp [finiteVolumeJetRowSymbol, hK n α hbal]
    simp [hz, hK n α hbal]

end TiltedIsing.Impl.RG
