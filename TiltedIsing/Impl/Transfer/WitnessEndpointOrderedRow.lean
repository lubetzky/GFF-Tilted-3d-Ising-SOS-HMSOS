-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
import TiltedIsing.Impl.Transfer.WitnessEndpointMarkedRow
import Mathlib.Tactic

/-! # Exterior ordering and boundary phases for an absolute marked row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- The absolute marked row uses the same colour character as the
finite-volume shell input. Its argument is the displacement from the
chosen representative, including periods crossing a fundamental seam. -/
@[expose] noncomputable def witnessEndpointFlavourPhase
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (a : JetLeg) :
    AddChar (ℤ × ℤ) ℂ :=
  let τ := finiteVolumeBBFFlavorTwist p θ (infraredLabelFlavor a.1)
  if a.1.val % 2 = 0 then τ⁻¹ else τ

/-- The full flavour and colour gauge preserves the absolute mass. -/
theorem witnessEndpointFlavourPhase_norm
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (a : JetLeg) (x : ℤ × ℤ) :
    ‖witnessEndpointFlavourPhase p θ a x‖ = 1 := by
  let w := infraredLabelFlavor a.1
  have hτ : ‖finiteVolumeBBFFlavorTwist p θ w x‖ = 1 := by
    rw [show finiteVolumeBBFFlavorTwist p θ w x =
      finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x from rfl,
      norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  dsimp only [witnessEndpointFlavourPhase]
  split_ifs
  · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
  · exact hτ

/-- Moving a charged shifted-grid field from its representative
to a period-equivalent lift multiplies its Fourier test by the phase
in the marked row, independently of the quotient Fourier index. -/
theorem witnessEndpoint_gridPhase_change
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (a : JetLeg) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ)
    (base lift : ℤ × ℤ) (hγ : lift - base ∈ Γ) :
    let q := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p θ)
      (infraredLabelFlavor a.1, χ)
    finiteVolumeJetChargeCharacter a.1 q lift =
      witnessEndpointFlavourPhase p θ a (lift - base) * finiteVolumeJetChargeCharacter a.1 q base := by
  intro q
  let τ := finiteVolumeBBFFlavorTwist p θ (infraredLabelFlavor a.1)
  have hτ (x : ℤ × ℤ) : ‖τ x‖ = 1 := by
    change ‖_ * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hperiod := finiteVolumeJetChargeCharacter_grid_period Γ τ hτ χ a.1 ⟨lift - base, hγ⟩
  change finiteVolumeJetChargeCharacter a.1 q (lift - base) =
    (if a.1.val % 2 = 0 then (τ (lift - base))⁻¹ else τ (lift - base)) at hperiod
  have hphase : finiteVolumeJetChargeCharacter a.1 q (lift - base) =
      witnessEndpointFlavourPhase p θ a (lift - base) := by
    rw [hperiod, witnessEndpointFlavourPhase]
    split_ifs
    · rw [AddChar.inv_apply']
    · rfl
  conv_lhs => rw [← sub_add_cancel lift base]
  rw [AddChar.map_add_eq_mul, hphase]

/-- Reordering a marked basis support multiplies its coefficient by
the sign of the same permutation as the exterior word. The product of
coefficient and word is unchanged, including in degree zero. -/
theorem witnessEndpoint_orderedAtom {d m : ℕ} (S : Finset (Fin (2 * d)))
    (hS : S.card = m) (π : Equiv.Perm (Fin m)) (a : ℂ) :
    ((π.sign : ℂ) * a) • ExteriorAlgebra.ιMulti ℂ m
      (fun j => (Pi.basisFun ℂ (Fin (2 * d))) (S.orderEmbOfFin hS (π j))) =
      a • monomialBasis d S := by
  let v := fun j : Fin m => (Pi.basisFun ℂ (Fin (2 * d))) (S.orderEmbOfFin hS j)
  have hv : ExteriorAlgebra.ιMulti ℂ m v = monomialBasis d S := by
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ hS]
    rfl
  change ((π.sign : ℂ) * a) • ExteriorAlgebra.ιMulti ℂ m (v ∘ π) = _
  rw [AlternatingMap.map_perm, hv]
  rcases Int.units_eq_one_or π.sign with h | h
  · simp [h]
  · simp [h, Units.smul_def]

/-- Collect ordered marked atoms above a single flavour-labelled quotient
word. Each support carries its own permutation, and the character is
evaluated against that atom's representatives. Reordering and gauging
preserve its absolute budget (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_orderedRow_hasSum
    {I : Type*} [Fintype I] {m : ℕ} (Γ : AddSubgroup (ℤ × ℤ))
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (label : I → Fin m → JetLeg) (base lift : I → Fin m → ℤ × ℤ)
    (π : I → Equiv.Perm (Fin m)) (amplitude : I → ℂ)
    (z : Fin m → JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
    let project := fun (v : Fin m → JetLeg × (ℤ × ℤ)) j => ((v j).1, ((v j).2 : (ℤ × ℤ) ⧸ Γ))
    let atom := fun i j => (label i (π i j), lift i (π i j))
    let phase := fun i (v : Fin m → JetLeg × (ℤ × ℤ)) =>
      ∏ j, witnessEndpointFlavourPhase p θ (label i (π i j))
        ((v j).2 - base i (π i j))
    let F := fun y : {y // project y = z} =>
      ∑ i, phase i y.val * (if y.val = atom i then ((π i).sign : ℂ) * amplitude i else 0)
    HasSum F (∑ i, if project (atom i) = z then
      ((π i).sign : ℂ) * ((∏ j, witnessEndpointFlavourPhase p θ (label i j)
        (lift i j - base i j)) * amplitude i) else 0) ∧
      Summable (fun y => ‖F y‖) ∧
      (∑' y, ‖F y‖) ≤ ∑ i, if project (atom i) = z then ‖amplitude i‖ else 0 := by
  intro project atom phase F
  have h := witnessEndpoint_markedRow_hasSum project atom
    (fun i => ((π i).sign : ℂ) * amplitude i) phase z
  have hphase (i : I) : phase i (atom i) =
      ∏ j, witnessEndpointFlavourPhase p θ (label i j) (lift i j - base i j) := by
    exact Equiv.prod_comp (π i)
      (fun j => witnessEndpointFlavourPhase p θ (label i j) (lift i j - base i j))
  have hnorm (i : I) : ‖phase i (atom i) * (((π i).sign : ℂ) * amplitude i)‖ =
      ‖amplitude i‖ := by
    rw [hphase, norm_mul, norm_mul, norm_prod]
    simp only [witnessEndpointFlavourPhase_norm p θ hθ, Finset.prod_const_one, one_mul]
    rcases Int.units_eq_one_or (π i).sign with hsign | hsign <;> simp [hsign]
  rcases h with ⟨hsum, habs, hle⟩
  have hrow (y : {y // project y = z}) :
      F y = ∑ i, phase i y.val * @ite ℂ (y.val = atom i) (Classical.propDecidable _)
        (((π i).sign : ℂ) * amplitude i) 0 := by
    dsimp only [F]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : y.val = atom i <;> simp [e]
  have htotal :
      (∑ i, @ite ℂ (project (atom i) = z) (Classical.propDecidable _)
        (phase i (atom i) * (((π i).sign : ℂ) * amplitude i)) 0) =
      ∑ i, if project (atom i) = z then
        ((π i).sign : ℂ) * ((∏ j, witnessEndpointFlavourPhase p θ (label i j)
          (lift i j - base i j)) * amplitude i) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hphase]
    split_ifs <;> ring
  refine ⟨htotal ▸ hsum.congr_fun hrow, ?_, ?_⟩
  · simpa only [hrow] using habs
  · simpa only [hrow, hnorm] using hle

end TiltedIsing.Impl.Transfer
