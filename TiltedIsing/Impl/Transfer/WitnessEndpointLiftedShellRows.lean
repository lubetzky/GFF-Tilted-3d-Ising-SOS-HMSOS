-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointLiftedShellAtoms
public import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridFields
import Mathlib.Tactic

/-! # Periodizing the ordered marked atoms on the shell lattice -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

private theorem atom_phase_eq {I : Type*} [Fintype I]
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : I → AddChar Γ ℂ) (base lift : I → ℤ × ℤ)
    (h : ∀ i, (lift i : (ℤ × ℤ) ⧸ Γ) = (base i : (ℤ × ℤ) ⧸ Γ))
    (amp : ℂ) :
    (∑' γ : I → Γ, (∏ i, τ i (γ i)) *
        (if (fun i => base i + (γ i : ℤ × ℤ)) = lift then amp else 0)) =
      (∏ i, τ i ⟨lift i - base i, QuotientAddGroup.eq_iff_sub_mem.mp (h i)⟩) * amp := by
  let γ (i : I) : Γ := ⟨lift i - base i, QuotientAddGroup.eq_iff_sub_mem.mp (h i)⟩
  have he : (fun i => base i + (γ i : ℤ × ℤ)) = lift := by
    funext i
    change base i + (lift i - base i) = lift i
    abel
  rw [tsum_eq_single γ]
  · rw [ite_eq_left he]
  · intro δ hδ
    refine mul_eq_zero_of_right _ (ite_eq_right fun e => hδ ?_)
    funext i
    exact Subtype.ext (add_left_cancel ((congrFun e i).trans (congrFun he i).symm))

/-- The ordered phase-corrected shell atoms project to the physical
support coefficients. Their weighted mass includes the absolute
marked pivot relative to the anchor on the reflected mode lattice
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_modeShellAtoms_of_anchoredNorm
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2*d) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (Q : Algebra d) (a c₀ c₁ κ ℓ s : ℝ)
    (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀) (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a) :
    let Γ := torusFirstStepModePeriodLattice T
    let e := torusFirstStepModeQuotientEquiv T
    let R := torusFirstStepModeCoordinates
    let label (j : Fin (2*d)) (ω : Fin 2) : JetLeg :=
      (if (out j).2 then jetWhiteLabel ω else jetBlackLabel ω, JetMultiIndex.zero)
    let coeff := fun S => (monomialBasis d).coord S Q
    ∃ (lift : ∀ S : Finset (Fin (2*d)), S → ℤ × ℤ)
      (amp : ∀ S : Finset (Fin (2*d)), (S → Fin 2) → ℂ),
      (∀ S j, (lift S j : (ℤ × ℤ) ⧸ Γ) = e (out j.val).1) ∧
      (∀ (S : Finset (Fin (2*d))) (ω : S → Fin 2), (∏ j : S, witnessEndpointFlavourPhase p θ
          (label j.val (ω j)) (lift S j - R (base j.val))) * amp S ω = coeff S) ∧
      ∀ pivot : ∀ S : {S : Finset (Fin (2*d)) // S.Nonempty}, S.val,
        ‖coeff ∅‖ + ∑ S : {S : Finset (Fin (2*d)) // S.Nonempty},
          ∑ ω : S.val → Fin 2, ‖amp S.val ω‖ * c₁ ^ S.val.card *
            (jetPositionWeight (κ + ℓ) s (fun j : Fin S.val.card =>
              lift S.val (S.val.orderIsoOfFin rfl j) - lift S.val (pivot S)) *
              jetKernelOneStepLineWeight κ s (R r - lift S.val (pivot S))) ≤
          singleInsertionNorm out a c₀ x Q := by
  intro Γ e R label coeff
  let Λ := rgPeriodLattice T.basis
  let τ (j : Fin (2*d)) (ω : Fin 2) :=
    (witnessEndpointFlavourPhase p θ (label j ω)).compAddMonoidHom (R.toAddMonoidHom.comp Λ.subtype)
  have hτ (j : Fin (2*d)) (ω : Fin 2) (γ : Λ) : ‖τ j ω γ‖ = 1 :=
    witnessEndpointFlavourPhase_norm p θ hθ _ _
  obtain ⟨f, amp, hf, hsum, hmass⟩ :=
    witnessEndpoint_liftedShellAtoms_of_anchoredNorm out x r hr base hbase τ hτ
      Q a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs ha
  let site (S : Finset (Fin (2*d))) (j : S) : {v // v ∈ insert x (S.image out)} :=
    ⟨out j.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem out j.property)⟩
  let lift (S : Finset (Fin (2*d))) (j : S) := R (f S (site S j))
  refine ⟨lift, amp, ?_, ?_, ?_⟩
  · intro S j
    rw [← torusFirstStepModeQuotientEquiv_mk T, (hf S).2]
  · intro S ω
    have h (j : ↥S) : (f S (site S j) : HexCoord ⧸ Λ) = (base j.val : HexCoord ⧸ Λ) :=
      ((hf S).2 (site S j)).trans (hbase j.val).symm
    have hp := (atom_phase_eq Λ (fun j : ↥S => τ j.val (ω j))
      (fun j : ↥S => base j.val) (fun j : ↥S => f S (site S j)) h (amp S ω)).symm.trans (hsum S ω)
    simpa only [τ, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
      AddSubgroup.subtype_apply, AddEquiv.coe_toAddMonoidHom, map_sub, lift] using hp
  · intro pivot
    let pick (S : Finset (Fin (2*d))) : {v // v ∈ insert x (S.image out)} :=
      if h : S.Nonempty then site S (pivot ⟨S, h⟩) else ⟨x, Finset.mem_insert_self _ _⟩
    refine le_trans (le_of_eq ?_) (hmass pick)
    apply congrArg (‖coeff ∅‖ + ·)
    let F (S : Finset (Fin (2*d))) := ∑ ω : S → Fin 2, ‖amp S ω‖ * c₁ ^ S.card *
      (jetPositionWeight (κ + ℓ) s (fun j : Fin S.card =>
        f S (site S (S.orderIsoOfFin rfl j)) - f S (pick S)) *
        jetKernelOneStepLineWeight κ s (r - f S (pick S)))
    have he : ∀ S : Finset (Fin (2*d)), S ∈ Finset.univ.erase ∅ ↔ S.Nonempty := by
      simp [Finset.nonempty_iff_ne_empty]
    change _ = ∑ S ∈ Finset.univ.erase ∅, F S
    calc
      _ = ∑ S : {S : Finset (Fin (2*d)) // S.Nonempty}, F S.val := by
        apply Finset.sum_congr rfl
        intro S _
        unfold F
        apply Finset.sum_congr rfl
        intro ω _
        simp only [pick, dite_eq_left S.property, lift]
        exact congrArg (‖amp S.val ω‖ * c₁ ^ S.val.card * ·)
          (witnessEndpoint_modeCoordinates_shellSpatialWeights _ _ _ κ ℓ s)
      _ = _ := (Finset.sum_subtype _ he F).symm

end TiltedIsing.Impl.Transfer
