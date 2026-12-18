-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointShellSpatialReserve
import Mathlib.Tactic

/-! # The marked row mass before the first infrared shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

/-- Use the same charged lifts for recovering the original endpoint
coefficients and for the first-shell diameter and pivot costs. All flavour assignments
use the same spatial lifts. Summing
two possible flavours at each slot uses the degree reserve
(2,c_{mathrm{shell}}le c_{mathrm{input}}). The scalar is carried
separately, even when every nonconstant row is empty (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_liftedShellAtoms_of_anchoredNorm
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2*d) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (τ : Fin (2*d) → Fin 2 → AddChar (rgPeriodLattice T.basis) ℂ)
    (hτ : ∀ j ω γ, ‖τ j ω γ‖ = 1) (Q : Algebra d) (a c₀ c₁ κ ℓ s : ℝ)
    (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀) (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a) :
    let carrier := fun S : Finset (Fin (2*d)) => {v // v ∈ insert x (S.image out)}
    let root : ∀ S, carrier S := fun _ => ⟨x, Finset.mem_insert_self _ _⟩
    let site : ∀ (S : Finset (Fin (2*d))), S → carrier S := fun _ j =>
      ⟨out j.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem out j.property)⟩
    let coeff := fun S => (monomialBasis d).coord S Q
    ∃ (f : ∀ S, carrier S → HexCoord) (amp : ∀ S : Finset (Fin (2*d)), (S → Fin 2) → ℂ),
      (∀ S, f S (root S) = r ∧ ∀ v, (f S v : HexCoord ⧸ rgPeriodLattice T.basis) = v.val.1) ∧
      (∀ (S : Finset (Fin (2*d))) (ω : S → Fin 2),
        (∑' γ : S → rgPeriodLattice T.basis, (∏ j : S, τ j.val (ω j) (γ j)) *
        (if (fun j : S => base j.val + (γ j : HexCoord)) = (fun j : S => f S (site S j)) then
          amp S ω else 0)) = coeff S) ∧
      ∀ pivot : ∀ S, carrier S,
        ‖coeff ∅‖ + ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2*d)))).erase ∅,
          ∑ ω : S → Fin 2, ‖amp S ω‖ * c₁ ^ S.card *
            (jetPositionWeight (κ + ℓ) s (fun j =>
              f S (site S (S.orderIsoOfFin rfl j)) - f S (pivot S)) *
              jetKernelOneStepLineWeight κ s (r - f S (pivot S))) ≤
          singleInsertionNorm out a c₀ x Q := by
  intro carrier root site coeff
  let Γ := rgPeriodLattice T.basis
  obtain ⟨G, f, refAmp, htrees, hperiod, hnorm⟩ :=
    witnessEndpoint_planarLift_norm_eq out x r hr base hbase
      (fun _ => (1 : AddChar Γ ℂ)) (fun _ _ => by simp) Q a c₀
  have href (S : Finset (Fin (2*d))) : refAmp S = coeff S := by
    let shift (j : S) : Γ := ⟨f S (site S j) - base j.val,
      QuotientAddGroup.eq_iff_sub_mem.mp (((htrees S).2.2 (site S j)).trans (hbase j.val).symm)⟩
    have hshift : (fun j : S => base j.val + (shift j : HexCoord)) =
        fun j : S => f S (site S j) := by
      funext j
      change base j.val + (f S (site S j) - base j.val) = _
      abel
    have h := hperiod S
    change (∑' γ : S → Γ, (∏ j : S, (1 : AddChar Γ ℂ) (γ j)) *
      (if (fun j : S => base j.val + (γ j : HexCoord)) = (fun j : S => f S (site S j))
        then refAmp S else 0)) = coeff S at h
    rw [tsum_eq_single shift] at h
    · simpa only [AddChar.one_apply, Finset.prod_const_one, one_mul, hshift, ite_true] using h
    · intro γ hγ
      have hne : (fun j : S => base j.val + (γ j : HexCoord)) ≠
          (fun j : S => f S (site S j)) := by
        intro he
        apply hγ
        funext j
        apply Subtype.ext
        exact add_left_cancel ((congrFun he j).trans (congrFun hshift j).symm)
      simp [hne]
  have hlift (S : Finset (Fin (2*d))) (ω : S → Fin 2) :=
    witnessEndpoint_atom_periodization Γ (fun j : S => τ j.val (ω j))
      (fun j => hτ j.val (ω j)) (fun j : S => base j.val) (fun j : S => f S (site S j))
      (fun j => ((htrees S).2.2 (site S j)).trans (hbase j.val).symm) (coeff S)
  choose amp hAmp hphase using hlift
  refine ⟨f, amp, fun S => (htrees S).2, hphase, ?_⟩
  intro pivot
  rw [← hnorm]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro S _
  simp_rw [fun ω : S → Fin 2 => (hAmp S ω).trans (congrArg norm (href S).symm)]
  let A := ‖refAmp S‖
  let V := Real.exp (a * witnessLiftedSupportTreeLength (G S) (f S))
  let p (j : Fin S.card) := site S (S.orderIsoOfFin rfl j)
  let W := jetPositionWeight (κ + ℓ) s (fun j => f S (p j) - f S (pivot S)) *
    jetKernelOneStepLineWeight κ s (r - f S (pivot S))
  have hw : W ≤ V := by
    dsimp only [W]
    rw [← (htrees S).2.1]
    exact witnessEndpoint_shellSpatialWeights_le_treeWeight (G S) (htrees S).1
      (f S) p (root S) (pivot S) κ ℓ s a hκ hℓ hs ha
  have hcount : Fintype.card (S → Fin 2) = 2 ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  calc
    _ = (2 : ℝ) ^ S.card * (A * c₁ ^ S.card * W) := by
      simp only [Finset.sum_const, Finset.card_univ, hcount, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rfl
    _ = A * (2 * c₁) ^ S.card * W := by rw [mul_pow]; ring
    _ ≤ A * (2 * c₁) ^ S.card * V :=
      mul_le_mul_of_nonneg_left hw (by positivity [A])
    _ ≤ A * c₀ ^ S.card * V := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) (norm_nonneg _))
      (Real.exp_pos _).le

end TiltedIsing.Impl.Transfer
