-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointAbsoluteAlternating
public import TiltedIsing.Impl.Transfer.WitnessEndpointVacuumDegreeMass
import Mathlib.Tactic

/-! # The scalar linear bound for the lifted spatial endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical ENNReal

/-- Extend the exterior-ordered rows by zero outside their original
degree range, using the complete-word input normalization. -/
@[expose] noncomputable def witnessEndpointExteriorRowsRaw {m : ℕ}
    (A : (k : Fin m) → (Fin (k.val + 1) → JetLeg) → (Fin (k.val + 1) → ℤ × ℤ) → ℂ) :
    SourceRGRawKernel
  | 0 => fun _ _ => 0
  | n + 1 => fun α x => if hn : n < m then ((n + 1).factorial : ℂ) * A ⟨n, hn⟩ α x else 0

/-- The raw complete-word normalization cancels the degree factorial. -/
theorem witnessEndpoint_exteriorRowsRaw_degreeMass {m : ℕ}
    (A : (k : Fin m) → (Fin (k.val + 1) → JetLeg) → (Fin (k.val + 1) → ℤ × ℤ) → ℂ)
    (k : Fin m) (κ s : ℝ) :
    witnessEndpointAbsoluteDegreeMass (witnessEndpointExteriorRowsRaw A) κ s (k.val + 1) =
      ∑' z : Fin (k.val + 1) → JetLeg × (ℤ × ℤ), ENNReal.ofReal
        (jetPositionWeight κ s (fun j => (z j).2) * s ^ jetWordOrder (fun j => (z j).1) *
          ‖A k (fun j => (z j).1) (fun j => (z j).2)‖) := by
  unfold witnessEndpointAbsoluteDegreeMass
  simp only [witnessEndpointExteriorRowsRaw, k.isLt, dite_true, norm_mul, Complex.norm_natCast]
  simp_rw [show ∀ z : Fin (k.val + 1) → JetLeg × (ℤ × ℤ),
    jetPositionWeight κ s (fun j => (z j).2) * s ^ jetWordOrder (fun j => (z j).1) *
        (((k.val + 1).factorial : ℝ) * ‖A k (fun j => (z j).1) (fun j => (z j).2)‖) =
      ((k.val + 1).factorial : ℝ) *
        (jetPositionWeight κ s (fun j => (z j).2) * s ^ jetWordOrder (fun j => (z j).1) *
          ‖A k (fun j => (z j).1) (fun j => (z j).2)‖) by intro z; ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ ((k.val + 1).factorial : ℝ)),
    ENNReal.ofReal_natCast, ENNReal.tsum_mul_left]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

private theorem exteriorRowsRaw_mass_zero {m n : ℕ}
    (A : (k : Fin m) → (Fin (k.val + 1) → JetLeg) → (Fin (k.val + 1) → ℤ × ℤ) → ℂ)
    (κ s : ℝ) (h : ¬ n < m) :
    witnessEndpointAbsoluteDegreeMass (witnessEndpointExteriorRowsRaw A) κ s (n + 1) = 0 := by
  simp [witnessEndpointAbsoluteDegreeMass, witnessEndpointExteriorRowsRaw, h]

/-- Convert the finite list of lifted exterior rows into an absolute
raw-kernel bound at any smaller shell radius. The factorial in the raw
kernel cancels the factorial in the absolute degree mass. -/
theorem witnessEndpoint_exteriorRowsRaw_weightedMass_le {m : ℕ}
    (A : (k : Fin m) → (Fin (k.val + 1) → JetLeg) → (Fin (k.val + 1) → HexCoord) → ℂ)
    (κ s R c q : ℝ) (hR : 0 ≤ R) (hRc : R ≤ c)
    (hW : (∑ k : Fin m, ENNReal.ofReal (c ^ (k.val + 1)) *
        witnessEndpointAbsoluteDegreeMass (witnessEndpointExteriorRowsRaw A) κ s (k.val + 1)) ≤
      ENNReal.ofReal q) :
    (∑' k : ℕ, ENNReal.ofReal (R ^ (k + 2)) *
        witnessEndpointAbsoluteDegreeMass (witnessEndpointExteriorRowsRaw A) κ s (k + 2)) ≤
      ENNReal.ofReal q := by
  let W (k : Fin m) := ENNReal.ofReal (c ^ (k.val + 1)) *
    witnessEndpointAbsoluteDegreeMass (witnessEndpointExteriorRowsRaw A) κ s (k.val + 1)
  let P : Set ℕ := {k | k + 1 < m}
  let J : P → Fin m := fun k => ⟨k.val + 1, k.property⟩
  have hJ : Function.Injective J := by
    intro a b hab
    apply Subtype.ext
    exact Nat.add_right_cancel (congrArg Fin.val hab)
  let F (k : ℕ) := ENNReal.ofReal (R ^ (k + 2)) *
    witnessEndpointAbsoluteDegreeMass (witnessEndpointExteriorRowsRaw A) κ s (k + 2)
  have hzero (k : ℕ) (hk : k ∉ P) : F k = 0 := by
    unfold F
    rw [exteriorRowsRaw_mass_zero A κ s hk, mul_zero]
  change (∑' k, F k) ≤ _
  calc
    _ = ∑' k : P, F k.val := by
      rw [tsum_subtype]
      apply tsum_congr
      intro k
      by_cases hk : k ∈ P
      · exact (Set.indicator_of_mem hk _).symm
      · rw [Set.indicator_of_notMem hk, hzero k hk]
    _ ≤ ∑' k : P, W (J k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR hRc _)) bot_le
    _ ≤ _ := (ENNReal.tsum_comp_le_tsum_of_injective hJ W).trans (by simpa only [tsum_fintype] using hW)

set_option backward.isDefEq.respectTransparency false in
/-- Lift the actual ordered spatial endpoint and differentiate its scalar
shell increment in the fixed zero-source background. The lifted rows
retain the quotient coefficients and their exterior order, and the
scalar derivative is bounded linearly in the anchored insertion norm
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sourceOnlyIncrement_linearBound_of_anchoredNorm
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2*d) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (Q : Algebra d) (a c₀ c₁ κ ℓ s : ℝ)
    (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀) (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a)
    (g : JetKernelOneStepPairingData p) (ρ line gram : ℝ)
    (S : JetKernelTreeShellControl g κ s line gram) (V : JetKernel p) (hρ : 0 < ρ)
    (hV : V.FiniteAt κ ρ s) (hρGram : 4 * Real.sqrt gram ≤ ρ)
    (hcGram : 4 * Real.sqrt (gram * s) ≤ c₁)
    (O q : ℝ) (hO : 0 ≤ O) (hq : 0 ≤ q)
    (hsmall : line / gram * (O / 2) < 1)
    (hOmass : V.normAt κ ρ s ≤ ENNReal.ofReal O)
    (hQ : singleInsertionNorm out a c₀ x Q ≤ q) :
    let Γ := torusFirstStepModePeriodLattice T
    let e := torusFirstStepModeQuotientEquiv T
    let label (j : Fin (2*d)) (ω : Fin 2) : JetLeg :=
      (if (out j).2 then jetWhiteLabel ω else jetBlackLabel ω, JetMultiIndex.zero)
    let coeff := fun S => (monomialBasis d).coord S Q
    let I (k : Fin (2*d)) := Σ S : {S : Finset (Fin (2*d)) // S.card = k.val + 1},
      S.val → Fin 2
    let slot (k : Fin (2*d)) (i : I k) (j : Fin (k.val + 1)) :=
      i.1.val.orderIsoOfFin i.1.property j
    let qword (k : Fin (2*d)) (i : I k) (j : Fin (k.val + 1)) :=
      (label (slot k i j).val (i.2 (slot k i j)), e (out (slot k i j).val).1)
    let X (k : Fin (2*d)) := Fin (k.val + 1) → JetLeg × (ℤ × ℤ)
    let project (k : Fin (2*d)) (v : X k) := fun j => ((v j).1, ((v j).2 : (ℤ × ℤ) ⧸ Γ))
    ∃ row : (k : Fin (2*d)) → X k → ℂ,
      (∀ k z, HasSum (fun v : {v : X k // project k v = z} => row k v.val)
          (∑ i : I k, if qword k i = z then coeff i.1.val else 0) ∧
        Summable (fun v : {v : X k // project k v = z} => ‖row k v.val‖)) ∧
      let A (k : Fin (2*d)) :=
        jetKernelOneStepAlternating (fun α y => row k (fun j => (α j, y j)))
      ∃ b : ℂ, HasDerivAt
        (fun t : ℂ => sourceRGSourceOnlyIncrement g V.value
          (fun n α y => t * witnessEndpointExteriorRowsRaw A n α y)) b 0 ∧
        ‖b‖ ≤ q * (1 - line / gram * (O / 2))⁻¹ := by
  intro Γ e label coeff I slot qword X project
  obtain ⟨row,hrow,hmass⟩ :=
    witnessEndpoint_shellAbsoluteMass_of_anchoredNorm out x r hr base hbase p θ hθ
      Q a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs ha
  refine ⟨row,hrow,?_⟩
  intro A
  let M (k : Fin (2*d)) := witnessEndpointAbsoluteDegreeMass (witnessEndpointExteriorRowsRaw A) κ s (k.val + 1)
  let W (k : Fin (2*d)) := ENNReal.ofReal (c₁ ^ (k.val + 1)) * M k
  have hW : (∑ k, W k) ≤ ENNReal.ofReal q := by
    have hle := hmass.trans (ENNReal.ofReal_le_ofReal hQ)
    refine (le_add_self : (∑ k, W k) ≤ ENNReal.ofReal ‖coeff ∅‖ + ∑ k, W k).trans ?_
    simp only [W, M, witnessEndpoint_exteriorRowsRaw_degreeMass A _ κ s]
    exact hle
  apply witnessEndpoint_sourceOnlyIncrement_linearBound_of_degreeMass g κ ρ s line gram S
    V (witnessEndpointExteriorRowsRaw A) hρ hV hρGram O q hO hq hsmall hOmass
  exact witnessEndpoint_exteriorRowsRaw_weightedMass_le A κ s _ c₁ q (by positivity) hcGram hW

end TiltedIsing.Impl.Transfer
