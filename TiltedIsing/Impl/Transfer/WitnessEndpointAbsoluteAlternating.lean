-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointShellGroupedRows
public import TiltedIsing.Impl.RG.JetKernelOneStepAlternatingMass
import Mathlib.Tactic

/-! # Absolute endpoint rows and exterior ordering -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical ENNReal

/-- The absolute complete-word mass is invariant under occurrence
permutation. Taking the normalized alternating projection therefore costs
at most one in the absolute mass, with no translation law on the endpoint
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_absoluteAlternatingMass_le {n : ℕ}
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) (κ s : ℝ) (hs : 0 ≤ s) :
    let mass (K : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) :=
      ∑' z : Fin n → JetLeg × (ℤ × ℤ), ENNReal.ofReal
        (jetPositionWeight κ s (fun j => (z j).2) *
          s ^ jetWordOrder (fun j => (z j).1) * ‖K (fun j => (z j).1) (fun j => (z j).2)‖)
    mass (jetKernelOneStepAlternating F) ≤ mass F := by
  intro mass
  let X := Fin n → JetLeg × (ℤ × ℤ)
  let w (z : X) := jetPositionWeight κ s (fun j => (z j).2) * s ^ jetWordOrder (fun j => (z j).1)
  let f (z : X) := F (fun j => (z j).1) (fun j => (z j).2)
  let E (π : Equiv.Perm (Fin n)) : X ≃ X :=
    Equiv.arrowCongr' π.symm (Equiv.refl _)
  have hE (π) (z : X) : E π z = z ∘ π := rfl
  have hw (z : X) : 0 ≤ w z :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg hs _)
  have hwπ (π : Equiv.Perm (Fin n)) (z : X) : w (E π z) = w z := by
    have horder : jetWordOrder ((fun j => (z j).1) ∘ π) = jetWordOrder (fun j => (z j).1) :=
      Equiv.sum_comp π (fun j => (z j).1.2.order)
    change jetPositionWeight κ s ((fun j => (z j).2) ∘ π) *
      s ^ jetWordOrder ((fun j => (z j).1) ∘ π) = _
    rw [jetKernelOneStep_weight_perm, horder]
  let g (z : X) (π : Equiv.Perm (Fin n)) := ENNReal.ofReal (w (E π z) * ‖f (E π z)‖)
  have hpoint (z : X) : ENNReal.ofReal (w z *
      ‖jetKernelOneStepAlternating F (fun j => (z j).1) (fun j => (z j).2)‖) ≤
      (n.factorial : ℝ≥0∞)⁻¹ * ∑ π, g z π := by
    have hnorm := jetKernelOneStep_alternating_pointwise F (fun j => (z j).1) (fun j => (z j).2)
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm (hw z))).trans_eq ?_
    rw [mul_left_comm, Finset.mul_sum, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun π _ => mul_nonneg (hw z) (norm_nonneg _))]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    rw [show g z π = ENNReal.ofReal (w z * ‖f (E π z)‖) by simp only [g, hwπ]]
    rfl
  change (∑' z : X, ENNReal.ofReal (w z *
    ‖jetKernelOneStepAlternating F (fun j => (z j).1) (fun j => (z j).2)‖)) ≤ _
  refine (ENNReal.tsum_le_tsum hpoint).trans_eq ?_
  rw [ENNReal.tsum_mul_left]
  have he (π : Equiv.Perm (Fin n)) : (∑' z : X, g z π) = mass F :=
    (E π).tsum_eq (fun z => ENNReal.ofReal (w z * ‖f z‖))
  have hcomm : (∑' z : X, ∑ π, g z π) = ∑ π, ∑' z : X, g z π := by
    simpa only [tsum_fintype] using ENNReal.tsum_comm (f := g)
  rw [hcomm]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The lifted ordered words have a common absolute budget at the
selected shell. Restricting to undifferentiated input labels preserves
the quotient coefficients. Antisymmetrization and the degree weights
then give the absolute marked mass needed by the scalar contraction
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_shellAbsoluteMass_of_anchoredNorm
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2*d) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (Q : Algebra d) (a c₀ c₁ κ ℓ s : ℝ)
    (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀) (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a) :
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
      ENNReal.ofReal ‖coeff ∅‖ +
        ∑ k : Fin (2*d), ENNReal.ofReal (c₁ ^ (k.val + 1)) *
          (∑' v : X k, ENNReal.ofReal (jetPositionWeight κ s (fun j => (v j).2) *
            s ^ jetWordOrder (fun j => (v j).1) * ‖A k (fun j => (v j).1) (fun j => (v j).2)‖)) ≤
        ENNReal.ofReal (singleInsertionNorm out a c₀ x Q) := by
  intro Γ e label coeff I slot qword X project
  obtain ⟨initial, hrow, hmass⟩ :=
    witnessEndpoint_shellGroupedRows_of_anchoredNorm out x r hr base hbase p θ hθ
      Q a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs ha
  let row (k : Fin (2*d)) (v : X k) :=
    if ∀ j, (v j).1.2 = JetMultiIndex.zero then initial k v else 0
  refine ⟨row, ?_, ?_⟩
  · intro k z
    have hz (v : {v : X k // project k v = z}) (j : Fin (k.val + 1)) :
        (v.val j).1.2 = (z j).1.2 :=
      congrArg (fun u => u.1.2) (congrFun v.property j)
    by_cases h : ∀ j, (z j).1.2 = JetMultiIndex.zero
    · have he (v : {v : X k // project k v = z}) : row k v.val = initial k v.val :=
        ite_eq_left (fun j => (hz v j).trans (h j))
      simpa only [he] using hrow k z
    · have he (v : {v : X k // project k v = z}) : row k v.val = 0 :=
        ite_eq_right (fun hv => h (fun j => (hz v j).symm.trans (hv j)))
      have hq (i : I k) : qword k i ≠ z := by
        intro hq
        apply h
        intro j
        exact (congrArg (fun u => u.1.2) (congrFun hq j)).symm
      simp only [he, hq, ite_false, Finset.sum_const_zero, hasSum_zero, norm_zero, summable_zero,
        and_self]
  intro A
  let piv (k : Fin (2*d)) : Fin (k.val + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let W (k : Fin (2*d)) (v : X k) := (s ^ 2)⁻¹ *
    (jetPositionWeight (κ + ℓ) s (fun j => (v j).2 - (v (piv k)).2) *
      jetKernelOneStepLineWeight κ s (torusFirstStepModeCoordinates r - (v (piv k)).2))
  let B (k : Fin (2*d)) := ∑' v : X k, W k v * ‖initial k v‖
  have hsumm (k : Fin (2*d)) : Summable (fun v : X k => W k v * ‖initial k v‖) :=
    (hmass piv).1 k
  have hB (k : Fin (2*d)) : 0 ≤ B k := tsum_nonneg fun v => by
    dsimp [W]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) (norm_nonneg _)
  have hweight (k : Fin (2*d)) (v : X k) :
      jetPositionWeight κ s (fun j => (v j).2) *
        s ^ jetWordOrder (fun j => (v j).1) * ‖row k v‖ ≤
      s ^ 2 * (W k v * ‖initial k v‖) := by
    have hright : s ^ 2 * (W k v * ‖initial k v‖) =
        (jetPositionWeight (κ + ℓ) s (fun j => (v j).2) *
          jetKernelOneStepLineWeight κ s (torusFirstStepModeCoordinates r - (v (piv k)).2)) *
          ‖initial k v‖ := by
      unfold W
      rw [show (fun j => (v j).2 - (v (piv k)).2) =
        (fun j => (v j).2 + -(v (piv k)).2) by funext j; rw [sub_eq_add_neg]]
      unfold jetPositionWeight
      rw [jetPositionDiameter_translate]
      field_simp [hs.ne']
    rw [hright]
    by_cases h : ∀ j, (v j).1.2 = JetMultiIndex.zero
    · have horder : jetWordOrder (fun j => (v j).1) = 0 := by
        simp [jetWordOrder, h, JetMultiIndex.order, JetMultiIndex.zero]
      have he : row k v = initial k v := ite_eq_left h
      simp only [he, horder, pow_zero, mul_one]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hline : 1 ≤ jetKernelOneStepLineWeight κ s
          (torusFirstStepModeCoordinates r - (v (piv k)).2) :=
        Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
      calc
        _ ≤ jetPositionWeight (κ + ℓ) s (fun j => (v j).2) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hℓ) (Real.sqrt_nonneg _))
        _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le hline
    · have he : row k v = 0 := ite_eq_right h
      simp only [he, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (norm_nonneg _)
  have halt (k : Fin (2*d)) :
      (∑' v : X k, ENNReal.ofReal (jetPositionWeight κ s (fun j => (v j).2) *
            s ^ jetWordOrder (fun j => (v j).1) * ‖A k (fun j => (v j).1) (fun j => (v j).2)‖)) ≤
      ENNReal.ofReal (s ^ 2 * B k) := by
    refine (witnessEndpoint_absoluteAlternatingMass_le
      (fun α y => row k (fun j => (α j, y j))) κ s hs.le).trans ?_
    have hb (v : X k) : 0 ≤ s ^ 2 * (W k v * ‖initial k v‖) := by
      dsimp [W]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) (norm_nonneg _))
    have hf := (hsumm k).mul_left (s ^ 2)
    rw [show s ^ 2 * B k = ∑' v : X k, s ^ 2 * (W k v * ‖initial k v‖) from
      tsum_mul_left.symm, ENNReal.ofReal_tsum_of_nonneg hb hf]
    exact ENNReal.tsum_le_tsum fun v => ENNReal.ofReal_le_ofReal (hweight k v)
  refine (add_le_add_right (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (halt k) bot_le) _).trans ?_
  have he (k : Fin (2*d)) : ENNReal.ofReal (c₁ ^ (k.val + 1)) *
      ENNReal.ofReal (s ^ 2 * B k) = ENNReal.ofReal ((s ^ 2 * c₁ ^ (k.val + 1)) * B k) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hc₁ _)]
    congr 1
    ring
  simp only [he]
  have hBn (k : Fin (2*d)) : 0 ≤ (s ^ 2 * c₁ ^ (k.val + 1)) * B k :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hc₁ _)) (hB k)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hBn k),
    ← ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun k _ => hBn k)]
  exact ENNReal.ofReal_le_ofReal (hmass piv).2

end TiltedIsing.Impl.Transfer
