-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointVacuumMass
public import TiltedIsing.Impl.Transfer.WitnessEndpointVacuumOrderSum
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import TiltedIsing.Impl.Transfer.WitnessEndpointVacuumDerivative
import Mathlib.Tactic

/-! # Absolute branching series for the actual scalar source increment -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Absolute convergence of all orders in
`sourceRGSourceOnlyIncrement`. The hypotheses bound the primitive relative
ordinary rows and absolute marked rows by degree and colour. The common
series reserve is charged to the complete input degrees using the actual
shell Gram scale (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_vacuumAllOrders_converges_of_inputRows
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (κ s c₁ cΓ : ℝ) (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (V Q : SourceRGRawKernel)
    (hV : ∀ k α x t, ‖V k α (fun j => x j + t)‖ = ‖V k α x‖)
    (ordinary marked : (Σ k : ℕ, Fin (k + 2) → Bool) → ℝ)
    (ho : ∀ w, 0 ≤ ordinary w) (hm : ∀ w, 0 ≤ marked w) (L : ℝ)
    (hL : 0 ≤ L) (hsmall : c₁ / cΓ * (L / 2) < 1)
    (hmass : (∑' w, ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) *
      (marked w + ordinary w))) ≤ ENNReal.ofReal L) :
    let D (j : ℕ) := SourceRGVacuumColorDatum (j + 1) ×
      {M : Finset (Fin (j + 1)) // M.Nonempty}
    let W (j : ℕ) (d : SourceRGVacuumColorDatum (j + 1)) (K : SourceRGRawKernel) (i : Fin (j + 1))
        (z : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ)) :=
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun k => (z k).2) *
        ‖(s : ℂ) ^ jetWordOrder (fun k => (z k).1) *
          sourceRGRawMaskedInput d.family d.mask (fun _ => K) i (fun k => (z k).1)
            (fun k => (z k).2)‖
    (∀ j d i, Summable (W j d Q i) ∧
      (∑' z, W j d Q i z) ≤ (d.degree i + 2).factorial * marked ⟨d.degree i, d.color i⟩) →
    (∀ j d i (pin : Fin (d.family.words i).length),
      Summable (fun z : {z // (z pin).2 = 0} => W j d V i z.val) ∧
      (∑' z : {z // (z pin).2 = 0}, W j d V i z.val) ≤
        (d.degree i + 2).factorial * ordinary ⟨d.degree i, d.color i⟩) →
    Summable (fun z : Σ j, D j => ‖((z.1 + 1).factorial : ℂ)⁻¹ *
      sourceRGVacuumContraction g (z.1 + 1) z.2.1
        (fun i => if i ∈ z.2.2.val then Q else V)‖) := by
  intro D W hMarked hOrdinary
  let G := Real.sqrt (cΓ * s)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hΓ : 0 ≤ cΓ * s := (mul_pos S.gram_pos S.scale_pos).le
  let I := Σ k : ℕ, Fin (k + 2) → Bool
  let o (w : I) := (4 * G) ^ (w.1 + 2) * ordinary w
  let m (w : I) := (4 * G) ^ (w.1 + 2) * marked w
  have hpow (n : ℕ) : 0 ≤ (4 * G) ^ n := pow_nonneg (mul_nonneg (by norm_num) hG) _
  have ho' (w : I) : 0 ≤ o w := mul_nonneg (hpow _) (ho _)
  have hm' (w : I) : 0 ≤ m w := mul_nonneg (hpow _) (hm _)
  refine witnessEndpoint_vacuumAllOrders_summable_of_wordMass o m ho' hm' s (c₁ / cΓ)
    L (div_nonneg S.line_pos.le S.gram_pos.le) hL hsmall ?_ _ ?_
  · simpa only [o, m, ← mul_add] using hmass
  intro j z
  let d := z.1
  let markedSlots := z.2.val
  let K (i : Fin (j + 1)) := if i ∈ markedSlots then Q else V
  let A (i : Fin (j + 1)) :=
    if i ∈ markedSlots then marked ⟨d.degree i, d.color i⟩ else ordinary ⟨d.degree i, d.color i⟩
  let pin (i : Fin (j + 1)) : Fin (d.family.words i).length := ⟨0, by rw [d.length]; omega⟩
  have hK (i) (hi : i ∉ markedSlots) (k) (b) (u) (t : ℤ × ℤ) :
      ‖K i k b (fun l => u l + t)‖ = ‖K i k b u‖ := by
    simpa only [K, ite_eq_right hi] using hV k b u t
  have hA (i) : 0 ≤ A i := by dsimp [A]; split_ifs <;> first | apply hm | apply ho
  have ha (i) (hi : i ∈ markedSlots) := hMarked j d i
  have hb (i) (hi : i ∉ markedSlots) := hOrdinary j d i (pin i)
  have hdatum := witnessEndpoint_vacuumContraction_le_of_differentiatedRows g
    d markedSlots z.2.property pin K hK κ s c₁ cΓ S A hA
    (fun i hi => by simpa only [W, sourceRGRawMaskedInput, K, ite_eq_left hi] using (ha i hi).1)
    (fun i hi => by simpa only [W, sourceRGRawMaskedInput, K, A, ite_eq_left hi] using (ha i hi).2)
    (fun i hi => by simpa only [W, sourceRGRawMaskedInput, K, ite_eq_right hi] using (hb i hi).1)
    (fun i hi => by simpa only [W, sourceRGRawMaskedInput, K, A, ite_eq_right hi] using (hb i hi).2)
  let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
  have hdegree : (∑ i, (d.degree i + 2)) = q + q := witnessEndpoint_vacuum_total_degree d
  have hscale : (cΓ * s) ^ q * (∏ i, (4 : ℝ) ^ (d.degree i + 2) * A i) =
      ∏ i, (4 * G) ^ (d.degree i + 2) * A i := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, hdegree, mul_pow (4 : ℝ) G, pow_add G, ← mul_assoc]
    have hsq : G ^ q * G ^ q = (cΓ * s) ^ q := by
      rw [← mul_pow, ← pow_two, Real.sq_sqrt hΓ]
    rw [hsq]
    ring
  let lam := c₁ / cΓ
  have hlam : 0 ≤ lam := div_nonneg S.line_pos.le S.gram_pos.le
  have hmul (i : Fin (j + 1)) :
      (4 * G) ^ (d.degree i + 2) * A i =
        if i ∈ markedSlots then m ⟨d.degree i, d.color i⟩ else o ⟨d.degree i, d.color i⟩ := by
    by_cases hi : i ∈ markedSlots <;> simp only [A, m, o, hi, ite_true, ite_false]
  change ‖((j + 1).factorial : ℂ)⁻¹ * sourceRGVacuumContraction g (j + 1) d K‖ ≤
    (if j = 0 then s ^ 2 else s ^ 2 * lam ^ j / 2 ^ (j + 1)) *
      ∏ i, if i ∈ markedSlots then m ⟨d.degree i, d.color i⟩ else o ⟨d.degree i, d.color i⟩
  simp only [← hmul]
  refine hdatum.trans ?_
  by_cases hj : j = 0
  · simp only [hj, ite_true, pow_zero, mul_one]
    rw [← hscale]
    dsimp only [q]
    ring_nf
    exact le_rfl
  · simp only [hj, ite_false]
    have hfac : ((j - 1).factorial : ℝ) / (j + 1).factorial ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [one_mul]
      exact_mod_cast Nat.factorial_le (by omega : j - 1 ≤ j + 1)
    have hpos : 0 ≤ (s ^ 2 * lam ^ j / 2 ^ (j + 1)) *
        ∏ i, (4 * G) ^ (d.degree i + 2) * A i := by
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => mul_nonneg (hpow _) (hA i))
    calc
      _ = (((j - 1).factorial : ℝ) / (j + 1).factorial) *
          ((s ^ 2 * lam ^ j / 2 ^ (j + 1)) * ∏ i, (4 * G) ^ (d.degree i + 2) * A i) := by
        rw [← hscale]
        simp only [div_eq_mul_inv, mul_inv_rev, lam]
        ring
      _ ≤ _ := mul_le_of_le_one_left hpos hfac

/-- The ordinary row budget for the vacuum datum is the masked degree
norm of the actual zero-source kernel. Repinning keeps the normalized
mass and removes one whole-input factorial. -/
theorem witnessEndpoint_vacuumOrdinaryRow_of_norm
    {p : Fin 2 → ℝ × ℝ} {V : JetKernel p} {κ ρ s : ℝ}
    (hV : V.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s)
    {r : ℕ} (d : SourceRGVacuumColorDatum r) (i : Fin r)
    (pin : Fin (d.family.words i).length) :
    let F (z : {z : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) // (z pin).2 = 0}) :=
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2) *
        ‖(s : ℂ) ^ jetWordOrder (fun j => (z.val j).1) *
          sourceRGRawMaskedInput d.family d.mask (fun _ => V.value) i
            (fun j => (z.val j).1) (fun j => (z.val j).2)‖
    Summable F ∧ (∑' z, F z) =
      ((d.degree i + 2).factorial : ℝ) * ((s ^ 2)⁻¹ *
        (V.maskedDegreeNorm κ s (d.degree i) (jetKernelOneStepWordColorMask (d.color i))).toReal) := by
  intro F
  let f := (d.family.words i).length
  let A (z : {z : Fin f → JetLeg × (ℤ × ℤ) // (z pin).2 = 0}) :=
    ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2)) *
      ‖if d.mask i (fun j => (z.val j).1) then
        1 * (V.rescaleJets s).value f (fun j => (z.val j).1) (fun j => (z.val j).2) else 0‖
  have hA (z) : A z = F z := by
    by_cases hz : d.mask i (fun j => (z.val j).1) <;>
      simp only [A, F, hz, ite_true, ite_false, sourceRGRawMaskedInput,
        JetKernel.rescaleJets, f, one_mul, mul_zero]
  have hmask : (fun α : Fin (d.degree i + 2) → JetLeg =>
      d.mask i (fun j => α (Fin.cast (d.length i) j))) =
      jetKernelOneStepWordColorMask (d.color i) := by
    funext α
    apply propext
    unfold SourceRGVacuumColorDatum.mask jetKernelOneStepWordColorMask
    constructor
    · intro h j
      simpa using h (Fin.cast (d.length i).symm j)
    · intro h j
      exact h (Fin.cast (d.length i) j)
  have h := hV.masked_joint_of_length hρ hs f _ (d.length i) pin 1 (d.mask i)
  refine ⟨h.1.congr hA, ?_⟩
  have hm : (∑' z, A z) = _ := h.2
  rw [← tsum_congr hA, hm, hmask, norm_one, mul_one, show f = d.degree i + 2 from d.length i]
  ring

/-- The affine scalar increment at a fixed differentiated shell has the
singleton-slot derivative. Finite norm supplies the ordinary rows. The
absolute marked rows and the complete-degree reserve justify summing
the affine coefficients over the entire scalar increment
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sourceOnlyIncrement_hasDerivAt_of_inputRows
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (κ ρ s c₁ cΓ : ℝ) (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (V : JetKernel p) (Q : SourceRGRawKernel) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s)
    (marked : (Σ k : ℕ, Fin (k + 2) → Bool) → ℝ) (hm : ∀ w, 0 ≤ marked w)
    (L : ℝ) (hL : 0 ≤ L) (hsmall : c₁ / cΓ * (L / 2) < 1) :
    let ordinary (w : Σ k : ℕ, Fin (k + 2) → Bool) :=
      (s ^ 2)⁻¹ * (V.maskedDegreeNorm κ s w.1 (jetKernelOneStepWordColorMask w.2)).toReal
    (∑' w, ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) *
      (marked w + ordinary w))) ≤ ENNReal.ofReal L →
    let W (j : ℕ) (d : SourceRGVacuumColorDatum (j + 1)) (i : Fin (j + 1))
        (z : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ)) :=
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun k => (z k).2) *
        ‖(s : ℂ) ^ jetWordOrder (fun k => (z k).1) *
          sourceRGRawMaskedInput d.family d.mask (fun _ => Q) i (fun k => (z k).1)
            (fun k => (z k).2)‖
    (∀ j d i, Summable (W j d i) ∧
      (∑' z, W j d i z) ≤ (d.degree i + 2).factorial * marked ⟨d.degree i, d.color i⟩) →
    let I := Σ j : ℕ, SourceRGVacuumColorDatum (j + 1) ×
      {M : Finset (Fin (j + 1)) // M.Nonempty}
    HasDerivAt (fun t : ℂ => sourceRGSourceOnlyIncrement g V.value (fun n a x => t * Q n a x))
      (∑' i : I, if i.2.2.val.card = 1 then ((i.1 + 1).factorial : ℂ)⁻¹ *
        sourceRGVacuumContraction g (i.1 + 1) i.2.1
          (fun k => if k ∈ i.2.2.val then Q else V.value) else 0) 0 := by
  intro ordinary hmass W hMarked I
  apply witnessEndpoint_sourceOnlyIncrement_hasDerivAt_of_absoluteMass
  have htranslate k (a : Fin k → JetLeg) (x : Fin k → ℤ × ℤ) (t : ℤ × ℤ) :
      ‖V.value k a (fun j => x j + t)‖ = ‖V.value k a x‖ := by
    rw [V.translate, norm_mul, renormalizedLatticeCharacter_norm, mul_one]
  have ho (w) : 0 ≤ ordinary w :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) ENNReal.toReal_nonneg
  apply witnessEndpoint_vacuumAllOrders_converges_of_inputRows g κ s c₁ cΓ S V.value Q
    htranslate ordinary marked ho hm L hL hsmall hmass hMarked
  intro j d i pin
  obtain ⟨hs, hsum⟩ := witnessEndpoint_vacuumOrdinaryRow_of_norm hV hρ S.scale_pos d i pin
  exact ⟨hs, hsum.le⟩

/-- The summed ordinary row budget used by the scalar increment is
bounded by the concrete shell input norm at the existing degree reserve.
The complete colour partition accounts for every slot once. -/
theorem witnessEndpoint_vacuumOrdinaryBudget_le_norm
    {p : Fin 2 → ℝ × ℝ} {V : JetKernel p} {κ ρ s cΓ : ℝ}
    (hV : V.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 ≤ cΓ)
    (hreserve : 4 * Real.sqrt cΓ ≤ ρ) :
    (∑' w : Σ k : ℕ, Fin (k + 2) → Bool, ENNReal.ofReal
      ((4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) *
        ((s ^ 2)⁻¹ * (V.maskedDegreeNorm κ s w.1 (jetKernelOneStepWordColorMask w.2)).toReal))) ≤
      V.normAt κ ρ s := by
  have hroot (k : ℕ) :
      (Real.sqrt s) ^ (k + 2) * (s ^ 2)⁻¹ = s ^ ((k + 2 : ℝ) / 2 - 2) := by
    rw [Real.rpow_sub hs, Real.rpow_two, div_eq_mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1
    push_cast
    ring
  have hpow (k : ℕ) :
      (4 * Real.sqrt (cΓ * s)) ^ (k + 2) * (s ^ 2)⁻¹ ≤
        ρ ^ (k + 2) * s ^ ((k + 2 : ℝ) / 2 - 2) := by
    rw [Real.sqrt_mul hcΓ, show 4 * (Real.sqrt cΓ * Real.sqrt s) =
      (4 * Real.sqrt cΓ) * Real.sqrt s by ring, mul_pow, mul_assoc, hroot]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hreserve _)
      (Real.rpow_nonneg hs.le _)
  unfold JetKernel.normAt
  rw [ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro k
  calc
    _ ≤ ∑' b : Fin (k + 2) → Bool,
        ENNReal.ofReal (ρ ^ (k + 2) * s ^ ((k + 2 : ℝ) / 2 - 2)) *
          V.maskedDegreeNorm κ s k (jetKernelOneStepWordColorMask b) := by
      apply ENNReal.tsum_le_tsum
      intro b
      have hne : V.maskedDegreeNorm κ s k (jetKernelOneStepWordColorMask b) ≠ ⊤ :=
        ((V.maskedDegreeNorm_le κ s k _).trans_lt (hV.degreeNorm_lt_top hρ hs k)).ne
      simp only [← mul_assoc]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hne]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hpow k)) bot_le
    _ = _ := by rw [ENNReal.tsum_mul_left, tsum_fintype, V.sum_wordColorMask_degreeNorm]

end TiltedIsing.Impl.Transfer
