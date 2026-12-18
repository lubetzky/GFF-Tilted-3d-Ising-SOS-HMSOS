-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartCollisions
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularMeanReadout
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSupportWeight
import TiltedIsing.Impl.RG.JetKernelSymbolJets
import Mathlib.Tactic

/-! # Summing reflected ultraviolet row errors at the engineering scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- Only the zero-jet words contribute to the ultraviolet row error.
Summing its flavour-independent majorant costs two labels per leg,
which is absorbed by the common representative radius
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletReflectedRowNorm_le_physicalMass
    (T : RGTorusShape)
    (K : FiniteVolumeJetRows (torusFirstStepModePeriodLattice T))
    (mass : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → ℝ)
    (r κ ρ s a : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (hs : 0 < s)
    (hradius : 2 * ρ * Real.sqrt s ≤ r) (ha : κ * Real.sqrt s ≤ a)
    (hzero : ∀ n α x, jetWordOrder α ≠ 0 → K n α x = 0)
    (hrow : ∀ n (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) w,
      ‖K n (ultravioletWordLabels id q.1 w) (fun j => -torusFirstStepModeQuotientEquiv T (q.2 j))‖ ≤
        r⁻¹ ^ (n + 2) * mass n q) :
    let Γ := torusFirstStepModePeriodLattice T
    let pos n (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) (j : Fin (n + 2)) :=
      -torusFirstStepModeQuotientEquiv T (Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2 j)
    finiteVolumeJetRowNorm Γ K κ ρ s ≤ ENNReal.ofReal (s ^ 2)⁻¹ *
      ∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ENNReal.ofReal
        (Real.exp (a * Real.sqrt (finiteVolumeJetDiameter Γ (pos n q))) * mass n q) := by
  intro Γ pos
  let Λ := rgPeriodLattice T.basis
  let Q (n : ℕ) := TorusFirstStepImageRow Λ n
  let W (n : ℕ) := Fin (n + 2) → Fin 2
  let e := (torusFirstStepModeQuotientEquiv T).trans (AddEquiv.neg (HexCoord ⧸ Γ))
  let lab : Bool × Fin 2 ≃ Fin 4 :=
    { toFun := fun u => if u.1 then jetBlackLabel u.2 else jetWhiteLabel u.2
      invFun := fun u => (decide (u.val % 2 = 0), infraredLabelFlavor u)
      left_inv := by rintro ⟨b, w⟩; cases b <;> fin_cases w <;> rfl
      right_inv := by intro u; fin_cases u <;> rfl }
  rw [finiteVolumeJetRowNorm_eq_chart_sum Γ K κ ρ s hρ hs, ← ENNReal.tsum_mul_left,
    ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro n
  let Z := {v : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → HexCoord ⧸ Γ) //
    jetWordOrder v.1 = 0}
  let f (v : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → HexCoord ⧸ Γ)) :=
    ENNReal.ofReal (finiteVolumeJetChartWeight Γ κ ρ s ⟨n, v⟩ * ‖K n v.1 v.2‖)
  change ∑' v, f v ≤ _
  have hsupport : Function.support f ⊆ {v | jetWordOrder v.1 = 0} := by
    intro v hv
    by_contra hn
    exact hv (by simp [f, hzero n v.1 v.2 hn])
  let encode : Q n × W n → Z := fun (q, w) =>
    ⟨(ultravioletWordLabels id q.1 w, e ∘ q.2), by
      simp [jetWordOrder, ultravioletWordLabels, JetMultiIndex.order, JetMultiIndex.zero]⟩
  let decode : Z → Q n × W n := fun v =>
    ((fun i => (lab.symm (v.val.1 i).1).1, e.symm ∘ v.val.2),
      fun i => (lab.symm (v.val.1 i).1).2)
  let equiv : Q n × W n ≃ Z :=
    ⟨encode, decode, by
      rintro ⟨q, w⟩
      have hword (i : Fin (n + 2)) :
          lab.symm (ultravioletWordLabels id q.1 w i).1 = (q.1 i, w i) :=
        lab.symm_apply_apply (q.1 i, w i)
      apply Prod.ext
      · apply Prod.ext
        · funext i
          exact congrArg Prod.fst (hword i)
        · funext i
          exact e.symm_apply_apply (q.2 i)
      · funext i
        exact congrArg Prod.snd (hword i),
    by
      intro v
      apply Subtype.ext
      apply Prod.ext
      · funext i
        apply Prod.ext
        · exact lab.apply_symm_apply (v.val.1 i).1
        · symm
          apply (JetMultiIndex.order_eq_zero_iff _).mp
          have h := Finset.single_le_sum (f := fun j => (v.val.1 j).2.order)
            (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
          have hv : (∑ j, (v.val.1 j).2.order) = 0 := v.property
          omega
      · funext i
        exact e.apply_symm_apply (v.val.2 i)⟩
  rw [← tsum_subtype_eq_of_support_subset hsupport]
  change ∑' v : Z, f v.val ≤ _
  rw [← equiv.tsum_eq, ENNReal.tsum_prod']
  let re (q : Q n) := Real.exp (a * Real.sqrt (finiteVolumeJetDiameter Γ (pos n q)))
  let u := (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) * r⁻¹ ^ (n + 2)
  have hpoint (q : Q n) (w : W n) :
      f (equiv (q, w)).val ≤
        ((n + 2).factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal (u * (re q * mass n q)) := by
    have hpos : Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 (e ∘ q.2) = pos n q := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      exact (map_zero e).symm
    have hm : 0 ≤ mass n q :=
      nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hrow n q w)) (by positivity)
    have hExp : Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (pos n q))) ≤ re q := by
      rw [Real.sqrt_mul hs.le, ← mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))
    change ENNReal.ofReal (finiteVolumeJetChartWeight Γ κ ρ s
      ⟨n, ultravioletWordLabels id q.1 w, e ∘ q.2⟩ *
      ‖K n (ultravioletWordLabels id q.1 w) (e ∘ q.2)‖) ≤ _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hz : jetWordOrder (ultravioletWordLabels id q.1 w) = 0 := (encode (q, w)).property
    simp only [finiteVolumeJetChartWeight, hz, pow_zero, one_mul, hpos]
    calc
      _ ≤ (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial) * re q *
          (r⁻¹ ^ (n + 2) * mass n q) := by
        gcongr
        exact hrow n q w
      _ = _ := by dsimp [u]; ring
  rw [mul_left_comm, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro q
  refine (ENNReal.tsum_le_tsum (hpoint q)).trans ?_
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 ≤ mass n q := nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans (hrow n q (fun _ => 0))) (by positivity)
  push_cast
  calc
    _ = ((2 * ρ) ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) * |r|⁻¹ ^ (n + 2)) *
        (re q * mass n q) := by rw [abs_of_pos hr]; dsimp [u]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
        lastMode_ultravioletDegreeWeight_le s ρ r hs hρ.le hr hradius (n + 2)) (by positivity)

end TiltedIsing.Impl.Transfer
