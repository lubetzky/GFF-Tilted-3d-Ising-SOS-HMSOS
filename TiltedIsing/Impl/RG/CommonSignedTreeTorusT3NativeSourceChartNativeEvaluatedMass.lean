-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellNativePlanarMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartEvaluatedMass

/-! # Evaluated running-source mass on a finite support -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The native word budgets give a whole-support norm on a packed disc
once the evaluated input is identified with its positive source series. -/
theorem runningSource_evaluatedPinnedMass_le_of_groupedWordSum
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ ρ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (E : Finset CoefficientRgEdge)
    (X : CoefficientRgFiniteSource E) {M : ℕ} (f : Fin M → ℤ × ℤ)
    (hf : ∀ e : E, selectedPatchFourierCoord e.val.1 ∈ Set.range f)
    {r R B : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hB : 0 ≤ B)
    (hX : ∀ e, ‖X e‖ ≤ r) (hPack : (E.card : ℝ) * r / R ≤ 1 / 2)
    (hWord : ∀ k (e : Fin (k + 1) → E),
      Summable (T.runningSourceWordRow j κ ρ (Subtype.val ∘ e)) ∧
        (∑' z, T.runningSourceWordRow j κ ρ (Subtype.val ∘ e) z) * R ^ (k + 1) ≤ B) :
    let I := Σ k : ℕ, Fin (k + 1) → E
    let K (i : I) : PlanarSourcedJetRows := fun n a x => coefficientRgSourceTupleReadout
      (fun F A => T.runningSourceInput j F A (n + 2) a x) (Subtype.val ∘ i.2)
    let coef (i : I) := ∏ l, X (i.2 l)
    let δ : PlanarSourcedJetRows := fun n a x =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField j X (n + 2) a x
    let s := infraredScale T.native.shell j
    (∀ n a x, HasSum (fun k : ℕ => ∑ e : Fin (k + 1) → E, coef ⟨k, e⟩ * K ⟨k, e⟩ n a x)
      (δ n a x)) →
    planarSourcedJetRowNorm f δ 2 κ ρ s ≤
      ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * planarTupleDiameter f)) * (s⁻¹ * B)) := by
  classical
  intro I K coef δ s hδ
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  let pin (i : I) := fun l => selectedPatchFourierCoord (i.2 l).val.1
  let B' := s⁻¹ * B
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have hrow (i : I) :
      planarSourcedJetRowNorm (pin i) (K i) 2 κ ρ s ≤ ENNReal.ofReal (B' / R ^ (i.1 + 1)) := by
    obtain ⟨hSum, hMass⟩ := hWord i.1 i.2
    have hEq := T.runningSource_planarMass_eq_of_wordSummable j κ ρ hρ.le
      (Subtype.val ∘ i.2) hSum
    dsimp only at hEq
    rw [show planarSourcedJetRowNorm (pin i) (K i) 2 κ ρ s = _ from hEq]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hR _)).2 hMass) (inv_nonneg.mpr hs.le)
  have hCoef (i : I) : ‖coef i‖ ≤ r ^ (i.1 + 1) := by
    simp only [coef, norm_prod]
    calc
      _ ≤ ∏ _ : Fin (i.1 + 1), r :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hX (i.2 l))
      _ = _ := by simp
  have hTerm (i : I) : ‖coef i‖ₑ * planarSourcedJetRowNorm (pin i) (K i) 2 κ ρ s ≤
      ENNReal.ofReal ((r / R) ^ (i.1 + 1) * B') := by
    refine (mul_le_mul' (ofReal_norm (coef i) ▸ ENNReal.ofReal_le_ofReal (hCoef i)) (hrow i)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hr _), div_pow]
    congr 1
    ring
  let mass (i : I) := ‖coef i‖ₑ * planarSourcedJetRowNorm (pin i) (K i) 2 κ ρ s
  have htotal : (∑' i, mass i) ≤ ENNReal.ofReal B' := by
    rw [ENNReal.tsum_sigma' mass]
    calc
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) * B') := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [tsum_fintype]
        calc
          _ ≤ ∑ _ : Fin (k + 1) → E, ENNReal.ofReal ((r / R) ^ (k + 1) * B') :=
            Finset.sum_le_sum fun e _ => hTerm ⟨k, e⟩
          _ ≤ _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
              nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, ← mul_div_assoc]
            gcongr
      _ = ENNReal.ofReal B' := by
        have hsG := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        have hsTail : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
          (summable_nat_add_iff 1).2 hsG
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsTail.mul_right _),
          tsum_mul_right]
        have hOne : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
          simp only [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)]
          norm_num
        rw [hOne, one_mul]

  have hAbsolute (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
      Summable (fun i : I => coef i * K i n a x) := by
    let W := (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial) *
      s ^ jetWordOrder a
    have hW : 0 < W := by dsimp [W]; positivity
    have hEntry (i : I) : ENNReal.ofReal W * ‖K i n a x‖ₑ ≤
        planarSourcedJetRowNorm (pin i) (K i) 2 κ ρ s := by
      unfold planarSourcedJetRowNorm
      refine le_trans ?_ (ENNReal.le_tsum n)
      refine le_trans ?_ (ENNReal.le_tsum a)
      refine le_trans ?_ (ENNReal.le_tsum x)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hW.le]
      apply ENNReal.ofReal_le_ofReal
      have hExp : 1 ≤ Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim (pin i) x))) :=
        Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (pow_nonneg hs.le _) hExp) (by positivity)
    apply Summable.of_enorm
    apply ne_of_lt
    have hPt (i : I) : ENNReal.ofReal W * ‖coef i * K i n a x‖ₑ ≤ mass i := by
      rw [← ofReal_norm (coef i * K i n a x), norm_mul, ENNReal.ofReal_mul (norm_nonneg (coef i)),
        ofReal_norm, ofReal_norm, mul_left_comm]
      exact mul_le_mul' le_rfl (hEntry i)
    have hLe := (ENNReal.tsum_le_tsum hPt).trans htotal
    rw [ENNReal.tsum_mul_left] at hLe
    have hFinite : ENNReal.ofReal W * ∑' i : I, ‖coef i * K i n a x‖ₑ < ⊤ :=
      hLe.trans_lt ENNReal.ofReal_lt_top
    by_contra! hTop
    have hEq : (∑' i : I, ‖coef i * K i n a x‖ₑ) = ⊤ := top_le_iff.mp hTop
    rw [hEq, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hW))] at hFinite
    exact lt_irrefl _ hFinite
  have hSum (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
      HasSum (fun i : I => coef i * K i n a x) (δ n a x) := by
    have hFibre (k : ℕ) : Summable (fun e : Fin (k + 1) → E => coef ⟨k, e⟩ * K ⟨k, e⟩ n a x) :=
      (hasSum_fintype _).summable
    have hAbs := hAbsolute n a x
    have hEq : (∑' i : I, coef i * K i n a x) = δ n a x := by
      rw [hAbs.tsum_sigma' hFibre]
      simp_rw [tsum_fintype]
      exact (hδ n a x).tsum_eq
    rw [← hEq]
    exact hAbs.hasSum
  have h := planarSourcedJetRowNorm_le_of_sourceWordSum f (fun i : I => i.1 + 1)
    (fun _ => Nat.succ_pos _) pin (fun i _ hy => by obtain ⟨l, rfl⟩ := hy; exact hf (i.2 l))
    coef K δ 2 κ ρ s hκ hρ.le hs.le hSum
  exact h.trans (by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact mul_le_mul' le_rfl htotal)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
