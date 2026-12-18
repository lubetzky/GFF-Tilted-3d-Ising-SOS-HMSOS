-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOnsiteJet
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import TiltedIsing.Impl.RG.JetKernelLocalSymbols
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # Weighted quotient chart of the onsite compensation -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private def onsiteJetIndex (Γ : AddSubgroup (ℤ × ℤ)) (v : Fin 2) (m : JetMultiIndex) :
    FiniteVolumeJetIndex Γ := ⟨0, jetQuadraticWord v m, 0⟩

/-- One onsite ordered quadratic word. The ordered coefficient is twice
the physical coefficient because the chart readout divides by \(2!\). -/
noncomputable def lastMode_onsiteJetChart (Γ : AddSubgroup (ℤ × ℤ))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ)
    (v : Fin 2) (m : JetMultiIndex) (c : ℂ) : FiniteVolumeJetChart Γ :=
  let i := onsiteJetIndex Γ v m
  lp.single 1 i ((finiteVolumeJetChartWeight Γ κ ρ s i : ℂ) *
    (2 * c / finiteVolumeBBFLegGauge Γ τ (jetWhiteLabel v) 0))

theorem lastMode_onsiteJetChart_balanced (Γ : AddSubgroup (ℤ × ℤ))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) (v : Fin 2) (m : JetMultiIndex) (c : ℂ) :
    WitnessGridChartBalanced (lastMode_onsiteJetChart Γ τ κ ρ s v m c) := by
  intro n a ha x
  have hn : (⟨n, a, x⟩ : FiniteVolumeJetIndex Γ) ≠ onsiteJetIndex Γ v m := by
    intro he
    obtain rfl : n = 0 := congrArg Sigma.fst he
    have he' : a = jetQuadraticWord v m := congrArg Prod.fst (Sigma.mk.inj_iff.mp he).2.eq
    exact ha (he' ▸ jetQuadraticWord_balanced v m)
  change Pi.single (onsiteJetIndex Γ v m) _ _ = _
  exact Pi.single_eq_of_ne hn _

private theorem onsiteJetChart_decode (Γ : AddSubgroup (ℤ × ℤ))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (v : Fin 2) (m : JetMultiIndex) (c : ℂ) (i : FiniteVolumeJetIndex Γ) :
    finiteVolumeJetChartDecode Γ κ ρ s (lastMode_onsiteJetChart Γ τ κ ρ s v m c)
      i.1 i.2.1 i.2.2 = if i = onsiteJetIndex Γ v m then
        2 * c / finiteVolumeBBFLegGauge Γ τ (jetWhiteLabel v) 0 else 0 := by
  change Pi.single (M := fun _ : FiniteVolumeJetIndex Γ => ℂ) (onsiteJetIndex Γ v m) _ i / _ = _
  split_ifs with h
  · subst i
    rw [Pi.single_eq_same, mul_div_cancel_left₀]
    exact Complex.ofReal_ne_zero.mpr (finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs _).ne'
  · rw [Pi.single_eq_of_ne h, zero_div]

private theorem onsiteJetChart_decode_apply (Γ : AddSubgroup (ℤ × ℤ))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (v : Fin 2) (m : JetMultiIndex) (c : ℂ)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
    finiteVolumeJetChartDecode Γ κ ρ s (lastMode_onsiteJetChart Γ τ κ ρ s v m c) n a x =
      if (⟨n, a, x⟩ : FiniteVolumeJetIndex Γ) = onsiteJetIndex Γ v m then
        2 * c / finiteVolumeBBFLegGauge Γ τ (jetWhiteLabel v) 0 else 0 :=
  onsiteJetChart_decode Γ τ κ ρ s hρ hs v m c ⟨n, a, x⟩

set_option backward.isDefEq.respectTransparency false in
/-- Readout of the onsite word uses the same site fields as the
ultraviolet logarithm and the actual bare matching shell. -/
theorem lastMode_onsiteJetChart_polynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (hd : 0 < d)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (v : Fin 2) (m : JetMultiIndex) (c : ℂ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (lastMode_onsiteJetChart Γ τ κ ρ s v m c) =
      c • ∑ x : Q[Γ], ExteriorAlgebra.ι ℂ
          (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
            (jetBlackLabel v) JetMultiIndex.zero x) *
        ExteriorAlgebra.ι ℂ
          (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
            (jetWhiteLabel v) m x) := by
  intro τ
  let α := jetQuadraticLabels v
  let μ := jetQuadraticDerivatives m
  let U := lastMode_onsiteJetChart Γ τ κ ρ s v m c
  let K := finiteVolumeJetChartDecode Γ κ ρ s U
  have hbal := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp
    (lastMode_onsiteJetChart_balanced Γ τ κ ρ s v m c)
  unfold finiteVolumeBBFGridChartPolynomial
  rw [finiteVolumeJetRowPolynomial_eq_siteWords Γ p θ hθ _ _ K
    (fun n a h m x => hbal n (fun i => (a i, m i)) h x)]
  have hne (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) (hn : n ≠ 0) :
      K n a x = 0 := by
    change finiteVolumeJetChartDecode Γ κ ρ s U n a x = 0
    rw [show U = lastMode_onsiteJetChart Γ τ κ ρ s v m c from rfl,
      onsiteJetChart_decode_apply Γ τ κ ρ s hρ hs]
    exact ite_eq_right (fun he => hn (congrArg Sigma.fst he))
  rw [Finset.sum_eq_single 0]
  · have he (a : Fin 2 → Fin 4) (b : Fin 2 → JetMultiIndex) (x : Fin 1 → Q[Γ]) :
        (⟨0, (fun i => (a i, b i)), x⟩ : FiniteVolumeJetIndex Γ) = onsiteJetIndex Γ v m ↔
          a = α ∧ b = μ ∧ x = 0 := by
      have hword : (fun i => (α i, μ i)) = jetQuadraticWord v m := by
        funext i
        fin_cases i <;> rfl
      unfold onsiteJetIndex
      rw [← hword]
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨funext (fun i => congrArg Prod.fst (congrFun h i)),
          funext (fun i => congrArg Prod.snd (congrFun h i)), rfl⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    dsimp only [K, U]
    simp_rw [onsiteJetChart_decode_apply Γ τ κ ρ s hρ hs, he]
    rw [Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single μ]
      · rw [Finset.sum_eq_single (0 : Fin 1 → Q[Γ])]
        · have hV : (Fintype.card Q[Γ] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hdiv : ((Fintype.card Q[Γ] : ℂ) / ((0 + 2).factorial : ℂ)) /
              (Fintype.card Q[Γ] : ℂ) = 2⁻¹ := by norm_num; field_simp
          rw [hdiv]
          have hτ (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
            change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
            rw [norm_mul, hθ, mul_one]
            exact Complex.norm_exp_I_mul_ofReal _
          have hg : finiteVolumeBBFLegGauge Γ τ (jetWhiteLabel v) 0 ≠ 0 :=
            norm_ne_zero_iff.mp (by rw [finiteVolumeBBFLegGauge_norm Γ τ hτ]; exact one_ne_zero)
          simp only [and_self, ite_true, Pi.zero_apply, smul_smul]
          have hprod : (∏ j : Fin 1, finiteVolumeBBFLegGauge Γ τ (α j.succ) 0) =
              finiteVolumeBBFLegGauge Γ τ (jetWhiteLabel v) 0 := by
            rw [Fin.prod_univ_one]
            rfl
          rw [hprod, div_mul_cancel₀ _ hg]
          have hhalf : (2 : ℂ)⁻¹ * (2 * c) = c := by ring
          rw [hhalf]
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          have hz (i : Fin 2) : (Fin.cons 0 (0 : Fin 1 → Q[Γ]) : Fin 2 → Q[Γ]) i = 0 := by
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          simp only [hz, zero_add]
          rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
            ExteriorAlgebra.ιMulti_zero_apply, mul_one]
          rfl
        · intro x _ hx
          simp [hx]
        · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro a _ ha
      simp [ha]
    · simp
  · intro n _ hn
    simp only [hne n _ _ hn, zero_mul, zero_smul, Finset.sum_const_zero, smul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- The weighted norm of the onsite word has no distance penalty and
the gauge and ordered factorial cancel. -/
theorem lastMode_onsiteJetChart_norm (Γ : AddSubgroup (ℤ × ℤ))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (v : Fin 2) (m : JetMultiIndex) (c : ℂ) :
    ‖lastMode_onsiteJetChart Γ τ κ ρ s v m c‖ = ρ ^ 2 / s * s ^ m.order * ‖c‖ := by
  let i := onsiteJetIndex Γ v m
  have hw := finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs i
  have hq : finiteVolumeJetDistance Γ 0 = 0 := by
    refine le_antisymm ?_ (finiteVolumeJetDistance_nonneg Γ 0)
    simpa [rgIntegerDisplacement] using finiteVolumeJetDistance_le_lift Γ 0
  have hz (j : Fin 2) : (Fin.cons 0 (0 : Fin 1 → Q[Γ]) : Fin 2 → Q[Γ]) j = 0 := by
    refine Fin.cases ?_ (fun k => ?_) j <;> simp
  have hdiam : finiteVolumeJetDiameter Γ (Fin.cons 0 (0 : Fin 1 → Q[Γ])) = 0 := by
    simp [finiteVolumeJetDiameter, hz, hq]
  unfold lastMode_onsiteJetChart
  rw [lp.norm_single (by norm_num : 0 < (1 : ENNReal)), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hw, norm_div, finiteVolumeBBFLegGauge_norm Γ τ hτ, div_one,
    norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num [Complex.norm_natCast]]
  simp only [finiteVolumeJetChartWeight, i, onsiteJetIndex, hdiam, jetQuadraticWord_order]
  norm_num [Real.rpow_neg_one]
  ring

end TiltedIsing.Impl.Transfer
