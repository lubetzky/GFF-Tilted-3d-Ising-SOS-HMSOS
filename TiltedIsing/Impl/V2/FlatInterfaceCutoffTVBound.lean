-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.FlatInterfaceCutoffPartition
import all TiltedIsing.Impl.V2.FlatInterfaceCutoffTVProof
import all TiltedIsing.Impl.Transfer.InterfaceHeightCutoffTVProof
import all TiltedIsing.Impl.Transfer.PhysicalInterfaceCutoffLimit
import TiltedIsing.Impl.Transfer.IsingTheoremConditionalPartitionBounds

/-! # Total variation for flat-wall cutoffs -/

@[expose] public section

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal

namespace TiltedIsing.V2

/-- The flat-wall height law differs from the unbounded rooted law by the
reweighting error controlled by the rooted area moment. -/
theorem flatInterface_tv :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ s : ℝ, 0 ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
        (β : ℝ), β₀ ≤ β →
        (((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ s) →
        (((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ s) →
        ∀ M : ℕ+,
          flatInterfaceTranslateMargin Θ₁ Θ₂ ≤ (M : ℕ) →
          physicalInterfaceRootPartitionENN
            TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn
              (interfaceCanonicalReference n Θ₁ Θ₂)
              (interfaceCanonicalReference_compatible n Θ₁ Θ₂) ≠ ⊤ →
          (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ≥0∞) *
              physicalInterfaceBoltzmann β I) ≠ 0 →
          (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ≥0∞) *
              physicalInterfaceBoltzmann β I) ≠ ⊤ →
          ∀ A : Set (ℤ × ℤ → ℤ), MeasurableSet A →
            |(flatInterfaceLaw β n Θ₁ Θ₂ (M : ℕ) A).toReal -
              (interfaceRootedHeightLaw β n Θ₁ Θ₂ A).toReal| ≤
                min 1 (C * (torusArea n Θ₁ Θ₂ : ℝ) / (M : ℕ)) := by
  obtain ⟨Cm, βm, hCm, hmoment⟩ :=
    physicalInterface_energyMoment TiltedIsing.Impl.Interface.emptyInterfacePerturbation
  let β₀ : ℝ := max 1 βm
  refine ⟨β₀, ?_, ?_⟩
  · dsimp [β₀]
    positivity
  · intro s hs
    let C : ℝ := 4 * ((1 + 2*s) * Cm + 4*s + 1)
    refine ⟨C, ?_, ?_⟩
    · dsimp [C]
      positivity
    · intro n Θ₁ Θ₂ hn β hβ h₁ h₂ M hM hrootTop hflatZero hflatTop A hA
      let φ := interfaceCanonicalReference n Θ₁ Θ₂
      let hφ := interfaceCanonicalReference_compatible n Θ₁ Θ₂
      have hβm : βm ≤ β := le_trans (le_max_right 1 βm) hβ
      have hβpos : 0 < β := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
        (le_trans (le_max_left 1 βm) hβ)
      have hβne : β ≠ 0 := ne_of_gt hβpos
      have hrootPos := physicalInterfaceRootPartitionENN_pos
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ
      have hmomentENN := hmoment hn φ hφ β hβm
      have hareaFinite :
          physicalInterfaceRootAreaExpectationENN
            TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ ≠ ⊤ := by
        apply ne_top_of_le_ne_top _ hmomentENN
        exact ENNReal.ofReal_ne_top
      have hp := physicalInterfaceRootProbabilityReal_sum_one
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ
        hrootTop hrootPos
      let p : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ :=
        physicalInterfaceRootProbabilityReal
          TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ
      have hareaSummable := physicalInterfaceRootAreaExpectationENN_finite_realSummable
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ
        hrootTop hrootPos hareaFinite
      have hareaRealENN := physicalInterfaceRootAreaExpectationENN_eq_of_summable
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ
        hrootTop hrootPos hareaSummable
      have hareaBoundENN :
          ENNReal.ofReal (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) ≤
          ENNReal.ofReal (Cm * torusArea n Θ₁ Θ₂) := by
        rw [← hareaRealENN]
        exact hmomentENN
      have hareaBound :
          (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) ≤
          Cm * torusArea n Θ₁ Θ₂ := by
        apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hareaBoundENN
        positivity
      have hareaP : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
          p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) := by
        simpa [p] using hareaSummable
      have hpNonneg (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : 0 ≤ p I := by
        dsimp [p, physicalInterfaceRootProbabilityReal]
        positivity
      have hrootReal (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
          (physicalInterfaceRootProbability
            TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I).toReal = p I :=
        rootProbability_toReal
          TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I
      let r : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ := flatInterfaceRatio M
      have hrNonneg (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : 0 ≤ r I := by
        dsimp [r, flatInterfaceRatio]
        positivity
      have herr := flatInterface_error_of_areaMoment s hs n Θ₁ Θ₂ hn h₁ h₂
        M hM p hpNonneg hp.1 hp.2 hareaP
      have hprPoint (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
          p I * r I ≤ p I + p I * |r I - 1| := by
        have hrle : r I ≤ 1 + |r I - 1| := by
          linarith [le_abs_self (r I - 1)]
        nlinarith [mul_le_mul_of_nonneg_left hrle (hpNonneg I)]
      have hpr : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => p I * r I) :=
        Summable.of_nonneg_of_le
          (fun I => mul_nonneg (hpNonneg I) (hrNonneg I)) hprPoint
          (hp.1.add herr.1)
      let Z : ℝ≥0∞ := physicalInterfaceRootPartitionENN
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ
      let B : ℝ≥0∞ := ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ≥0∞) *
          physicalInterfaceBoltzmann β I
      let D : ℝ≥0∞ := ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        physicalInterfaceRootProbability
          TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I *
          (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ≥0∞)
      have hweight (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
          interfacePerturbedWeight TiltedIsing.Impl.Interface.emptyInterfacePerturbation
            β hn φ hφ I.1 = physicalInterfaceBoltzmann β I := by
        rw [interfacePerturbedWeight_eq_gibbs
          TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hβne hn φ hφ I]
        rw [interfacePerturbedPhysicalEnergy_empty β hn φ hφ I]
        change ENNReal.ofReal (Real.exp (β *
            (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))) *
          ENNReal.ofReal (Real.exp (-β *
            (TiltedIsing.isingEnergy n I.1.1 : ℝ))) =
          ENNReal.ofReal (Real.exp (-β *
            ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
              TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂)))
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        ring
      have hZeq : Z = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          physicalInterfaceBoltzmann β I := by
        dsimp [Z, physicalInterfaceRootPartitionENN]
        apply tsum_congr
        intro I
        exact hweight I
      have hrootAtom (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
          physicalInterfaceRootProbability
            TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I =
          physicalInterfaceBoltzmann β I / Z := by
        rw [physicalInterfaceRootProbability, hweight I]
      have hDeq : D = B / Z := by
        dsimp [D, B]
        calc
          _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
                ((flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ≥0∞) *
                  physicalInterfaceBoltzmann β I) * Z⁻¹ := by
            apply tsum_congr
            intro I
            rw [hrootAtom I, div_eq_mul_inv]
            ac_rfl
          _ = (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
                (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ≥0∞) *
                  physicalInterfaceBoltzmann β I) * Z⁻¹ := ENNReal.tsum_mul_right
          _ = B / Z := by rw [div_eq_mul_inv]
      have hZzero : Z ≠ 0 := by
        dsimp [Z]
        exact hrootPos.ne'
      have hZtop : Z ≠ ⊤ := hrootTop
      have hDzero : D ≠ 0 := by
        rw [hDeq]
        exact (ENNReal.div_ne_zero).2 ⟨hflatZero, hZtop⟩
      have hDtop : D ≠ ⊤ := by
        rw [hDeq]
        exact ENNReal.div_ne_top hflatTop hZzero
      let m : ℝ := D.toReal / (2 * (M : ℕ))
      have hrootProbLe (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
          physicalInterfaceRootProbability
            TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I ≤ 1 := by
        rw [hrootAtom I]
        apply (ENNReal.div_le_iff hZzero hZtop).2
        rw [hZeq]
        simpa using ENNReal.le_tsum
          (f := fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ => physicalInterfaceBoltzmann β J) I
      have hrootProbFinite (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
          physicalInterfaceRootProbability
            TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (hrootProbLe I)
      have hrootProbOfReal (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
          physicalInterfaceRootProbability
            TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I =
          ENNReal.ofReal (p I) := by
        rw [← hrootReal I]
        exact (ENNReal.ofReal_toReal (hrootProbFinite I)).symm
      have hDReal : D.toReal = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          p I * (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ) := by
        dsimp [D]
        rw [ENNReal.tsum_toReal_eq]
        · apply tsum_congr
          intro I
          rw [ENNReal.toReal_mul]
          rw [hrootProbOfReal I]
          rw [ENNReal.toReal_ofReal (hpNonneg I), ENNReal.toReal_natCast]
        · intro I
          apply ENNReal.mul_ne_top
          · exact hrootProbFinite I
          · exact ENNReal.coe_ne_top
      have hpNonnegR (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : 0 ≤ p I := hpNonneg I
      have hdenPos : 0 < (2 : ℝ) * (M : ℕ) := by positivity
      have hDrealPos : 0 < D.toReal := ENNReal.toReal_pos hDzero hDtop
      have hmPos : 0 < m := by
        dsimp [m]
        exact div_pos hDrealPos hdenPos
      have hmEq : m = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, p I * r I := by
        dsimp [m, r]
        rw [hDReal]
        unfold flatInterfaceRatio
        calc
          (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
              p I * (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ)) /
              (2 * (M : ℕ)) =
              ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
                (p I * (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ)) /
                  (2 * (M : ℕ)) := by rw [tsum_div_const]
          _ = _ := by
            apply tsum_congr
            intro I
            ring
      have hflatAtom (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
          (flatInterfaceRootProbabilityENN β n Θ₁ Θ₂ (M : ℕ) I).toReal =
            p I * r I / m := by
        have hflatENN : flatInterfaceRootProbabilityENN β n Θ₁ Θ₂ (M : ℕ) I =
            (physicalInterfaceRootProbability
              TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I *
                (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ≥0∞)) / D := by
          rw [flatInterfaceRootProbabilityENN_reweight_of_partitionBounds
            β n Θ₁ Θ₂ hn hβne φ hφ (M : ℕ) I hrootTop hflatZero hflatTop]
        rw [hflatENN, ENNReal.toReal_div, ENNReal.toReal_mul]
        simp only [hrootProbOfReal I, ENNReal.toReal_ofReal (hpNonneg I),
          ENNReal.toReal_natCast] <;> norm_cast
        have hden : D.toReal = (2 * (M : ℕ)) * m := by
          dsimp [m]
          field_simp
        dsimp [m, r]
        unfold flatInterfaceRatio
        rw [div_eq_mul_inv]
        rw [hden]
        field_simp [hDrealPos.ne', hdenPos.ne']
        <;> ring
      have hflatAtoms :
          ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            flatInterfaceRootProbabilityENN β n Θ₁ Θ₂ (M : ℕ) I = 1 := by
        simp only [flatInterfaceRootProbabilityENN, ENNReal.div_eq_inv_mul,
          ENNReal.tsum_mul_left]
        exact ENNReal.inv_mul_cancel hflatZero hflatTop
      have hrootAtoms :
          ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            physicalInterfaceRootProbability
              TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I = 1 := by
        simp only [physicalInterfaceRootProbability, ENNReal.div_eq_inv_mul,
          ENNReal.tsum_mul_left]
        exact ENNReal.inv_mul_cancel hrootPos.ne' hrootTop
      have hflatLawRep : ∀ A : Set (ℤ × ℤ → ℤ), MeasurableSet A →
          flatInterfaceLaw β n Θ₁ Θ₂ (M : ℕ) A =
            ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
              if rootedHeights I ∈ A then
                flatInterfaceRootProbabilityENN β n Θ₁ Θ₂ (M : ℕ) I else 0 := by
        intro A hA
        exact flatInterfaceLaw_apply_rootAtoms β n Θ₁ Θ₂ (M : ℕ) A hA
      have hrootLawRep : ∀ A : Set (ℤ × ℤ → ℤ), MeasurableSet A →
          interfaceRootedHeightLaw β n Θ₁ Θ₂ A =
            ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
              if rootedHeights I ∈ A then
                physicalInterfaceRootProbability
                  TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I else 0 := by
        intro A hA
        exact interfaceRootedHeightLaw_apply_flat β n Θ₁ Θ₂ hn hβne A hA
      have hLaw := heightLaw_eventDiff_le
        (flatInterfaceLaw β n Θ₁ Θ₂ (M : ℕ))
        (interfaceRootedHeightLaw β n Θ₁ Θ₂) rootedHeights
        (flatInterfaceRootProbabilityENN β n Θ₁ Θ₂ (M : ℕ))
        (physicalInterfaceRootProbability
          TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ)
        hflatAtoms hrootAtoms
        hflatLawRep hrootLawRep
      have hhalf := discreteProbability_reweightingTV_bound p r
        hpNonneg hp.1 hp.2 hrNonneg hpr herr.1 m hmEq hmPos
      have hL1 :
          (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            |(flatInterfaceRootProbabilityENN β n Θ₁ Θ₂ (M : ℕ) I).toReal -
              (physicalInterfaceRootProbability
                TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I).toReal|) ≤
            4 * (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
              p I * |r I - 1|) := by
        have hEq :
            (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
              |(flatInterfaceRootProbabilityENN β n Θ₁ Θ₂ (M : ℕ) I).toReal -
                (physicalInterfaceRootProbability
                  TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I).toReal|) =
            (fun I => |p I * r I / m - p I|) := by
          funext I
          rw [hflatAtom I, hrootReal I]
        rw [hEq]
        have hhalf' :
            (1 / 2 : ℝ) * ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
              |p I * r I / m - p I| ≤
                min 1 (2 * ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
                  p I * |r I - 1|) := hhalf
        have herrNonneg : 0 ≤ ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            p I * |r I - 1| := tsum_nonneg (fun I => mul_nonneg (hpNonneg I) (abs_nonneg _))
        have hsumNonneg : 0 ≤ ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            |p I * r I / m - p I| := tsum_nonneg (fun I => abs_nonneg _)
        have hhalfBound := le_trans hhalf' (min_le_right _ _)
        nlinarith
      have herror := herr.2
      have hnR : 0 < (n : ℝ) := by exact_mod_cast n.pos
      have htorusArea : (torusArea n Θ₁ Θ₂ : ℝ) =
          ((n : ℕ) : ℝ)^2 + ((n : ℕ) : ℝ) *
            (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) := by
        simp only [torusArea, Nat.cast_mul, Nat.cast_add]
        ring
      have hareaN : (n : ℝ) ≤ (torusArea n Θ₁ Θ₂ : ℝ) := by
        rw [htorusArea]
        nlinarith [show 1 ≤ (n : ℝ) by exact_mod_cast n.pos]
      have hareaThree : 3 ≤ (torusArea n Θ₁ Θ₂ : ℝ) := by
        rw [htorusArea]
        have hn3 : 3 ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hnSlope :
          ((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ) ≤ 2*s*(n : ℝ) := by
        have hNpos : 0 < (n : ℝ) := hnR
        have hΘ1 := (div_le_iff₀ hNpos).mp h₁
        have hΘ2 := (div_le_iff₀ hNpos).mp h₂
        nlinarith [hΘ1, hΘ2]
      have hmargin :
          1 + (flatInterfaceTranslateMargin Θ₁ Θ₂ : ℝ) ≤
            (4*s + 1) * (torusArea n Θ₁ Θ₂ : ℝ) := by
        rw [flatInterfaceTranslateMargin]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hareaN (show 0 ≤ 4*s by positivity),
          mul_le_mul_of_nonneg_left htorusArea.le (show 0 ≤ 4*s + 1 by positivity)]
      have hMpos : 0 < (M : ℝ) := by exact_mod_cast M.2
      have henergyCoeff : 0 ≤ 1 + 2*s := by linarith
      have hnum :
          (1 + 2*s) *
              (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
                p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) +
            (1 + (flatInterfaceTranslateMargin Θ₁ Θ₂ : ℝ)) ≤
          ((1 + 2*s) * Cm + 4*s + 1) * (torusArea n Θ₁ Θ₂ : ℝ) := by
        have hE := mul_le_mul_of_nonneg_left hareaBound henergyCoeff
        nlinarith [hmargin]
      have herrorBound :
          (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, p I * |r I - 1|) ≤
            ((1 + 2*s) * Cm + 4*s + 1) *
              (torusArea n Θ₁ Θ₂ : ℝ) / (M : ℕ) := by
        calc
          _ ≤ (((1 + 2*s) *
                (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
                  p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) +
              (1 + (flatInterfaceTranslateMargin Θ₁ Θ₂ : ℝ)) ) / (M : ℕ)) := herror
          _ ≤ _ := div_le_div_of_nonneg_right hnum (le_of_lt hMpos)
      have hEvent := hLaw.2.2 A hA
      have hL1Event :
          |(flatInterfaceLaw β n Θ₁ Θ₂ (M : ℕ) A).toReal -
            (interfaceRootedHeightLaw β n Θ₁ Θ₂ A).toReal| ≤
            4 * (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
              p I * |r I - 1|) := hEvent.trans hL1
      have hEventOne :
          |(flatInterfaceLaw β n Θ₁ Θ₂ (M : ℕ) A).toReal -
            (interfaceRootedHeightLaw β n Θ₁ Θ₂ A).toReal| ≤ 1 := by
        have hμ := hLaw.1
        have hν := hLaw.2.1
        have hμA : flatInterfaceLaw β n Θ₁ Θ₂ (M : ℕ) A ≤ 1 := by
          calc
            _ ≤ flatInterfaceLaw β n Θ₁ Θ₂ (M : ℕ) Set.univ :=
              measure_mono (Set.subset_univ A)
            _ = 1 := hμ.measure_univ
        have hνA : interfaceRootedHeightLaw β n Θ₁ Θ₂ A ≤ 1 := by
          calc
            _ ≤ interfaceRootedHeightLaw β n Θ₁ Θ₂ Set.univ :=
              measure_mono (Set.subset_univ A)
            _ = 1 := hν.measure_univ
        have hμR : (flatInterfaceLaw β n Θ₁ Θ₂ (M : ℕ) A).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hμA
        have hνR : (interfaceRootedHeightLaw β n Θ₁ Θ₂ A).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hνA
        have hμ0 : 0 ≤ (flatInterfaceLaw β n Θ₁ Θ₂ (M : ℕ) A).toReal := by positivity
        have hν0 : 0 ≤ (interfaceRootedHeightLaw β n Θ₁ Θ₂ A).toReal := by positivity
        rw [abs_le]
        constructor <;> linarith
      have hEventArea :
          |(flatInterfaceLaw β n Θ₁ Θ₂ (M : ℕ) A).toReal -
            (interfaceRootedHeightLaw β n Θ₁ Θ₂ A).toReal| ≤
            C * (torusArea n Θ₁ Θ₂ : ℝ) / (M : ℕ) := by
        dsimp [C]
        calc
          _ ≤ 4 * (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
                p I * |r I - 1|) := hL1Event
          _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left herrorBound (by norm_num : (0 : ℝ) ≤ 4)
            calc
              _ ≤ 4 * (((1 + 2*s) * Cm + 4*s + 1) *
                    (torusArea n Θ₁ Θ₂ : ℝ) / (M : ℕ)) := this
              _ = 4 * ((1 + 2*s) * Cm + 4*s + 1) *
                    (torusArea n Θ₁ Θ₂ : ℝ) / (M : ℕ) := by ring
      exact le_min hEventOne hEventArea

end TiltedIsing.V2

end
