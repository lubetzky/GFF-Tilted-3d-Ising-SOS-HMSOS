-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.FlatInterfaceCutoffTV
public import TiltedIsing.Frozen.V2.Defs.FlatInterfaceLaw
import all TiltedIsing.Impl.Transfer.InterfaceHeightCutoffTVProof
import all TiltedIsing.Impl.Transfer.IsingTheoremConditionalPartitionBounds
import all TiltedIsing.Impl.V2.FlatInterfaceCutoffLaw
import all TiltedIsing.Impl.Transfer.PhysicalInterfaceBand

/-! # Total variation for the flat-wall cutoff -/

@[expose] public section

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal

namespace TiltedIsing.V2

private noncomputable def flatInterfaceCarrierEquiv (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) : FlatInterfaceLawCarrier n Θ₁ Θ₂ M ≃
      Σ I : PhysicalInterfaceRoot n Θ₁ Θ₂, FlatInterfaceShifts I M :=
  (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M).trans
    (flatWallBubbleFreeConfigEquiv n Θ₁ Θ₂ M)

private theorem flatInterfaceCarrierEquiv_spin (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (σ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M) :
    σ.1.1 = interfaceVerticalTranslate
      (flatInterfaceCarrierEquiv n Θ₁ Θ₂ M σ).1.1
      (flatInterfaceCarrierEquiv n Θ₁ Θ₂ M σ).2.1.1 := by
  let e := flatInterfaceCarrierEquiv n Θ₁ Θ₂ M
  let J := flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M σ
  have hroot : (e σ).1 = physicalInterfaceRootOf
      (physicalInterfaceBandInclusion
        (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M σ).1) := by
    change (physicalInterfaceBandEquiv n Θ₁ Θ₂
      (flatEnvelope Θ₁ Θ₂ M) (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M σ).1).1 = _
    rfl
  have hshift : (e σ).2.1.1 =
      physicalInterfaceRootHeight (physicalInterfaceBandInclusion
        (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M σ).1) := by
    change (physicalInterfaceBandEquiv n Θ₁ Θ₂
      (flatEnvelope Θ₁ Θ₂ M) (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M σ).1).2.1 =
        physicalInterfaceRootHeight (physicalInterfaceBandInclusion
          (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M σ).1)
    rfl
  have h := congrArg (fun ρ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M => ρ.1.1)
    (e.left_inv σ)
  have h' : σ.1.1 = interfaceVerticalTranslate
      (physicalInterfaceRootOf (physicalInterfaceBandInclusion
        (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M σ).1)).1.1
      (physicalInterfaceRootHeight (physicalInterfaceBandInclusion
        (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M σ).1)) := by
    simpa [e, flatInterfaceCarrierEquiv, flatInterfaceLawCarrierEquiv,
      flatWallBubbleFreeConfigEquiv, physicalInterfaceBandEquiv,
      physicalInterfaceBandOfShift_val] using h.symm
  have hrootSpin : (e σ).1.1 =
      (physicalInterfaceRootOf (physicalInterfaceBandInclusion
        (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M σ).1)).1.1 :=
    congrArg (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => I.1.1) hroot
  calc
    σ.1.1 = interfaceVerticalTranslate
        (physicalInterfaceRootOf (physicalInterfaceBandInclusion
          (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M σ).1)).1.1
        (physicalInterfaceRootHeight (physicalInterfaceBandInclusion
          (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M σ).1)) := h'
    _ = interfaceVerticalTranslate (e σ).1.1 (e σ).2.1.1 := by
      rw [← hrootSpin, ← hshift]

private theorem flatInterfaceCarrier_observation (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (σ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M) :
    (fun x => TiltedIsing.columnHeight σ.1.1 x -
      TiltedIsing.columnHeight σ.1.1 (0, 0)) =
    rootedHeights ((flatInterfaceCarrierEquiv n Θ₁ Θ₂ M σ).1) := by
  let p := flatInterfaceCarrierEquiv n Θ₁ Θ₂ M σ
  let I := p.1
  let k := p.2.1
  let J := physicalInterfaceBandOfShift I k
  have hspin := flatInterfaceCarrierEquiv_spin n Θ₁ Θ₂ M σ
  have hJspin : J.1.1 = interfaceVerticalTranslate I.1.1 k.1 :=
    physicalInterfaceBandOfShift_val I k
  have hsame : σ.1.1 = J.1.1 := hspin.trans hJspin.symm
  have hroot : physicalInterfaceRootOf (physicalInterfaceBandInclusion J) = I := by
    rw [bandOfShift_inclusion, physicalInterfaceRootOf_action,
      physicalInterfaceRootOf_root]
  have hh := band_rootedHeights J
  rw [hroot] at hh
  funext x
  rw [hsame]
  exact (congrFun hh.symm x)

private theorem flatInterfaceLaw_apply (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (A : Set (ℤ × ℤ → ℤ)) (hA : MeasurableSet A) :
    flatInterfaceLaw β n Θ₁ Θ₂ M A =
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        if rootedHeights I ∈ A then
          (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ≥0∞) *
            physicalInterfaceBoltzmann β I else 0) /
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ≥0∞) *
          physicalInterfaceBoltzmann β I) := by
  classical
  let e := flatInterfaceCarrierEquiv n Θ₁ Θ₂ M
  let obs : FlatInterfaceLawCarrier n Θ₁ Θ₂ M → (ℤ × ℤ → ℤ) :=
    fun σ x => TiltedIsing.columnHeight σ.1.1 x -
      TiltedIsing.columnHeight σ.1.1 (0, 0)
  let w : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ≥0∞ := physicalInterfaceBoltzmann β
  have hw (σ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M) :
      ENNReal.ofReal (Real.exp (-β *
          (TiltedIsing.isingEnergy n σ.1.1 : ℝ))) =
        ENNReal.ofReal (Real.exp (-β * (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))) *
          w (e σ).1 := by
    have henergy : TiltedIsing.isingEnergy n σ.1.1 =
        TiltedIsing.isingEnergy n (e σ).1.1 := by
      rw [flatInterfaceCarrierEquiv_spin]
      exact physicalInterface_area_vertical n _ _
    dsimp only [w]
    rw [henergy, physicalInterfaceBoltzmann]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  let S : Set (InterfaceCylinderConfig n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M)) :=
    {σ | σ ∈ flatConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M) σ.1}
  have hw' : ∀ σ : S,
      ENNReal.ofReal (Real.exp (-β *
          (TiltedIsing.isingEnergy n σ.1.1 : ℝ))) =
        ENNReal.ofReal (Real.exp (-β * (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))) *
          w (e σ).1 := by
    intro σ
    exact hw σ
  have hw'' : ∀ σ : {σ ∈ flatConfigs n Θ₁ Θ₂ M |
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M) σ.1},
      ENNReal.ofReal (Real.exp (-β *
          (TiltedIsing.isingEnergy n σ.1 : ℝ))) =
        ENNReal.ofReal (Real.exp (-β * (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))) *
          w (e σ).1 := by
    simpa [S] using hw'
  unfold flatInterfaceLaw
  change TiltedIsing.gibbsLaw S
    (fun σ => (TiltedIsing.isingEnergy n σ.1 : ℝ))
    (fun σ x => TiltedIsing.columnHeight σ.1 x -
      TiltedIsing.columnHeight σ.1 (0, 0)) β A = _
  rw [gibbsLaw_apply_weighted S
    (fun σ : InterfaceCylinderConfig n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M) =>
      (TiltedIsing.isingEnergy n σ.1 : ℝ))
    (fun σ x => TiltedIsing.columnHeight σ.1 x -
      TiltedIsing.columnHeight σ.1 (0, 0)) β
    (-β * (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))
    (fun σ => w (e σ).1) hw'' A hA]
  have hobs (σ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M) :
      obs σ = rootedHeights (e σ).1 := by
    exact flatInterfaceCarrier_observation n Θ₁ Θ₂ M σ
  have hnum :
      (∑' σ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M,
        if obs σ ∈ A then w (e σ).1 else 0) =
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        if rootedHeights I ∈ A then
          (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ≥0∞) * w I else 0 := by
    calc
      _ = ∑' σ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M,
          if rootedHeights (e σ).1 ∈ A then w (e σ).1 else 0 := by
            apply tsum_congr
            intro σ
            rw [hobs]
      _ = ∑' p : (Σ I : PhysicalInterfaceRoot n Θ₁ Θ₂, FlatInterfaceShifts I M),
          if rootedHeights p.1 ∈ A then w p.1 else 0 := by
            exact e.tsum_eq (fun p => if rootedHeights p.1 ∈ A then w p.1 else 0)
      _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          ∑' k : FlatInterfaceShifts I M,
            if rootedHeights I ∈ A then w I else 0 := by
              rw [ENNReal.tsum_sigma']
      _ = _ := by
        apply tsum_congr
        intro I
        letI : Fintype {k : ℤ // FlatInterfaceFitsWalls n Θ₁ Θ₂ I.1.1 M k} :=
          (flatInterfaceShifts_finite I M).fintype
        letI : Fintype (FlatInterfaceShifts I M) :=
          Fintype.ofEquiv _ (flatInterfaceShiftsEquivRaw I M).symm
        rw [tsum_fintype]
        by_cases hIA : rootedHeights I ∈ A
        · simp only [if_pos hIA]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Nat.card_eq_fintype_card, flatInterfaceShifts_natCard]
        · simp [hIA]
  have hden :
      (∑' σ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M, w (e σ).1) =
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ≥0∞) * w I := by
    calc
      _ = ∑' σ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M, w (e σ).1 := rfl
      _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          ∑' k : FlatInterfaceShifts I M, w I := by
            rw [e.tsum_eq (fun p => w p.1), ENNReal.tsum_sigma']
      _ = _ := by
        apply tsum_congr
        intro I
        letI : Fintype {k : ℤ // FlatInterfaceFitsWalls n Θ₁ Θ₂ I.1.1 M k} :=
          (flatInterfaceShifts_finite I M).fintype
        letI : Fintype (FlatInterfaceShifts I M) :=
          Fintype.ofEquiv _ (flatInterfaceShiftsEquivRaw I M).symm
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, flatInterfaceShifts_natCard]
  change
    (∑' σ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M,
      if obs σ ∈ A then w (e σ).1 else 0) /
      (∑' σ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M, w (e σ).1) = _
  rw [hnum, hden]

private noncomputable def flatInterfaceRootProbabilityENN (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ≥0∞ :=
  ((flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ≥0∞) *
    physicalInterfaceBoltzmann β I) /
    (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂,
      (flatInterfaceTranslateCount n Θ₁ Θ₂ J.1.1 M : ℝ≥0∞) *
        physicalInterfaceBoltzmann β J)

private theorem flatInterfaceLaw_apply_rootAtoms (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (A : Set (ℤ × ℤ → ℤ)) (hA : MeasurableSet A) :
    flatInterfaceLaw β n Θ₁ Θ₂ M A =
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        if rootedHeights I ∈ A then flatInterfaceRootProbabilityENN β n Θ₁ Θ₂ M I else 0 := by
  rw [flatInterfaceLaw_apply β n Θ₁ Θ₂ M A hA]
  let Z : ℝ≥0∞ := ∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂,
    (flatInterfaceTranslateCount n Θ₁ Θ₂ J.1.1 M : ℝ≥0∞) *
      physicalInterfaceBoltzmann β J
  change (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      if rootedHeights I ∈ A then
        (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ≥0∞) *
          physicalInterfaceBoltzmann β I else 0) / Z = _
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro I
  by_cases hI : rootedHeights I ∈ A <;>
    simp [hI, flatInterfaceRootProbabilityENN, Z, ENNReal.div_eq_inv_mul]

private theorem interfaceRootedHeightLaw_apply_flat (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (hn : 3 ≤ (n : ℕ)) (hβ : β ≠ 0)
    (A : Set (ℤ × ℤ → ℤ)) (hA : MeasurableSet A) :
    interfaceRootedHeightLaw β n Θ₁ Θ₂ A =
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        if rootedHeights I ∈ A then
          physicalInterfaceRootProbability
            TiltedIsing.Impl.Interface.emptyInterfacePerturbation β
              hn (interfaceCanonicalReference n Θ₁ Θ₂)
              (interfaceCanonicalReference_compatible n Θ₁ Θ₂) I else 0 := by
  rw [← interfacePerturbedRootedHeightLaw_empty_eq β
    hn
    (interfaceCanonicalReference n Θ₁ Θ₂)
    (interfaceCanonicalReference_compatible n Θ₁ Θ₂)]
  exact rootedHeightLaw_apply
    TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hβ
    hn (interfaceCanonicalReference n Θ₁ Θ₂)
    (interfaceCanonicalReference_compatible n Θ₁ Θ₂) A hA

private theorem flatInterfaceRootProbabilityENN_reweight_of_partitionBounds
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ)) (hβ : β ≠ 0)
    (φ : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂)
    (M : ℕ) (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (hrootTop : physicalInterfaceRootPartitionENN
      TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ ≠ ⊤)
    (hflatZero : (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂,
      (flatInterfaceTranslateCount n Θ₁ Θ₂ J.1.1 M : ℝ≥0∞) *
        physicalInterfaceBoltzmann β J) ≠ 0)
    (hflatTop : (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂,
      (flatInterfaceTranslateCount n Θ₁ Θ₂ J.1.1 M : ℝ≥0∞) *
        physicalInterfaceBoltzmann β J) ≠ ⊤) :
    flatInterfaceRootProbabilityENN β n Θ₁ Θ₂ M I =
      (physicalInterfaceRootProbability
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I *
        (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ≥0∞)) /
      (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂,
        physicalInterfaceRootProbability
          TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ J *
          (flatInterfaceTranslateCount n Θ₁ Θ₂ J.1.1 M : ℝ≥0∞)) := by
  classical
  let w : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ≥0∞ :=
    physicalInterfaceBoltzmann β
  let b : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ≥0∞ :=
    fun J => (flatInterfaceTranslateCount n Θ₁ Θ₂ J.1.1 M : ℝ≥0∞)
  let Z : ℝ≥0∞ := ∑' J, w J
  let B : ℝ≥0∞ := ∑' J, b J * w J
  have hweight (J : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      interfacePerturbedWeight
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ J.1 = w J := by
    rw [interfacePerturbedWeight_eq_gibbs
      TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hβ hn φ hφ J]
    rw [interfacePerturbedPhysicalEnergy_empty β hn φ hφ J]
    change ENNReal.ofReal (Real.exp (β *
        (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))) *
      ENNReal.ofReal (Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ))) =
      ENNReal.ofReal (Real.exp (-β *
        ((TiltedIsing.isingEnergy n J.1.1 : ℝ) -
          TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂)))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  have hZeq : physicalInterfaceRootPartitionENN
      TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ = Z := by
    unfold physicalInterfaceRootPartitionENN
    dsimp [Z, w]
    apply tsum_congr
    intro J
    exact hweight J
  have hZzero : Z ≠ 0 := by
    rw [← hZeq]
    exact (physicalInterfaceRootPartitionENN_pos
      TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ).ne'
  have hZtop : Z ≠ ⊤ := by
    rw [← hZeq]
    exact hrootTop
  have hBzero : B ≠ 0 := by
    simpa [B, b, w] using hflatZero
  have hBtop : B ≠ ⊤ := by
    simpa [B, b, w] using hflatTop
  have hprob (J : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      physicalInterfaceRootProbability
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ J =
        w J / Z := by
    rw [physicalInterfaceRootProbability, hweight J, hZeq]
  have hmean :
      (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂,
        physicalInterfaceRootProbability
          TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ J * b J) =
        B / Z := by
    calc
      _ = ∑' J, (w J / Z) * b J := by
        apply tsum_congr
        intro J
        rw [hprob]
      _ = ∑' J, (b J * w J) / Z := by
        apply tsum_congr
        intro J
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ac_rfl
      _ = B / Z := by
        calc
          (∑' J, (b J * w J) / Z) =
              (∑' J, (b J * w J) * Z⁻¹) := by
                apply tsum_congr
                intro J
                rw [div_eq_mul_inv]
          _ = B * Z⁻¹ := ENNReal.tsum_mul_right
          _ = B / Z := by rw [div_eq_mul_inv]
  change (b I * w I) / B = _
  rw [hprob I, hmean]
  have hmeanZero : B / Z ≠ 0 := (ENNReal.div_ne_zero).2 ⟨hBzero, hZtop⟩
  have hmeanTop : B / Z ≠ ⊤ := ENNReal.div_ne_top hBtop hZzero
  apply (ENNReal.div_eq_div_iff hmeanZero hmeanTop hBzero hBtop).2
  calc
    (B / Z) * (b I * w I) = B * ((b I * w I) / Z) := ENNReal.mul_comm_div
    _ = B * ((w I / Z) * b I) := by
      congr 1
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl

end TiltedIsing.V2

end
