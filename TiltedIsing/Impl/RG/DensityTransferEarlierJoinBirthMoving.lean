-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthRead
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingRep
import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthSymmetry
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferCovariance
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem birthSlot_mass_cast {m m' : ℕ} (h : m = m') {I : Type}
    (row : I → NativeEarlierJoinWord m) (T κ ρ R : ℝ) :
    nativeEarlierJoinFamilyMass (fun a => h ▸ row a) T κ ρ R =
      nativeEarlierJoinFamilyMass row T κ ρ R := by
  cases h
  rfl

private theorem birthSlot_eval_cast {m m' : ℕ} (h : m = m') (w : Window)
    (q : Fin m' → ℤ × ℤ) (row : NativeEarlierJoinWord m) :
    earlierJoinEval w q (h ▸ row) = earlierJoinEval w (fun l => q (Fin.cast h l)) row := by
  cases h
  rfl

/-- One ordinary receiving family and the two divided moving marked
representations give the signed birth at the next mask with a
volume-independent product budget. -/
theorem selectedEarlierJoinBirth_of_movingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (j : ℕ) (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      let w : Window := ⟨D, L, hL, 0⟩
      let Q := nativeReceivingLowModeProjection c L
      let C := nativeReceivingCovariance D g L j
      let V := p8Exponent D g L j
      let d := (nativeDivisor D g j)⁻¹
      1 ≤ T → ‖nativeStepRatio D g j‖ ≤ 1/201 → 1 ≤ R*L →
      nativeReceivingVacuum D g L j ≠ 0 → scalarPart (substitute V) = 0 →
      Summable (fun n => ‖firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) n‖) →
      ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Type} (ordinary : I → NativeEarlierJoinWord 0)
        (X Y : (ℤ × ℤ) → Alg (irDim c L)) (n : ℤ × ℤ) (e EX EY : ℝ≥0∞),
        let q (k : Fin 2) := if k = 0 then -n else n
        let J := (nativeReceivingPairStep D g L j (Y n) (X (-n), 0)).2
        e < ⊤ → EX < ⊤ → EY < ⊤ → ENNReal.ofReal θ * e ≤ 1 / 4 →
        nativeEarlierJoinFamilyMass ordinary T κ ρ R ≤ e →
        (∀ u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w Fin.elim0 (ordinary a))))
          ((basis _).coord u (Q j V))) →
        NativeMovingMarkedReceivingRep w κ ρ j (fun p => rescaleEven d (X p)) EX →
        NativeMovingMarkedReceivingRep w κ ρ j (fun p => rescaleEven d (Y p)) EY →
        parityMap _ (X (-n)) = X (-n) → parityMap _ (Y n) = Y n →
        (∀ z, nativeOrdinaryTranslate c L T z (X (-n)) =
          finiteWindowTransferCharacter T z (-n) • X (-n)) →
        (∀ z, nativeOrdinaryTranslate c L T z (Y n) =
          finiteWindowTransferCharacter T z n • Y n) →
        ∃ (H : Type) (birth : H → NativeEarlierJoinWord 2),
          nativeEarlierJoinFamilyMass birth T κ ρ (R/2) ≤ 256 * ENNReal.ofReal θ * (EX * EY) ∧
          parityMap _ J = J ∧ (∀ z, nativeOrdinaryTranslate c L T z J = J) ∧
          ∀ u, HasSum (fun a => (basis _).coord u (Q (j+1) (earlierJoinEval w q (birth a))))
            ((basis _).coord u (Q (j+1) J)) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hBirthMass⟩ := selectedEarlierJoinBirthFamily_mass_le P
  obtain ⟨δ, hδ, hSymmetry⟩ := selectedEarlierJoinBirth_symmetry P
  refine ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, ?_⟩
  intro i g hg j L hL D c T R w Q C V d hT hz hRL hVac hZero hLog κ ρ hκ hCap hρΓ
    I ordinary X Y n e EX EY q J he hEX hEY hSmall hOrd hOrdRead hX hY hXe hYe hXq hYq
  have hρ : 0 < ρ := (mul_pos (by norm_num)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  obtain ⟨IX, lx, Ux, hxDir, -, _, hxMass, hxRead⟩ := hX
  obtain ⟨IY, ly, Uy, hyDir, -, _, hyMass, hyRead⟩ := hY
  let left (a : IX 1) : NativeEarlierJoinWord 1 :=
    ⟨lx.degree 1 a, lx.colors 1 a, lx.directions 1 a, lx.even 1 a, lx.positive 1 a, hxDir a, Ux a⟩
  let right (a : IY 1) : NativeEarlierJoinWord 1 :=
    ⟨ly.degree 1 a, ly.colors 1 a, ly.directions 1 a, ly.even 1 a, ly.positive 1 a, hyDir a, Uy a⟩
  let Marked (k : Fin 2) : Type := Fin.cases (IX 1) (fun _ => IY 1) k
  let marked (k : Fin 2) : Marked k → NativeEarlierJoinWord 1 :=
    Fin.cases (motive := fun k => Marked k → NativeEarlierJoinWord 1) left (fun _ => right) k
  let slots (r : ℕ) : Fin (r+2) → Σ m : ℕ, Σ I : Type, I → NativeEarlierJoinWord m :=
    Fin.addCases (fun _ : Fin r => ⟨0, I, ordinary⟩) (fun a => ⟨1, Marked a, marked a⟩)
  have hSlotLeft {r : ℕ} (a : Fin r) : slots r (Fin.castAdd 2 a) = ⟨0, I, ordinary⟩ :=
    Fin.addCases_left a
  have hSlotRight (r : ℕ) (a : Fin 2) : slots r (Fin.natAdd r a) = ⟨1, Marked a, marked a⟩ :=
    Fin.addCases_right a
  have hLeft {r : ℕ} (a : Fin r) : earlierJoinBirthArity r (Fin.castAdd 2 a) = 0 :=
    if_neg (not_le.mpr a.isLt)
  have hRight {r : ℕ} (a : Fin 2) : earlierJoinBirthArity r (Fin.natAdd r a) = 1 :=
    if_pos (Nat.le_add_right r _)
  have hArity r (k : Fin (r+2)) : (slots r k).1 = earlierJoinBirthArity r k := by
    induction k using Fin.addCases with
    | left a => simp only [slots, Fin.addCases_left, hLeft]
    | right a => simp only [slots, Fin.addCases_right, hRight]
  let indices (r : ℕ) (k : Fin (r+2)) := (slots r k).2.1
  let words (r : ℕ) (k : Fin (r+2)) (a : indices r k) : NativeEarlierJoinWord (earlierJoinBirthArity r k) :=
    hArity r k ▸ (slots r k).2.2 a
  let marks (k : Fin 2) := if k = 0 then EX else EY
  let B (r : ℕ) : Fin (r+2) → ℝ≥0∞ := Fin.addCases (fun _ : Fin r => e) marks
  have hBfin r (k : Fin (r+2)) : B r k < ⊤ := by
    induction k using Fin.addCases with
    | left a => simpa only [B, Fin.addCases_left] using he
    | right a => fin_cases a <;> simp [B, marks, hEX, hEY]
  have hRows r (k : Fin (r+2)) : nativeEarlierJoinFamilyMass (words r k) T κ ρ R ≤ B r k := by
    simp only [words, birthSlot_mass_cast]
    let mass (a : Σ m : ℕ, Σ I : Type, I → NativeEarlierJoinWord m) :=
      nativeEarlierJoinFamilyMass a.2.2 T κ ρ R
    change mass (slots r k) ≤ B r k
    induction k using Fin.addCases with
    | left a =>
      rw [hSlotLeft, show B r (Fin.castAdd 2 a) = e from Fin.addCases_left a]
      exact hOrd
    | right a =>
      rw [hSlotRight, show B r (Fin.natAdd r a) = marks a from Fin.addCases_right a]
      fin_cases a
      · exact hxMass
      · exact hyMass
  have hProd r : (∏ k, B r k) ≤ (EX*EY) * e^r := by
    simp only [B, Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.prod_univ_two, marks]
    norm_num [mul_comm]
  let birth := earlierJoinBirthFamily D g L j words
  have hMass : nativeEarlierJoinFamilyMass birth.2 T κ ρ (R/2) ≤
      256 * ENNReal.ofReal θ * (EX * EY) :=
    hBirthMass i g j L hL hz hRL κ ρ hκ hCap hρΓ words B (EX*EY) e hBfin hRows hProd hSmall
  have hBirthFin : nativeEarlierJoinFamilyMass birth.2 T κ ρ (R/2) < ⊤ :=
    hMass.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top hEX hEY))
  have hq z : ∏ l, finiteWindowTransferCharacter T z (q l) = 1 := by
    rw [Fin.prod_univ_two, show q 0 = -n by simp [q], show q 1 = n by simp [q]]
    have hMinus := transferCharacter_eq_phase T z n 0
    have hPlus := transferCharacter_eq_phase T z 0 n
    rw [zero_sub] at hMinus
    rw [sub_zero] at hPlus
    rw [hMinus, hPlus]
    field_simp [translationPhase_ne_zero]
  obtain ⟨hJe, hJq, hSupp⟩ := hSymmetry i g hg j L hL hT (X (-n)) (Y n) q
    hXe hYe (by simpa [q] using hXq) (by simpa [q] using hYq) hq
  refine ⟨birth.1, birth.2, hMass, hJe, hJq, ?_⟩
  refine selectedEarlierJoinBirthFamily_masked_hasSum_of_rows P i g j (hz.trans (by norm_num))
    hL words q κ ρ hκ hρ (X (-n)) (Y n) hXe hYe hVac hZero hLog
    (fun r k => (hRows r k).trans_lt (hBfin r k)) hBirthFin ?_ hSupp
  intro r k u
  simp only [words, birthSlot_eval_cast]
  induction k using Fin.addCases with
  | left a =>
    have hRead (p : Fin (slots r (Fin.castAdd 2 a)).1 → ℤ × ℤ) :
        HasSum (fun v : (slots r (Fin.castAdd 2 a)).2.1 => (basis _).coord u
          (Q j (earlierJoinEval w p ((slots r (Fin.castAdd 2 a)).2.2 v))))
        ((basis _).coord u (Q j V)) := by
      revert p
      rw [hSlotLeft]
      intro p
      have h : p = Fin.elim0 := funext fun x => x.elim0
      rw [h]
      exact hOrdRead u
    simpa only [Fin.addCases_left] using hRead _
  | right a =>
    have hq₁ (l : Fin (earlierJoinBirthArity r (Fin.natAdd r a))) :
        (earlierJoinBirthSlots r).symm ⟨Fin.natAdd r a,l⟩ = a :=
      Fin.ext (Nat.add_sub_cancel_left r a.val)
    have hRead : HasSum (fun v : (slots r (Fin.natAdd r a)).2.1 => (basis _).coord u
        (Q j (earlierJoinEval w (fun _ => q a) ((slots r (Fin.natAdd r a)).2.2 v))))
        ((basis _).coord u (Q j (if a = 0 then rescaleEven d (X (-n)) else rescaleEven d (Y n)))) := by
      rw [hSlotRight]
      fin_cases a
      · exact hxRead (-n) u
      · exact hyRead n u
    simpa only [hq₁, Fin.addCases_right] using hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
