-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadratic
public import TiltedIsing.Impl.Reference.GMT17NativeChartSampler
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryKernel
import TiltedIsing.Impl.RG.JetKernelRelativeMass
import TiltedIsing.Impl.RG.JetKernelTrimAdd
import TiltedIsing.Impl.RG.JetKernelQuadraticReversal
import Mathlib.Tactic

/-! # The native two-leg local stencil on the receiver's lattice -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG
open scoped ENNReal BigOperators

/-- An anchored, zero-jet quadratic row. The coefficient two pays the
alternating average on one of the two orders of the charge pair. -/
@[expose] noncomputable def preparedParentQuadraticRow
    (F : Fin 2 → Position → ℂ) : JetKernel chartCellFermi :=
  JetKernel.ofRelative chartCellFermi fun
    | 1, a, x => ∑ w : Fin 2, if a = jetQuadraticWord w JetMultiIndex.zero then
        2 * F w (x.val 1) else 0
    | _, _, _ => 0

theorem preparedParentQuadraticRow_value_of_ne_two
    (F : Fin 2 → Position → ℂ) (n : ℕ) (hn : n ≠ 2)
    (a : Fin n → JetLeg) (x : Fin n → Position) :
    (preparedParentQuadraticRow F).value n a x = 0 := by
  unfold preparedParentQuadraticRow
  apply JetKernel.ofRelative_support_pred _ _ (fun {n} _ => n = 2)
    (by intros; rfl) ?_ n a x hn
  intro d b y hd
  rcases d with _ | _ | d <;> simp_all

theorem preparedParentQuadraticRow_value
    (F : Fin 2 → Position → ℂ) (w : Fin 2) (m : Fin 2 → JetMultiIndex)
    (x : Fin 2 → Position) :
    (preparedParentQuadraticRow F).value 2 (fun i => (jetQuadraticLabels w i, m i)) x =
      if m = fun _ => JetMultiIndex.zero then F w (x 1 - x 0) else 0 := by
  classical
  let a : Fin 2 → JetLeg := fun i => (jetQuadraticLabels w i, m i)
  let b (v : Fin 2) := jetQuadraticWord v JetMultiIndex.zero
  have hor : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hlabel (π : Equiv.Perm (Fin 2)) (v : Fin 2) (h : a ∘ π = b v) :
      π = 1 ∧ v = w ∧ m = fun _ => JetMultiIndex.zero := by
    have hh := congrArg (fun a => (a 0).1) h
    change jetQuadraticLabels w (π 0) = jetBlackLabel v at hh
    have h₀ : π 0 = 0 := by
      rcases (hor (π 0)) with h₀ | h₀
      · exact h₀
      · rw [h₀] at hh
        fin_cases w <;> fin_cases v <;>
          norm_num [jetQuadraticLabels, jetBlackLabel, jetWhiteLabel] at hh
    rw [h₀] at hh
    have hp : π = 1 := by
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h₀
      · rcases hor (π 1) with hu | hu
        · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (π.injective (hu.trans h₀.symm)))
        · exact hu
    have hv : v = w := by
      fin_cases w <;> fin_cases v <;>
        (first | rfl | norm_num [jetQuadraticLabels, jetBlackLabel] at hh)
    refine ⟨hp, hv, ?_⟩
    subst π
    funext i
    have hi := congrArg (fun f : Fin 2 → JetLeg => (f i).2) h
    fin_cases i <;> exact hi
  change jetAntisymmetrize _ 2 a x = _
  unfold jetAntisymmetrize
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 2))]
  · have ha (v : Fin 2) : a = b v ↔ v = w ∧ m = fun _ => JetMultiIndex.zero := by
      constructor
      · intro h
        exact (hlabel 1 v h).2
      · rintro ⟨rfl, rfl⟩
        funext i
        fin_cases i <;> rfl
    have hb : InfraredBalancedLabels (fun i => (a i).1) := jetQuadraticWord_balanced w _
    have hm : jetWordMomentum chartCellFermi a = 0 := by
      change (∑ i, infraredSignedMomentum (jetQuadraticLabels w i)
        (chartCellFermi (infraredLabelFlavor (jetQuadraticLabels w i)))) = 0
      exact jetQuadraticWord_momentum chartCellFermi w JetMultiIndex.zero
    have hs : 2 ≤ 1 + 1 ∧ Even (1 + 1) ∧ InfraredBalancedLabels (fun i => (a i).1) :=
      ⟨by decide, by decide, hb⟩
    simp only [jetRestoreRelative, Equiv.Perm.coe_one, Function.comp_id, Equiv.Perm.sign_one,
      Units.val_one, Int.cast_one, one_mul, hs, hm, renormalizedLatticeCharacter,
      sourceMomentumDot, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one]
    change (Nat.factorial 2 : ℂ)⁻¹ * (∑ v : Fin 2, if a = b v then
      2 * F v (x 1 - x 0) else 0) = _
    simp only [ha]
    by_cases h : m = fun _ => JetMultiIndex.zero
    · simp [h]
    · simp [h]
  · intro π _ hπ
    simp only [jetRestoreRelative]
    split_ifs
    · have hn (v : Fin 2) : a ∘ π ≠ jetQuadraticWord v JetMultiIndex.zero :=
        fun h => hπ (hlabel π v h).1
      simp only [Fin.sum_univ_two, hn, ite_false, add_zero, zero_mul, mul_zero]
    · simp
  · simp

theorem preparedParentQuadraticRow_support
    (F : Fin 2 → Position → ℂ) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Position)
    (h : (preparedParentQuadraticRow F).value n a x ≠ 0) :
    n = 2 ∧ jetWordOrder a = 0 := by
  refine ⟨by by_contra hn; exact h (preparedParentQuadraticRow_value_of_ne_two F n hn a x), ?_⟩
  by_contra ho
  apply h
  unfold preparedParentQuadraticRow
  apply JetKernel.ofRelative_support_pred _ _ (fun {_} a => jetWordOrder a = 0)
    (fun _ a π => by rw [jetWordOrder_comp]) ?_ n a x ho
  intro d b y hb
  rcases d with _ | _ | d
  · rfl
  · apply Finset.sum_eq_zero
    intro w _
    have he : b ≠ jetQuadraticWord w JetMultiIndex.zero := by
      rintro rfl
      exact hb (by simp [jetWordOrder, jetQuadraticWord, JetMultiIndex.order, JetMultiIndex.zero])
    simp only [he, ite_false]
  · rfl

theorem preparedParentQuadraticRow_add (F G : Fin 2 → Position → ℂ) :
    preparedParentQuadraticRow (fun w x => F w x + G w x) =
      (preparedParentQuadraticRow F).add (preparedParentQuadraticRow G) := by
  unfold preparedParentQuadraticRow
  rw [← JetKernel.ofRelative_add]
  congr 1
  funext n a x
  rcases n with _ | _ | n
  · exact (zero_add 0).symm
  · change (∑ w : Fin 2, if a = jetQuadraticWord w JetMultiIndex.zero then
      2 * (F w (x.val 1) + G w (x.val 1)) else 0) =
        (∑ w : Fin 2, if a = jetQuadraticWord w JetMultiIndex.zero then
          2 * F w (x.val 1) else 0) +
        (∑ w : Fin 2, if a = jetQuadraticWord w JetMultiIndex.zero then
          2 * G w (x.val 1) else 0)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> ring
  · exact (zero_add 0).symm

/-- The oriented two-leg symbol uses the signed white momentum. -/
theorem preparedParentQuadraticRow_symbol
    (F : Fin 2 → Position → ℂ) (w : Fin 2) (q : Momentum) :
    (preparedParentQuadraticRow F).symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      ∑' x : Position, F w x * positionCharacter (-q) x := by
  classical
  unfold JetKernel.symbol
  rw [Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · simp only [jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one, mul_one]
    let G (x : Fin 2 → Position) :=
      (preparedParentQuadraticRow F).value 2 (fun i => (jetQuadraticLabels w i, JetMultiIndex.zero)) x *
        Complex.exp (Complex.I * ∑ i, (jetLabelSign (jetQuadraticLabels w i) : ℂ) *
          (momentumPairing q (rgIntegerDisplacement (x i)) : ℂ))
    change (∑' x : RGAnchoredPositionTuple 1, G x.val) = _
    rw [jetQuadratic_tsum_to_lattice G]
    apply tsum_congr
    intro x
    dsimp only [G]
    rw [preparedParentQuadraticRow_value, ite_eq_left rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    congr 2
    simp [Fin.sum_univ_two, jetQuadraticLabels, jetBlackLabel, jetWhiteLabel, jetLabelSign,
      momentumPairing, rgIntegerDisplacement, positionCharacter]
    fin_cases w <;> push_cast <;> ring
  · intro m _ hm
    simp [preparedParentQuadraticRow_value, hm]
  · simp

/-- The norm of the ordered row retains its quadratic engineering
factor. The two-label permutation does not enlarge the spatial mass. -/
theorem preparedParentQuadraticRow_normAt_le
    (F : Fin 2 → Position → ℂ) (κ b s : ℝ) (hs : 0 < s) :
    (preparedParentQuadraticRow F).normAt κ b s ≤ ENNReal.ofReal (b ^ 2 / s) *
      ∑ w : Fin 2, ∑' x : Position,
        ENNReal.ofReal (jetPositionWeight κ s ![0, x]) * ‖F w x‖ₑ := by
  classical
  let f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ
    | 1, a, x => ∑ w : Fin 2, if a = jetQuadraticWord w JetMultiIndex.zero then
        2 * F w (x.val 1) else 0
    | _, _, _ => 0
  have hz (n : ℕ) (h : n ≠ 1) : jetRelativeMass f κ s n = 0 := by
    rcases n with _ | _ | n <;> simp_all [jetRelativeMass, f]
  have hnorm := JetKernel.ofRelative_normAt_le chartCellFermi f κ b s
  rw [tsum_eq_single 0 (fun n hn => by simp [hz (n + 1) (by omega)])] at hnorm
  change (preparedParentQuadraticRow F).normAt κ b s ≤ _ at hnorm
  norm_num only [Nat.zero_add, Nat.cast_zero, zero_add, Nat.factorial, Nat.reduceMul, Nat.cast_one,
    show (2 : ℝ) / 2 - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv] at hnorm
  have hmass :
      jetRelativeMass f κ s 1 ≤ 2 * ∑ w : Fin 2, ∑' x : Position,
        ENNReal.ofReal (jetPositionWeight κ s ![0, x]) * ‖F w x‖ₑ := by
    unfold jetRelativeMass
    rw [tsum_fintype]
    calc
      _ ≤ ∑ a : Fin 2 → JetLeg, ∑' z : RGAnchoredPositionTuple 1, ∑ w : Fin 2,
          ‖(if a = jetQuadraticWord w JetMultiIndex.zero then 2 * F w (z.val 1) else 0 : ℂ)‖ₑ *
            ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s z.val) := by
        apply Finset.sum_le_sum
        intro a _
        apply ENNReal.tsum_le_tsum
        intro z
        rw [← Finset.sum_mul]
        change ‖∑ w : Fin 2, (if a = jetQuadraticWord w JetMultiIndex.zero then
          2 * F w (z.val 1) else 0 : ℂ)‖ₑ * _ ≤ _
        gcongr
        exact enorm_sum_le Finset.univ (fun w : Fin 2 =>
          if a = jetQuadraticWord w JetMultiIndex.zero then 2 * F w (z.val 1) else 0)
      _ = _ := by
        simp_rw [← tsum_fintype (L := SummationFilter.unconditional (Fin 2)),
          ENNReal.tsum_comm (β := Fin 2)]
        simp only [tsum_fintype]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.sum_eq_single (jetQuadraticWord w JetMultiIndex.zero)]
        · rw [← (jetQuadraticRelativeEquiv.symm).tsum_eq, ← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro x
          rw [ite_eq_left rfl]
          change ‖(2 : ℂ) * F w x‖ₑ *
            ENNReal.ofReal (s ^ jetWordOrder (jetQuadraticWord w JetMultiIndex.zero) *
              jetPositionWeight κ s ![0,x]) = _
          have htwo : ‖(2 : ℂ)‖ₑ = 2 := by
            rw [← ofReal_norm, show ‖(2 : ℂ)‖ = 2 by norm_num]
            norm_num
          have hw : jetWordOrder (jetQuadraticWord w JetMultiIndex.zero) = 0 := by
            simp [jetWordOrder, jetQuadraticWord, JetMultiIndex.order, JetMultiIndex.zero]
          rw [enorm_mul, htwo, hw, pow_zero, one_mul]
          ac_rfl
        · intro a _ ha
          simp [ha]
        · simp
  refine hnorm.trans ((mul_le_mul_right (mul_le_mul_right hmass _) _).trans_eq ?_)
  rw [← mul_assoc (2 : ENNReal)⁻¹, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]

/-- The two physical symmetric differences, followed by the actual
white-site phase, use just four integer cell offsets. -/
@[expose] noncomputable def preparedParentPrintedSineRow
    (u v : ℂ) (x : Position) : ℂ :=
  (-Complex.I / 2) *
    (u * ((if x = (-1, -1) then 1 else 0) - (if x = 0 then 1 else 0)) +
      v * ((if x = (-1, 0) then 1 else 0) - (if x = (0, -1) then 1 else 0)))

private theorem printedSineRow_hasSum (u v : ℂ) (q : Momentum) :
    HasSum (fun x => preparedParentPrintedSineRow u v x * positionCharacter (-q) x)
      (Complex.exp (((chartCellMomentum q).1 : ℂ) * Complex.I) *
        (u * (Real.sin (chartCellMomentum q).1 : ℂ) +
          v * (Real.sin (chartCellMomentum q).2 : ℂ))) := by
  classical
  have h (y : Position) : HasSum (fun x : Position =>
      (if x = y then 1 else 0) * positionCharacter (-q) x) (positionCharacter (-q) y) := by
    refine (hasSum_ite_eq y (positionCharacter (-q) y)).congr_fun ?_
    intro x
    by_cases hx : x = y <;> simp [hx]
  have hsum := ((((h (-1, -1)).sub (h 0)).mul_left u).add
    (((h (-1, 0)).sub (h (0, -1))).mul_left v)).mul_left (-Complex.I / 2)
  let p := chartCellMomentum q
  let X (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
  have hx (t r : ℝ) : X (t + r) = X t * X r := by
    unfold X
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have hs (t : ℝ) : (Real.sin t : ℂ) = (-Complex.I / 2) * (X t - X (-t)) := by
    have he := Complex.two_sin (t : ℂ)
    rw [← Complex.ofReal_sin] at he
    simp only [X, Complex.ofReal_neg]
    linear_combination he / 2
  have h₁ : positionCharacter (-q) (-1, -1) = X (p.1 + p.1) := by
    unfold p X positionCharacter chartCellMomentum
    congr 1
    norm_num <;> ring
  have h₂ : positionCharacter (-q) (-1, 0) = X (p.1 + p.2) := by
    unfold p X positionCharacter chartCellMomentum
    congr 1
    norm_num <;> ring
  have h₃ : positionCharacter (-q) (0, -1) = X (p.1 + -p.2) := by
    unfold p X positionCharacter chartCellMomentum
    congr 1
    norm_num <;> ring
  have h₀ : positionCharacter (-q) 0 = X (p.1 + -p.1) := by simp [X, positionCharacter]
  change HasSum _ (X p.1 * (u * (Real.sin p.1 : ℂ) + v * (Real.sin p.2 : ℂ)))
  rw [hs, hs]
  have hv : X p.1 * (u * ((-Complex.I / 2) * (X p.1 - X (-p.1))) +
      v * ((-Complex.I / 2) * (X p.2 - X (-p.2)))) =
      (-Complex.I / 2) * (u * (positionCharacter (-q) (-1, -1) - positionCharacter (-q) 0) +
        v * (positionCharacter (-q) (-1, 0) - positionCharacter (-q) (0, -1))) := by
    rw [h₁, h₂, h₃, h₀, hx, hx, hx, hx]
    ring
  rw [hv]
  refine hsum.congr_fun fun x => ?_
  unfold preparedParentPrintedSineRow
  ring

/-- The printed local polynomial sampled on the actual receiving lattice.
Only the collapsed physical site has a fractional cell coordinate.
The two physical gradient stencils already lie on the integer cell lattice. -/
@[expose] noncomputable def preparedParentPrintedQuadraticStencil
    (D : InfraredShellData) (l : ℕ) (c : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ) :
    JetKernel chartCellFermi :=
  preparedParentQuadraticRow fun w x =>
    c w * preparedParentCarryRow (chartCellSamplingRadius D l)
      preparedParentCarryWhiteOffset (-x) +
    preparedParentPrintedSineRow (v w 0 + v w 1 - Complex.I * c w) (v w 0 - v w 1) x

/-- The sampled two-leg subtraction has the literal printed symbol
on the receiver plateau. The fractional offset is tested at the
same white momentum as the untrimmed quadratic. -/
theorem preparedParentPrintedQuadraticStencil_symbol
    (D : InfraredShellData) (l : ℕ) (c : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ)
    (w : Fin 2) (q : Momentum) (hq : momentumNorm q ≤ chartCellSamplingRadius D l) :
    (preparedParentPrintedQuadraticStencil D l c v).symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      preparedParentPrintedQuadraticLocal (c w) (v w 0) (v w 1) q := by
  unfold preparedParentPrintedQuadraticStencil
  rw [preparedParentQuadraticRow_symbol]
  let d := chartCellSamplingRadius D l
  let off := preparedParentCarryWhiteOffset
  have hπ : 2 * d < Real.pi := chartCellSampler_valid D l
  have h := carryRow_planeWave (chartCellSamplingRadius_pos D l) hπ (jetWhiteLabel w) q hq off
  have hp (x : Position) : Complex.exp (Complex.I * ((jetLabelSign (jetWhiteLabel w) *
      momentumPairing q (rgIntegerDisplacement (-x)) : ℝ) : ℂ)) = positionCharacter (-q) (-x) := by
    fin_cases w <;> simp [jetWhiteLabel, jetLabelSign, positionCharacter, momentumPairing,
      rgIntegerDisplacement] <;> ring
  have hval : Complex.exp (Complex.I * ((jetLabelSign (jetWhiteLabel w) *
      momentumPairing q (off.re, off.im) : ℝ) : ℂ)) =
      Complex.exp (((chartCellMomentum q).1 : ℂ) * Complex.I) := by
    congr 1
    fin_cases w <;> simp [off, preparedParentCarryWhiteOffset, jetWhiteLabel, jetLabelSign,
      chartCellMomentum, momentumPairing] <;> push_cast <;> ring
  rw [hval] at h
  simp_rw [hp] at h
  have ha := ((Equiv.neg Position).hasSum_iff.mpr h).mul_left (c w)
  have hb := printedSineRow_hasSum (v w 0 + v w 1 - Complex.I * c w) (v w 0 - v w 1) q
  have hsum := ha.add hb
  calc
    _ = _ := (hsum.congr_fun (fun x => by
      simp only [Function.comp_apply, Equiv.neg_apply, neg_neg, add_mul, mul_assoc, off])).tsum_eq
    _ = _ := by
      unfold preparedParentPrintedQuadraticLocal
      ring

end TiltedIsing.Impl.Reference.GMT17Printed
