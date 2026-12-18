-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorExteriorSingleton
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorExteriorTable
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPreparationCutoff
import Mathlib.Tactic

/-! # The local source insertion and the physical prepared interaction -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann

private theorem singletonSourceLocal_ordered
    (e : CoefficientRgEdge) (l : Fin 2 → Fin 2 → ℂ) (i j : Fin 2)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → ℤ × ℤ) :
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
    bilinear e (sourceLocal e l) α m x =
      if m = (fun _ => JetMultiIndex.zero) ∧ x = 0 then l i j else 0 := by
  intro α
  have hb : (α 0).val % 2 = 0 := by
    change (jetBlackLabel i).val % 2 = 0
    fin_cases i <;> decide
  have hw : (α 1).val % 2 = 1 := by
    change (jetWhiteLabel j).val % 2 = 1
    fin_cases j <;> decide
  have hi : infraredLabelFlavor (α 0) = i := by
    change infraredLabelFlavor (jetBlackLabel i) = i
    fin_cases i <;> decide
  have hj : infraredLabelFlavor (α 1) = j := by
    change infraredLabelFlavor (jetWhiteLabel j) = j
    fin_cases j <;> decide
  have huniq (π : Equiv.Perm (Fin 2)) (h : (α (π 0)).val % 2 = 0) : π = 1 := by
    have h0 : π 0 = 0 := by
      have hπ := (π 0).isLt
      by_contra hn
      have h1 : π 0 = 1 := Fin.ext (by
        have hv : (π 0).val ≠ 0 := fun hv => hn (Fin.ext hv)
        omega)
      rw [h1, hw] at h
      contradiction
    apply Equiv.ext
    intro b
    change π b = b
    fin_cases b
    · exact h0
    · apply Fin.ext
      have hn : π 1 ≠ 0 := fun he => (by decide : (1 : Fin 2) ≠ 0)
        (π.injective (he.trans h0.symm))
      have hv : (π 1).val ≠ 0 := fun he => hn (Fin.ext he)
      have ht := (π 1).isLt
      change (π 1).val = 1
      omega
  unfold bilinear
  rw [sourceLocal_eq_alternating_sited]
  unfold jetKernelOneStepAlternating
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 2))]
  · have hx : (∀ b : Fin 2, x b + anchor e = anchor e) ↔ x = 0 := by
      constructor
      · intro h
        funext b
        exact add_right_cancel ((h b).trans (zero_add _).symm)
      · rintro rfl b
        simp
    change (((2 : ℕ).factorial : ℂ)⁻¹) *
        ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℂ) *
          if (α 0).val % 2 = 0 ∧ (α 1).val % 2 = 1 ∧ m = (fun _ => JetMultiIndex.zero) ∧
            (∀ b, x b + anchor e = anchor e) then
            2 * l (infraredLabelFlavor (α 0)) (infraredLabelFlavor (α 1)) else 0) = _
    simp only [hb, hw, hi, hj, hx, true_and, map_one, Int.cast_one, one_mul]
    split_ifs <;> norm_num [Nat.factorial_two] <;> ring
  · intro π _ hπ
    simp only [Function.comp_apply, show ¬ (α (π 0)).val % 2 = 0 from fun h => hπ (huniq π h),
      false_and, ite_false, mul_zero]
  · simp

/-- In the black-white order, an anchored prescribed insertion gives
its already normalized matrix entry in source-relative Fourier units.
The absolute anchor phases are restored by
`prescribedSingleton_projectedWord`. -/
theorem prescribedSourceLocal_symbol
    (e : CoefficientRgEdge) (l : Fin 2 → Fin 2 → ℂ) (i j : Fin 2)
    (q : Fin 2 → ℝ × ℝ) :
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
    sourceBilinearSymbol α (bilinear e (sourceLocal e l) α) q = l i j := by
  intro α
  let z : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
  have hp (m : Fin 2 → JetMultiIndex) (x : Fin 2 → ℤ × ℤ) :
      bilinear e (sourceLocal e l) α m x =
        if m = z ∧ x = 0 then l i j else 0 :=
    singletonSourceLocal_ordered e l i j m x
  unfold sourceBilinearSymbol
  simp only [hp]
  rw [Finset.sum_eq_single z]
  · simp only [z, true_and]
    rw [tsum_eq_single (0 : Fin 2 → ℤ × ℤ)]
    · simp [jetSymbolPhase, momentumPairing, rgIntegerDisplacement, jetWordMultiplier]
    · intro x hx
      simp [hx]
  · intro m _ hm
    simp only [hm, false_and, ite_false, zero_mul, tsum_zero]
  · simp

/-- The actual prescribed singleton restores the zero-momentum read
of the same ordered carry with its incoming divisor already applied. -/
theorem prescribedSourceLocal_symbol_eq_normalizedRead
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (K : PosWord → Raw) (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2)
    (q : Fin 2 → ℝ × ℝ) :
    let C := physicalKernelChart A false
    let h := (PhysicalT2BulkHistory.state A V k).1
    let U := sourceInput A V K k
    let ζ := PhysicalT2BulkHistory.divisor A V k
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
    let l := fun w w' => C.sourceRead h U e ![jetBlackLabel w, jetWhiteLabel w'] / ζ
    sourceBilinearSymbol α (bilinear e (sourceLocal e l) α) q =
      ζ⁻¹ * sourceBilinearSymbol α (bilinear e (orderedField (C.pair h) U [e]) α) 0 := by
  intro C h U ζ α l
  rw [show sourceBilinearSymbol α (bilinear e (sourceLocal e l) α) q = l i j from
    prescribedSourceLocal_symbol e l i j q]
  exact div_eq_inv_mul _ _

/-- At a test where the remainder subtracts the full local
symbol, the prescribed singleton restores precisely that symbol.
The ordered carry consequently uses one incoming divisor. -/
theorem sourceInputSingleton_symbol_eq_normalizedCarry_of_f54
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (K : PosWord → Raw) (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2)
    (q : Fin 2 → ℝ × ℝ) :
    let C := physicalKernelChart A false
    let h := (PhysicalT2BulkHistory.state A V k).1
    let W := orderedField (C.pair h) (sourceInput A V K k) [e]
    let ζ := PhysicalT2BulkHistory.divisor A V k
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
    let R := bilinear e (C.sourceR (k+1) e W) α
    let B := bilinear e W α
    (∀ m, Summable (fun x => R m x * jetSymbolPhase α q x)) →
    sourceBilinearSymbol α R q =
      sourceBilinearSymbol α B q - sourceBilinearSymbol α B 0 →
    sourceBilinearSymbol α (bilinear e (sourceInput A V K (k+1) [e]) α) q =
      ζ⁻¹ * sourceBilinearSymbol α B q
    := by
  intro C h W ζ α R B hSum hF54
  let l := fun a b =>
    C.sourceRead h (sourceInput A V K k) e ![jetBlackLabel a, jetWhiteLabel b] / ζ
  let L := bilinear e (sourceLocal e l) α
  have hK : bilinear e (sourceInput A V K (k+1) [e]) α =
      fun m x => ζ⁻¹ * R m x + L m x := by
    rw [sourceInput_succ_cons]
    funext m x
    change ζ⁻¹ ^ (2 / 2 : ℕ) * R m x + L m x = _
    norm_num
  have hLocal : sourceBilinearSymbol α L q = ζ⁻¹ * sourceBilinearSymbol α B 0 :=
    prescribedSourceLocal_symbol_eq_normalizedRead A V K k e i j q
  have hS : ∀ m, Summable (fun x => L m x * jetSymbolPhase α q x) := by
    intro m
    apply summable_of_ne_finset_zero (s := {0})
    intro x hx
    have h0 : x ≠ 0 := fun h => hx (Finset.mem_singleton.mpr h)
    have lzero : L m x = 0 := by
      rw [show L m x = (if m = (fun _ => JetMultiIndex.zero) ∧ x = 0 then l i j else 0) from
        singletonSourceLocal_ordered e l i j m x]
      simp only [h0, and_false, ite_false]
    rw [lzero, zero_mul]
  have hAdd : sourceBilinearSymbol α (fun m x => ζ⁻¹ * R m x + L m x) q =
      ζ⁻¹ * sourceBilinearSymbol α R q + sourceBilinearSymbol α L q := by
    unfold sourceBilinearSymbol
    simp only [add_mul, mul_assoc]
    simp_rw [(fun m => ((hSum m).mul_left ζ⁻¹).tsum_add (hS m)), tsum_mul_left,
      add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hK, hAdd, hF54, hLocal, mul_sub, sub_add_cancel]

/-- At every depth the prepared model interaction is the sum of the
prepared bulk and transported defect on the original physical grid.
The two summands share the same field conversion. The only required
vacua are those used to open earlier shells. -/
theorem preparedInteraction_eq_preparedBulk_add_preparedDefect_of_incoming_vacua
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw)
    (Z : CoefficientRgFiniteSource E → Algebra G.modes) (m k : ℕ)
    (X : CoefficientRgFiniteSource E) (hEven : GrassmannEven (Z X))
    (hVac : ∀ j < k, grassmannScalarPart G.modes (moment G A V Z j X) ≠ 0) :
    preparedInteraction G A V Z k X =
      preparedBulk G A V K m k X + preparedDefect G A V k (defect G A V K Z m k X) := by
  cases k with
  | zero =>
    change connected G (Z X) =
      bulk G A V K m 0 X + (connected G (Z X) - bulk G A V K m 0 X)
    abel
  | succ k =>
    have h := (reconstruct_of_incoming_vacua G A V K Z m k X hEven
      (fun j hj => hVac j (Nat.lt_succ_of_le hj))).1
    simp only [preparedInteraction, preparedBulk, preparedDefect, Nat.succ_ne_zero, ite_false,
      ← map_add, ← h]
    abel

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

