-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
import TiltedIsing.Impl.Reference.PlaneWickInputConversion
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The signed weight of a marked root in a receiving Wick coefficient -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem markedWick_rootFieldFactors {r : ℕ} (f : Fin (r+1) → ℕ)
    (h : 0 < f 0 / 2) (w : ℂ) :
    ∃ (a : Fin (r+1) → ℂ), a 0 ^ (f 0 / 2) = w ∧
      (∀ k : Fin r, a k.succ = 1) ∧
      ∀ d : Fin (r+1) → ℂ, (∏ k, (a k * d k) ^ (f k / 2)) =
        w * ∏ k, d k ^ (f k / 2) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq w h
  let a : Fin (r+1) → ℂ := Fin.cases u (fun _ => 1)
  refine ⟨a, hu, fun _ => rfl, fun d => ?_⟩
  simp only [mul_pow, Finset.prod_mul_distrib, Fin.prod_univ_succ (f := fun k => a k ^ (f k / 2)),
    a, Fin.cases_zero, Fin.cases_succ, hu, one_pow, Finset.prod_const_one, mul_one]

/-- Rescaling only the marked input words rescales each complete untrimmed
Wick coefficient by the weight of its own root, including the unary term. -/
theorem routeB_markedWickRows_rootWeight_of_weighted
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap →
      ∀ {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (U V : NativePositionWords L)
        (w : I 1 → ℂ),
        (∀ l, V 0 l = U 0 l) → (∀ l, V 1 l = w l • U 1 l) →
        (∀ m l k, (L.directions m l k).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
        ∀ a : NativePositionMarkedWickIndex L,
          nativePositionMarkedUntrimmedRows L D g j V (.inr a) =
            w (a.1.2 0) • nativePositionMarkedUntrimmedRows L D g j U (.inr a) := by
  obtain ⟨cap, hCap, convertInput⟩ := selectedPositionPlaneRetainedSubset_inputConversion_of_weighted P
  refine ⟨cap, hCap, ?_⟩
  intro i g j D R hz κ hκ hcap I L U V w h0 h1 hDirs hMass a
  rcases a with ⟨⟨r,p⟩,⟨K,hK⟩⟩
  let f (k : Fin (r+1)) := L.degree _ (p k)
  let d (k : Fin (r+1)) : ℂ := if nativePositionTupleSector 1 k = 0 then 1 else (nativeDivisor D g j)⁻¹
  have hp : 0 < f 0 / 2 := by
    have he := L.even 1 (p 0)
    have hp := L.positive 1 (p 0)
    change Even (f 0) at he
    change 0 < f 0 at hp
    obtain ⟨k, hk⟩ := he
    omega
  obtain ⟨a, ha0, haTail, haProd⟩ := markedWick_rootFieldFactors f hp (w (p 0))
  let dirs (k : Fin (r+1)) := L.directions _ (p k)
  let keep := nativePositionTupleSource (m := 1) (r := r)
  let G := nativePositionShellGeometryP D g j
  have hSlots (k : Fin (r+1)) :
      Nonempty (Fin (f k) ⊕ Fin (nativePositionTupleSector 1 k).val) :=
    ⟨.inl ⟨0, L.positive _ (p k)⟩⟩
  have hInput (k : Fin (r+1)) : V _ (p k) = a k ^ (f k / 2) • U _ (p k) := by
    cases k using Fin.cases with
    | zero =>
      rw [ha0]
      exact h1 (p 0)
    | succ k =>
      rw [haTail k, one_pow, one_smul]
      exact h0 (p k.succ)
  have hConv := convertInput i g j hz κ hκ hcap K 0 dirs
    (fun k => hDirs _ (p k)) hSlots keep (fun k => U _ (p k)) a d 1 (fun k => hMass _ (p k))
  let X := K.coefficient G 0 dirs keep (fun k => U _ (p k)) (fun _ => 1) 1
  change K.coefficient G 0 dirs keep (fun k => V _ (p k)) d 1 =
    w (p 0) • K.coefficient G 0 dirs keep (fun k => U _ (p k)) d 1
  calc
    _ = K.coefficient G 0 dirs keep (fun k => U _ (p k)) (fun k => a k * d k) 1 :=
      (congrArg (fun Y => K.coefficient G 0 dirs keep Y d 1) (funext hInput)).trans hConv
    _ = (1 * ∏ k, (a k * d k) ^ (f k / 2)) • X :=
      K.coefficient_eq_smul_unit G 0 dirs keep (fun k => U _ (p k)) _ 1
    _ = w (p 0) • ((1 * ∏ k, d k ^ (f k / 2)) • X) := by
      rw [haProd d, smul_smul, one_mul, one_mul]
    _ = _ := congrArg (w (p 0) • ·)
      (K.coefficient_eq_smul_unit G 0 dirs keep (fun k => U _ (p k)) d 1).symm

end TiltedIsing.Impl.Reference.Packet7R1
