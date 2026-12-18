-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource

import TiltedIsing.Impl.RG.JetKernelFormNull
import TiltedIsing.Impl.RG.RenormalizedTreeCovariantKernels
import Mathlib.Tactic

/-! # Translation of the prescribed local source table -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private theorem sourceLocal_black_label (a : Fin 4) (h : a.val % 2 = 0) :
    jetBlackLabel (infraredLabelFlavor a) = a := by
  fin_cases a <;> first | rfl | contradiction

private theorem sourceLocal_white_label (a : Fin 4) (h : a.val % 2 = 1) :
    jetWhiteLabel (infraredLabelFlavor a) = a := by
  fin_cases a <;> first | rfl | contradiction

/-- When the source pin is moved, its prescribed local coefficients
transform by the two field phases. This holds for off-diagonal flavor
entries as well, with the phase product taken on the actual field labels. -/
theorem sourceLocal_translate_with_phases (e f : CoefficientRgEdge) (t : Pt)
    (ht : anchor f = anchor e + t) (c : Fin 2 → Fin 2 → ℂ) (phase : Fin 4 → ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    sourceLocal f (fun v w => c v w * (phase (jetBlackLabel v) * phase (jetWhiteLabel w)))
      n a (fun i => x i + t) = sourceLocal e c n a x * ∏ i, phase (a i).1 := by
  classical
  by_cases hn : n = 2
  · subst n
    have hx : (fun i => x i + t - anchor f) = fun i => x i - anchor e := by
      funext i
      rw [ht]
      abel
    simp only [sourceLocal, liftBilinear, sourceRGRawSector, dite_true, hx,
      sourceBilinearAlternating, jetKernelOneStepAlternating, Function.comp_apply]
    rw [mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℂ => (Nat.factorial 2 : ℂ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro π _
    split_ifs with h
    · rw [sourceLocal_black_label _ h.1, sourceLocal_white_label _ h.2.1]
      have hp : phase (a (π 0)).1 * phase (a (π 1)).1 = ∏ i, phase (a i).1 := by
        simpa only [Fin.prod_univ_two, Function.comp_apply] using
          Equiv.prod_comp π (fun i : Fin 2 => phase (a i).1)
      rw [← hp]
      ring
    · simp
  · simp [sourceLocal, liftBilinear, sourceRGRawSector, hn]

/-- With the chart's phases, a source carried from the relative pin
to the physical pin acquires the character of its black and white
Fermi momenta. The rotated local table has the same entry moduli. -/
theorem sourceLocal_translate_character (p : Fin 2 → ℝ × ℝ)
    (e f : CoefficientRgEdge) (t : Pt) (ht : anchor f = anchor e + t)
    (c : Fin 2 → Fin 2 → ℂ) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let c' := fun v w => c v w * renormalizedLatticeCharacter (p v - p w) t
    sourceLocal f c' n a (fun i => x i + t) =
      sourceLocal e c n a x * renormalizedLatticeCharacter (jetWordMomentum p a) t ∧
      ∀ v w, ‖c' v w‖ = ‖c v w‖ := by
  intro c'
  let phase (l : Fin 4) := renormalizedLatticeCharacter
    (infraredSignedMomentum l (p (infraredLabelFlavor l))) t
  have hWord (k : ℕ) (b : Fin k → JetLeg) :
      renormalizedLatticeCharacter (jetWordMomentum p b) t = ∏ i, phase (b i).1 :=
    renormalizedLatticeCharacter_sum _ _
  have hPhase (v w : Fin 2) : phase (jetBlackLabel v) * phase (jetWhiteLabel w) =
      renormalizedLatticeCharacter (p v - p w) t := by
    rw [← jetWordMomentum_quadratic p v w JetMultiIndex.zero JetMultiIndex.zero, hWord, Fin.prod_univ_two]
    rfl
  exact ⟨by simpa only [c', hWord, hPhase] using
      sourceLocal_translate_with_phases e f t ht c phase n a x,
    fun v w => by simp [c']⟩

/-- Source preparation preserves the field character under translation
with the rotated local table. The fixed normalization multiplies the
positive remainder in the same units at both pins. -/
theorem KernelChart.sourceInput_positive_translate_of_remainder {D : KernelChart} {j : ℕ}
    (u v : KernelState D j) (hRatio : KernelChart.z v.1 = KernelChart.z u.1)
    (R S : PosWord → Raw) (Γ Δ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (e f : PosWord) (t : Pt)
    (ht : anchor f.1 = anchor e.1 + t) (hSingleton : f.2 = [] ↔ e.2 = [])
    (hLocal : ∀ b w, Δ f.1 b w =
      Γ e.1 b w * renormalizedLatticeCharacter (D.p b - D.p w) t)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hR : S f n a (fun i => x i + t) =
      R e n a x * renormalizedLatticeCharacter (jetWordMomentum D.p a) t) :
    D.sourceInput v S Δ (f.1 :: f.2) n a (fun i => x i + t) =
      D.sourceInput u R Γ (e.1 :: e.2) n a x *
        renormalizedLatticeCharacter (jetWordMomentum D.p a) t := by
  simp only [KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize, hRatio, hR]
  by_cases h : j ≠ 0 ∧ e.2 = []
  · have hf : j ≠ 0 ∧ f.2 = [] := ⟨h.1, hSingleton.mpr h.2⟩
    have hΔ : Δ f.1 = fun b w => Γ e.1 b w * renormalizedLatticeCharacter (D.p b - D.p w) t :=
      funext fun b => funext (hLocal b)
    rw [ite_eq_left h, ite_eq_left hf, hΔ,
      (sourceLocal_translate_character D.p e.1 f.1 t ht (Γ e.1) n a x).1]
    ring
  · have hf : ¬ (j ≠ 0 ∧ f.2 = []) := fun h' => h ⟨h'.1, hSingleton.mp h'.2⟩
    rw [ite_eq_right h, ite_eq_right hf]
    simp only [add_zero]
    ring

end TiltedIsing.Impl.RG.Packet3
