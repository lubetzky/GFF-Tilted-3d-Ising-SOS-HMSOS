-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickDisplacement
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickPairing
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing

import Mathlib.Tactic

/-! # Occurrence anchors for the grouped sine leaf -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- At fixed leg labels, the sine child vanishes unless those labels
are a permutation of its same-flavor zero-jet word. -/
theorem sineSlope_value_eq_zero_of_no_perm (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    (l : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (h : ∀ π : Equiv.Perm (Fin 2), l ∘ π ≠ jetQuadraticWord w JetMultiIndex.zero) :
    (sineSlope p w a).value 2 l x = 0 := by
  classical
  change jetAntisymmetrize _ 2 l x = _
  simp [jetAntisymmetrize, jetRestoreRelative, h]

/-- The actual coefficient at a complete two-slot label retains the
exterior sign and the factor one half. The ordering is determined by
the labels, leaving the contracted site available for the signed sum. -/
theorem sineSlope_value_of_perm (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2))
    (hπ : l ∘ π = jetQuadraticWord w JetMultiIndex.zero) :
    (sineSlope p w a).value 2 l x =
      (Equiv.Perm.sign π : ℂ) * ((2 : ℂ)⁻¹ *
        (if x (π 1) - x (π 0) = sineAxis a then Complex.I
          else if x (π 1) - x (π 0) = -sineAxis a then -Complex.I else 0)) := by
  classical
  have hl : Function.Injective l := by
    intro i j he
    have hh := (jetQuadraticWord_injective w JetMultiIndex.zero)
      (show (jetQuadraticWord w JetMultiIndex.zero) (π.symm i) =
        (jetQuadraticWord w JetMultiIndex.zero) (π.symm j) by
          rw [← hπ]
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he)
    exact π.symm.injective hh
  have hu (τ : Equiv.Perm (Fin 2)) (ht : l ∘ τ = jetQuadraticWord w JetMultiIndex.zero) :
      τ = π := by
    apply Equiv.ext
    intro i
    exact hl (congrFun (ht.trans hπ.symm) i)
  have hb : InfraredBalancedLabels (fun i => (l (π i)).1) := by
    change InfraredBalancedLabels (fun i => ((l ∘ π) i).1)
    rw [hπ]
    exact jetQuadraticWord_balanced w JetMultiIndex.zero
  change jetAntisymmetrize _ 2 l x = _
  unfold jetAntisymmetrize
  rw [Finset.sum_eq_single π]
  · simp [jetRestoreRelative, hπ, hb, jetQuadraticWord_momentum,
      renormalizedLatticeCharacter, sourceMomentumDot, sineAxis, mul_left_comm]
    split_ifs <;> simp_all
  · intro τ _ hne
    have hn : l ∘ τ ≠ jetQuadraticWord w JetMultiIndex.zero := fun ht => hne (hu τ ht)
    simp [jetRestoreRelative, hn]
  · simp

private theorem sineAxis_ne_neg (a : Fin 2) : sineAxis a ≠ -sineAxis a := by
  fin_cases a
  · intro h
    have he := congrArg Prod.fst h
    norm_num [sineAxis] at he
  · intro h
    have he := congrArg Prod.snd h
    norm_num [sineAxis] at he

/-- With either slot pinned, the only two coefficients are the signed
Wick weights, times the fixed orientation and exterior phase. This
holds pointwise on the two branches of the displacement. -/
theorem sineSlope_value_at_wickSite (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2))
    (hπ : l ∘ π = jetQuadraticWord w JetMultiIndex.zero) (moveBlack b : Bool)
    (hx : x (π (if moveBlack then 0 else 1)) =
      sineWickSite (some a) (x (π (if moveBlack then 1 else 0))) b) :
    (sineSlope p w a).value 2 l x =
      (Equiv.Perm.sign π : ℂ) * (if moveBlack then -Complex.I else Complex.I) *
        (sineWickWeight (some a) b : ℂ) := by
  rw [sineSlope_value_of_perm p w a l x π hπ]
  have hn := sineAxis_ne_neg a
  cases moveBlack <;> cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, sineWickSite, sineWickWeight,
      Option.elim_some] at hx ⊢
  · rw [hx, sub_sub_cancel_left]
    push_cast
    simp [Ne.symm hn]
    ring
  · rw [hx, add_sub_cancel_left]
    push_cast
    simp
    ring
  · rw [hx, sub_sub_cancel]
    push_cast
    simp
    ring
  · rw [hx, sub_add_cancel_left]
    push_cast
    simp [Ne.symm hn]
    ring

/-- The two slots of a quadratic child can be ordered with the moving
slot contracted and the fixed slot retained whenever the child has a
retained occurrence. The choice only uses the complete occurrence word. -/
theorem wickHistory_sineChild_slots {r q n : ℕ}
    [Nontrivial (Fin (r + 1))]
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (child : Fin (r + 1)) (hlen : (d.words child).length = 2) :
    ∃ (fixed moving : Fin (d.words child).length) (i : Fin (q + q)),
      fixed ≠ moving ∧ (d.words child).get moving = Fin.castAdd n i ∧
        (∀ (j : Fin (d.words child).length) (k : Fin n),
          (d.words child).get j = Fin.natAdd (q + q) k → j = fixed) := by
  obtain ⟨i, moving, hmove⟩ := wickHistory_exists_contracted_childSlot d h child
  let fixed := Fin.cast hlen.symm (Equiv.swap (0 : Fin 2) 1 (Fin.cast hlen moving))
  have hfixed : fixed ≠ moving := by
    intro he
    have hc := congrArg (Fin.cast hlen) he
    simp only [fixed, Fin.cast_cast, Fin.cast_eq_self] at hc
    generalize Fin.cast hlen moving = m at hc
    fin_cases m <;> simp at hc
  refine ⟨fixed, moving, i, hfixed, hmove, ?_⟩
  intro l k hret
  have hne : l ≠ moving := by
    intro he
    subst l
    have he := congrArg Fin.val (hmove.symm.trans hret)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at he
    omega
  have hcast (a b : Fin (d.words child).length) (hn : a ≠ b) :
      Fin.cast hlen a ≠ Fin.cast hlen b := fun he => hn (Fin.cast_injective _ he)
  apply Fin.cast_injective hlen
  have h₁ := hcast l moving hne
  have h₂ := hcast fixed moving hfixed
  generalize Fin.cast hlen l = a at h₁ ⊢
  generalize Fin.cast hlen fixed = b at h₂ ⊢
  generalize Fin.cast hlen moving = c at h₁ h₂
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- In centered coordinates the displacement of the moving occurrence
adds to the old position of the fixed occurrence. This is valid for a
pinned retained slot and for a pinned contracted slot. -/
theorem wickSineChild_spatialSite {r N : ℕ}
    (d : GaussianOccurrenceFamily (Fin r) N) (root : Fin r)
    (pivot : (i : Fin r) → Fin (d.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d pivot)
    (x : {x : Fin r → Pt // x root = 0}) (i : Fin r) (k : Fin (d.words i).length) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm (y,x)).val
    (z ((d.words i).get k)).2 =
      (z ((d.words i).get (pivot i))).2 + ((y i).val k).2 := by
  dsimp only
  rw [jetKernelOneStepSpatialEquiv_symm_word d root pivot y x i k,
    jetKernelOneStepSpatialEquiv_symm_word d root pivot y x i (pivot i)]
  rw [(y i).property, zero_add, add_comm]

end TiltedIsing.Impl.RG.Packet3
