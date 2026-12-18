-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourSign
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareFastOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareFastOrbit
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedContraction
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareRetainedOrder
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChartOrdering
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectedWick
import Mathlib.Tactic

/-! # Signed fast complement with an arbitrary retained-word weight -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- At a fixed physical placement the sum over fast-first orders can retain
any weight on the ordered retained word. In particular the weight may
carry a second signed contraction on that exact retained word. -/
theorem printedPreparedContour_physicalDet_weighted_eq_orderedSelection {s d m : ℕ}
    (L : Position → Position → ℂ) (hskew : ∀ a b, L a b = -L b a)
    (hsame : ∀ a b, chartSiteParity a = chartSiteParity b → L a b = 0)
    (degree : Fin s → ℕ)
    (hl : (planeSlots degree).length = m + m + 2 * (d + 1))
    (x : PlaneSlot degree → Position) (G : (Fin (2 * (d + 1)) → PlaneSlot degree) → ℂ) :
    let n := 2 * (d + 1)
    let l := planeSlots degree
    let Y (i : Fin (m + m + n)) := l.get (Fin.cast hl.symm i)
    let C (a b : PlaneSlot degree) := L (x a) (x b)
    let W (σ : Equiv.Perm (Fin (m + m + n))) :=
      (Matrix.of fun i j : Fin m =>
        let a := Y (σ (Fin.castAdd n (Fin.castAdd m i)))
        let b := Y (σ (Fin.castAdd n (Fin.natAdd m j)))
        if chartSiteParity (x a) = 0 ∧ chartSiteParity (x b) = 1 then C a b else 0).det *
      G (fun i : Fin n => Y (σ (Fin.natAdd (m + m) i)))
    (pairNormalization m / (m.factorial : ℂ)^2) *
      (∑ σ, (Equiv.Perm.sign σ : ℂ) * W σ) =
      ∑ e : Fin n ↪ PlaneSlot degree,
        let A : PlaneWickDatum s d := ⟨degree, e, fun _ => (0, 0)⟩
        let fast := planeInternalSlots A
        planeExternalSign A * planePfaffian C fast.length fast * G e := by
  classical
  intro n l Y C W
  let slotEquiv := List.Nodup.getEquivOfForallMemList l (planeSlots_nodup degree) (fun b => planeSlots_mem b)
  let E := (finCongr hl.symm).trans slotEquiv
  let B := Equiv.embeddingCongr (Equiv.refl (Fin n)) E
  let A (e : Fin n ↪ Fin (m + m + n)) : PlaneWickDatum s d :=
    ⟨degree, B e, fun _ => (0, 0)⟩
  have hA (e : Fin n ↪ Fin (m + m + n)) (i : Fin n) : (A e).external i = Y (e i) := rfl
  have hLen (e : Fin n ↪ Fin (m + m + n)) : (planeInternalSlots (A e)).length = m + m := by
    have h := barePrinted_slotLength (A e)
    change l.length = (planeInternalSlots (A e)).length + n at h
    rw [hl] at h
    omega
  have hLift (e : Fin n ↪ Fin (m + m + n)) :
      ∃ σ : Equiv.Perm (Fin (m + m + n)),
        (∀ i : Fin n, σ (Fin.natAdd (m + m) i) = e i) ∧
        (∀ i : Fin (m + m), Y (σ (Fin.castAdd n i)) =
          (planeInternalSlots (A e)).get (Fin.cast (hLen e).symm i)) ∧
        (Equiv.Perm.sign σ : ℂ) = planeExternalSign (A e) := by
    obtain ⟨σ, hR, hF, hS⟩ := printedPreparedBare_fastFirstShuffle (A e)
    let h : (planeInternalSlots (A e)).length + n = m + m + n := congrArg (· + n) (hLen e)
    let ρ := (finCongr h).permCongr σ
    refine ⟨ρ, ?_, ?_, ?_⟩
    · intro i
      apply E.injective
      have H := hR i
      change l.get _ = (A e).external i at H
      rw [hA] at H
      change Y (ρ (Fin.natAdd (m + m) i)) = Y (e i)
      have hCast : Fin.cast h.symm (Fin.natAdd (m + m) i) =
          Fin.natAdd (planeInternalSlots (A e)).length i := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_natAdd]
        rw [hLen e]
      simpa only [Y, ρ, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
        hCast, Fin.cast_cast] using H
    · intro i
      have hCast : Fin.cast h.symm (Fin.castAdd n i) =
          Fin.castAdd n (Fin.cast (hLen e).symm i) := rfl
      simpa only [Y, ρ, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
        hCast, Fin.cast_cast] using hF (Fin.cast (hLen e).symm i)
    · change (Equiv.Perm.sign ((finCongr h).permCongr σ) : ℂ) = _
      rw [Equiv.Perm.sign_permCongr]
      exact hS
  choose P hP hFast hSign using hLift
  rw [printedPreparedBare_sum_by_retainedEmbedding_of_lift P hP W, Finset.mul_sum]
  apply Fintype.sum_equiv B
  intro e
  let fast := planeInternalSlots (A e)
  let Q (u : Equiv.Perm (Fin (m + m))) :=
    let b (i : Fin m) := fast.get (Fin.cast (hLen e).symm (u (Fin.castAdd m i)))
    let w (j : Fin m) := fast.get (Fin.cast (hLen e).symm (u (Fin.natAdd m j)))
    (Matrix.of fun i j : Fin m =>
      if chartSiteParity (x (b i)) = 0 ∧ chartSiteParity (x (w j)) = 1 then C (b i) (w j) else 0).det
  have hW (u : Equiv.Perm (Fin (m + m))) : W (P e * extendBareFastOrder u) =
      Q u * G (A e).external := by
    let σ : Equiv.Perm (Fin (m + m + n)) := P e * extendBareFastOrder u
    change W σ = _
    have hR (i : Fin n) : Y (σ (Fin.natAdd (m + m) i)) = (A e).external i := by
      dsimp only [σ]
      rw [Equiv.Perm.mul_apply, extendBareFastOrder_external, hP, hA]
    have hF (i : Fin (m + m)) : Y (σ (Fin.castAdd n i)) =
        fast.get (Fin.cast (hLen e).symm (u i)) := by
      dsimp only [σ]
      rw [Equiv.Perm.mul_apply, extendBareFastOrder_fast, hFast]
    simp only [W, hR, hF, Q]
  change (pairNormalization m / (m.factorial : ℂ)^2) *
      ((Equiv.Perm.sign (P e) : ℂ) *
        ∑ u, (Equiv.Perm.sign u : ℂ) * W (P e * extendBareFastOrder u)) = _
  simp_rw [hW, ← mul_assoc (Equiv.Perm.sign _ : ℂ)]
  rw [← Finset.sum_mul, hSign]
  have hPf := contour_fastOrbit_eq_pfaffian L hskew hsame x fast (planeInternalSlots_nodup (A e)) (hLen e)
  change (pairNormalization m / (m.factorial : ℂ)^2) *
    (∑ u, (Equiv.Perm.sign u : ℂ) * Q u) = planePfaffian C fast.length fast at hPf
  change _ = planeExternalSign (A e) * planePfaffian C fast.length fast *
    G (A e).external
  rw [← hPf]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
