-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarHistorySigns
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import TiltedIsing.Impl.RG.ReferencePlanarReferenceFamily
import Mathlib.Tactic

/-! # Removing the common Haar translation before the finite-size comparison -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- A translation-invariant bounded test on the product torus has one free
Haar factor. The other variables have independent Haar law with the root fixed. -/
theorem referencePlanar_squareTorus_integral_eq_area_mul_pinned
    {r : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (root : Fin (r+1))
    (F : (Fin (r+1) → ReferenceUVSquareTorus L) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ z, ‖F z‖ ≤ B)
    (htrans : ∀ z t, F (fun i => z i + t) = F z) :
    let T := ReferenceUVSquareTorus L
    let I := {i : Fin (r+1) // i ≠ root}
    (∫ z, F z ∂Measure.pi (fun _ : Fin (r+1) => (volume : Measure T))) =
      (L : ℂ)^2 * ∫ z : I → T,
        F (fun i => if hi : i ≠ root then z ⟨i, hi⟩ else 0)
        ∂Measure.pi (fun _ : I => (volume : Measure T)) := by
  classical
  intro T I
  letI : (volume : Measure T).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod (volume : Measure (AddCircle L))).IsAddRightInvariant
    infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => T) root
  let e' := MeasurableEquiv.piCongrLeft (fun _ : I => T) (finSuccAboveEquiv root)
  let m := Measure.pi (fun _ : Fin r => (volume : Measure T))
  let m' := Measure.pi (fun _ : I => (volume : Measure T))
  have hsplit := (measurePreserving_piFinSuccAbove (fun _ : Fin (r+1) =>
    (volume : Measure T)) root).symm e
  have hcongr : MeasurePreserving e' m m' :=
    measurePreserving_piCongrLeft (fun _ : I => (volume : Measure T)) (finSuccAboveEquiv root)
  let G (p : T × (Fin r → T)) := F (e.symm p)
  have hG : Integrable G ((volume : Measure T).prod m) :=
    Integrable.of_bound (hF.comp e.symm.measurable).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p => hB (e.symm p))
  rw [← hsplit.integral_comp', integral_prod G hG]
  have hpin (t : T) :
      (∫ z, G (t,z) ∂m) = ∫ z, G (0,z) ∂m := by
    let sh := MeasurableEquiv.addRight (fun _ : Fin r => t)
    have hsh : MeasurePreserving sh m m :=
      measurePreserving_pi (fun _ : Fin r => (volume : Measure T))
        (fun _ : Fin r => (volume : Measure T))
        (fun _ => measurePreserving_add_right (volume : Measure T) t)
    have ht (z : Fin r → T) : G (t, sh z) = G (0,z) := by
      dsimp only [G]
      rw [← htrans (e.symm (0,z)) t]
      apply congrArg F
      funext i
      refine (Fin.forall_iff_succAbove (P := fun i =>
        e.symm (t, sh z) i = e.symm (0,z) i + t) root).mpr ⟨?_, ?_⟩ i
      · simp [e]
      · intro i
        simp [e, sh]
    rw [← hsh.integral_comp' (fun z => G (t,z))]
    simp only [ht]
  simp_rw [hpin]
  rw [integral_const, Measure.real_def, referenceUV_squareTorus_haarArea L hL,
    ENNReal.toReal_ofReal (sq_nonneg L), Complex.real_smul, Complex.ofReal_pow]
  congr 1
  rw [← hcongr.integral_comp']
  apply integral_congr_ae
  filter_upwards with z
  change F (e.symm (0,z)) = F (fun i => if hi : i ≠ root then (e' z) ⟨i, hi⟩ else 0)
  congr 1
  funext i
  refine (Fin.forall_iff_succAbove (P := fun i =>
    e.symm (0,z) i = if hi : i ≠ root then (e' z) ⟨i, hi⟩ else 0) root).mpr ⟨?_, ?_⟩ i
  · simp [e]
  · intro k
    have hk : root.succAbove k ≠ root := Fin.succAbove_ne _ _
    simp only [dif_pos hk]
    have he : (finSuccAboveEquiv root) k = ⟨_, hk⟩ := rfl
    rw [← he]
    dsimp only [e']
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [e]

set_option backward.isDefEq.respectTransparency false in
open Grassmann in
/-- The ordinary Haar translates of a tested even BBF history are jointly
translation-invariant on the torus. The proof first shifts all lifted slots
and then removes the representative changes using the signs. -/
theorem referencePlanar_torusHistory_jointTranslation
    {V : Type*} [Fintype V] [LinearOrder V] {q n q' d : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+n)) (ha : ∀ v, Even (a.words v).length)
    (hn : Even n) (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin q') (out : (Fin n ⊕ Fin q') → ℝ × ℝ) (own : Fin q' → V)
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (Z : V → ReferenceUVSquareTorus L) (t : ReferenceUVSquareTorus L) :
    let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) own
    let pair (z : V → ℝ × ℝ) :=
      let v := fun i => out i + z (owner i)
      let C := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
        (fun i => x i + z (a.blackVertex i)) (fun j => y j + z (a.whiteVertex j))
      (referenceUV_liftSign (referenceUV_wrapImages L j v) * F (referenceUV_wrapReanchor L j v)) *
        referenceUV_markedDensity a id id e C u S H
    pair (fun v => referenceUV_squareCellLift L (Z v + t)) =
      pair (fun v => referenceUV_squareCellLift L (Z v)) := by
  intro owner pair
  let z := fun v => referenceUV_squareCellLift L (Z v)
  let b := referenceUV_squareCellLift L t
  let z' := fun v => z v + b
  have hquot (v : V) : referenceUV_toSquareTorus L (referenceUV_squareCellLift L (Z v + t)) =
      referenceUV_toSquareTorus L (z' v) := by
    rw [referenceUV_squareCellLift_quotient]
    change Z v + t = referenceUV_toSquareTorus L (z v) + referenceUV_toSquareTorus L b
    rw [show referenceUV_toSquareTorus L (z v) = Z v from referenceUV_squareCellLift_quotient L _,
      show referenceUV_toSquareTorus L b = t from referenceUV_squareCellLift_quotient L _]
  have hLift := referencePlanar_torusHistory_wrappedTest_eq_of_quotientTranslations
    a ha hn e u S H L hL M h N χ ψ x y j out own F z'
    (fun v => referenceUV_squareCellLift L (Z v + t)) hquot
  change pair (fun v => referenceUV_squareCellLift L (Z v + t)) = pair z' at hLift
  change pair (fun v => referenceUV_squareCellLift L (Z v + t)) = pair z
  rw [hLift]
  let v (z : V → ℝ × ℝ) := fun i => out i + z (owner i)
  have hv (i : Fin n ⊕ Fin q') : v z' i = v z i + b := (add_assoc _ _ _).symm
  have hr : referenceUV_wrapReanchor L j (v z') = referenceUV_wrapReanchor L j (v z) := by
    funext i
    change referenceUV_squareCellLift L (referenceUV_toSquareTorus L (v z' i - v z' j)) = _
    rw [hv i, hv j, add_sub_add_right_eq_sub]
    rfl
  have hs : referenceUV_wrapImages L j (v z') = referenceUV_wrapImages L j (v z) := by
    funext i
    unfold referenceUV_wrapImages
    rw [hr, hv i, hv j, add_sub_add_right_eq_sub]
  have hc : referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
      (fun i => x i + z' (a.blackVertex i)) (fun i => y i + z' (a.whiteVertex i)) =
      referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
      (fun i => x i + z (a.blackVertex i)) (fun i => y i + z (a.whiteVertex i)) := by
    ext i k
    simp only [referenceUV_torusOccurrenceCovariance_eq_band, referenceUV_bandOccurrenceCovariance,
      Matrix.of_apply, z', ← add_assoc, add_sub_add_right_eq_sub]
  let C (z : V → ℝ × ℝ) := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
    (fun i => x i + z (a.blackVertex i)) (fun k => y k + z (a.whiteVertex k))
  change (referenceUV_liftSign (referenceUV_wrapImages L j (v z')) *
    F (referenceUV_wrapReanchor L j (v z'))) * referenceUV_markedDensity a id id e (C z') u S H =
    (referenceUV_liftSign (referenceUV_wrapImages L j (v z)) *
      F (referenceUV_wrapReanchor L j (v z))) * referenceUV_markedDensity a id id e (C z) u S H
  have hC : C z' = C z := hc
  rw [hr, hs, hC]

end TiltedIsing.Impl.RG
