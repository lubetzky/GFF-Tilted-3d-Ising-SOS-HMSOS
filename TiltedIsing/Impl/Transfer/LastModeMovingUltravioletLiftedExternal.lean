-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageExternalLines
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalExternalFields
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
import Mathlib.Tactic

/-! # External images with the moving forest's input lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped BigOperators Classical

/-- The planar external line, with both coordinates in the physical lattice
and with the first-step orientation phases at the two lifted endpoints. -/
@[expose] noncomputable def lastModeUltravioletPlanarExternal
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (x z : HexCoord) : ℂ :=
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  (τ (R x))⁻¹ * τ (R z) * firstIntegrationExternalKernel
    D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0 (R (x - z))

/-- With an input lift fixed, summing the output lift gives the actual
torus external line. Either orientation of the surviving field uses the
same displacement reindexing, with its sign determined by the colour
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletExternal_hasSum_at_inputLift
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (x z : HexCoord) (p : rgPeriodLattice T.basis) (outFirst : Bool) :
    let R := torusFirstStepModeCoordinates
    let Γ := rgPeriodLattice T.basis
    let f := lastModeUltravioletPlanarExternal D y
    HasSum (fun q : Γ => if outFirst then f (x + q.val) (z + p.val)
      else f (z + p.val) (x + q.val))
      (torusFirstStepActualExternalQuotientValue (T := T) D y 0
        (↑(R (if outFirst then x - z else z - x)) : HexCoord ⧸ torusFirstStepModePeriodLattice T)) := by
  intro R Γ f
  let E := torusFirstStep_periodModeEquiv T
  obtain ⟨_, _, H⟩ := torusFirstStep_externalPair_weightedImage_hasSum D
  cases outFirst
  · let e : Γ ≃ torusFirstStepModePeriodLattice T := (Equiv.subLeft p).trans E.toEquiv
    refine (e.hasSum_iff.mpr (H T y 0 z x).1).congr_fun fun q => ?_
    exact (torusFirstStep_externalPairImage_eq_principal_at_lifts T D y 0 z x p q).symm
  · let e : Γ ≃ torusFirstStepModePeriodLattice T := (Equiv.subRight p).trans E.toEquiv
    refine (e.hasSum_iff.mpr (H T y 0 x z).1).congr_fun fun q => ?_
    exact (torusFirstStep_externalPairImage_eq_principal_at_lifts T D y 0 x z q p).symm

set_option backward.isDefEq.respectTransparency false in
/-- The signed external column on a moving BBF history is the sum of its
planar columns over the output lifts. The input shift is fixed across
every entry of the transformed black column, so its stencil cancellation
can be applied before taking absolute values (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletSelectedExternal_hasSum_at_inputLift
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (b w : (v : V) → Fin (n v) → HexCoord)
    (hb : ∀ v i, (↑(b v i) : HexCoord ⧸ rgPeriodLattice T.basis) = ((S v).black i).val.1)
    (hw : ∀ v i, (↑(w v i) : HexCoord ⧸ rgPeriodLattice T.basis) = ((S v).white i).val.1)
    (l : FirstTreePatchLabel n) (j : Fin (2 * d)) (x : HexCoord)
    (hx : (↑x : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (p : rgPeriodLattice T.basis) :
    let f := lastModeUltravioletPlanarExternal D y
    let v := l.1.1
    let i := l.1.2
    let row (q : rgPeriodLattice T.basis) :=
      if l.2 then
        if (out j).2 = false then (cW : ℂ) * f (w v i + p.val) (x + q.val) else 0
      else
        if (out j).2 = true then
          ∑ k, K v k i * (-(cB : ℂ) * f (x + q.val) (b v k + p.val))
        else 0
    HasSum row (torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector S D y cB cW out) l j) := by
  intro f v i row
  let R := torusFirstStepModeCoordinates
  let m := torusFirstStepModeQuotientEquiv T
  let Γm := torusFirstStepModePeriodLattice T
  have modeSub (a z : HexCoord) :
      (↑(R (a - z)) : HexCoord ⧸ Γm) =
        m (a : HexCoord ⧸ rgPeriodLattice T.basis) -
          m (z : HexCoord ⧸ rgPeriodLattice T.basis) := by
    change QuotientAddGroup.mk' Γm (R (a - z)) = _
    rw [map_sub R, map_sub (QuotientAddGroup.mk' Γm),
      torusFirstStepModeQuotientEquiv_mk, torusFirstStepModeQuotientEquiv_mk]
    rfl
  by_cases hl : l.2 = true
  · by_cases hj : (out j).2 = false
    · have h := lastMode_ultravioletExternal_hasSum_at_inputLift T D y x (w v i) p false
      simp only [Bool.false_eq_true, ite_false] at h
      rw [modeSub, hw, hx] at h
      simp only [row, torusFirstTreesTransformExternal, torusFirstTreesPhysicalExternalVector, hl,
        hj, ite_true]
      exact h.mul_left (cW : ℂ)
    · simp [row, torusFirstTreesTransformExternal, torusFirstTreesPhysicalExternalVector, hl, hj]
  · by_cases hj : (out j).2 = true
    · have h (k : Fin (n v)) :=
        lastMode_ultravioletExternal_hasSum_at_inputLift T D y x (b v k) p true
      have hh (k : Fin (n v)) : HasSum (fun q : rgPeriodLattice T.basis => f (x + q.val) (b v k + p.val))
          (torusFirstStepActualExternalQuotientValue (T := T) D y 0
            (m (out j).1 - m ((S v).black k).val.1)) := by
        have hk := h k
        simp only [ite_true] at hk
        rw [modeSub, hb, hx] at hk
        exact hk
      simp only [row, torusFirstTreesTransformExternal, torusFirstTreesPhysicalExternalVector, hl,
        hj, ite_true, ite_false, Bool.false_eq_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hasSum_sum (s := Finset.univ)
        (fun k _ => ((hh k).mul_left (-(cB : ℂ))).mul_left (K v k i))
    · simp [row, torusFirstTreesTransformExternal, torusFirstTreesPhysicalExternalVector, hl, hj]

end TiltedIsing.Impl.Transfer
