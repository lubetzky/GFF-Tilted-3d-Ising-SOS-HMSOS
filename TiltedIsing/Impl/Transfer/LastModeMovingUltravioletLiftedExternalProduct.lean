-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedExternal
import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import Mathlib.Tactic

/-! # Closing the surviving fields at any rooted moving input lift -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped BigOperators Classical

/-- One lifted external entry after transforming the black columns.
The slot and output retain the same colour convention as the torus
vector, including the sign in the physical black field. -/
@[expose] noncomputable def lastModeUltravioletLiftedExternalEntry
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n : V → ℕ}
    (K : (v : V) → Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    (l : FirstTreePatchLabel n) (o : Bool) (x : HexCoord)
    (p q : rgPeriodLattice T.basis) : ℂ :=
  let f := lastModeUltravioletPlanarExternal D y
  let v := l.1.1
  let i := l.1.2
  if l.2 then
    if o = false then (cW : ℂ) * f (w v i + p.val) (x + q.val) else 0
  else
    if o = true then
      ∑ k, K v k i * (-(cB : ℂ) * f (x + q.val) (b v k + p.val))
    else 0

/-- On one BBF history and one rooted input lift, the product of the
actual torus external entries is the signed sum over their independent
output period lifts. The lifted row uses the input period of the
owner of each surviving occurrence (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletLiftedExternalProduct_hasSum
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d k : ℕ}
    (S : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (b w : (v : V) → Fin (n v) → HexCoord)
    (hb : ∀ v i, (↑(b v i) : HexCoord ⧸ rgPeriodLattice T.basis) = ((S v).black i).val.1)
    (hw : ∀ v i, (↑(w v i) : HexCoord ⧸ rgPeriodLattice T.basis) = ((S v).white i).val.1)
    (l : Fin k → FirstTreePatchLabel n) (j : Fin k → Fin (2 * d))
    (x : Fin k → HexCoord)
    (hx : ∀ i, (↑(x i) : HexCoord ⧸ rgPeriodLattice T.basis) = (out (j i)).1)
    (p : V → rgPeriodLattice T.basis) :
    let L (i : Fin k) := lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w
      (l i) (out (j i)).2 (x i) (p (l i).1.1)
    let e := torusFirstTreesTransformExternal K (torusFirstTreesPhysicalExternalVector S D y cB cW out)
    HasSum (fun q : Fin k → rgPeriodLattice T.basis => ∏ i, L i (q i))
      (∏ i, e (l i) (j i)) := by
  intro L e
  have h (i : Fin k) : HasSum (L i) (e (l i) (j i)) :=
    lastMode_ultravioletSelectedExternal_hasSum_at_inputLift S K D y cB cW out b w hb hw
      (l i) (j i) (x i) (hx i) (p (l i).1.1)
  exact jetWick_split_product_hasSum L (fun i => e (l i) (j i)) (fun i => (h i).summable.norm) h

/-- The first-step orientation factors cancel under a common
physical translation of the two endpoints. -/
theorem lastMode_ultravioletPlanarExternal_translate
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (x z v : HexCoord) :
    lastModeUltravioletPlanarExternal D y (x + v) (z + v) =
      lastModeUltravioletPlanarExternal D y x z := by
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  have hτ : τ (R v) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [show ‖τ (R v)‖ = 1 from torusFirstStepOrientationCharacter_norm y _]
    exact one_ne_zero)
  unfold lastModeUltravioletPlanarExternal
  change (τ (R (x + v)))⁻¹ * τ (R (z + v)) * _ =
    (τ (R x))⁻¹ * τ (R z) * _
  rw [show x + v - (z + v) = x - z by abel, map_add R, map_add R]
  simp only [AddChar.map_add_eq_mul, mul_inv_rev]
  field_simp [hτ]

/-- Relative output periods remove the absolute input shift from a
lifted external entry. This gives the same absolute row mass at
every rooted input lift. -/
theorem lastMode_ultravioletLiftedExternalEntry_sub_period
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n : V → ℕ}
    (K : (v : V) → Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    (l : FirstTreePatchLabel n) (o : Bool) (x : HexCoord)
    (p q : rgPeriodLattice T.basis) :
    lastModeUltravioletLiftedExternalEntry K D y cB cW b w l o x p q =
      lastModeUltravioletLiftedExternalEntry K D y cB cW b w l o x 0 (q - p) := by
  have hx : x + q.val = (x + (q - p).val) + p.val := by
    change x + q.val = (x + (q.val - p.val)) + p.val
    abel
  unfold lastModeUltravioletLiftedExternalEntry
  simp only [hx, lastMode_ultravioletPlanarExternal_translate, ZeroMemClass.coe_zero, add_zero]

end TiltedIsing.Impl.Transfer
