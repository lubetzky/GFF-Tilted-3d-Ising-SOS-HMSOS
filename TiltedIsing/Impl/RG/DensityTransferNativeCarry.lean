-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeTrim
public import TiltedIsing.Impl.Reference.PositionShellContacts
public import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Tactic

/-! # The divided carry in the moving marked shell -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The native carry branches test the incoming moving coordinate after
its field division and remove precisely the signed Taylor contact of
that divided measure. -/
theorem nativePositionShellRowsT_movingCarry_coord
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (w : Window)
    (g : ℂ) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    [Fact (0 < (packet7InitialRadius w.D / 2) * w.L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius w.D / 2) * w.L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius w.D / 2) * w.L))]
    (U : NativePositionWords labels) (i : I 1) [IsFiniteMeasure (U 1 i).variation]
    (n : ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let D := w.D
    let L := w.L
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := (basis _).coord u
    let ζ := (nativeDivisor D g j)⁻¹ ^ (labels.degree 1 i/2)
    let V := ζ • U 1 i
    let trim := nativePositionCarryTrim labels i
    let geom := nativePositionTrimGeometryT T R hR
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ _l : Fin 1, finiteWindowTransferCharacter T z n) →
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂V.variation) < ⊤ →
    (∑ b : trim.Branch, read (finiteWindowTransferWord w (new.colors 1 (.carry i b))
        (new.directions 1 (.carry i b)) (fun _ => n) (rows 1 (.carry i b)))) =
      ζ * read (finiteWindowTransferWord w (labels.colors 1 i) (labels.directions 1 i)
        (fun _ => n) (U 1 i)) - trim.contactReadT c L T R hR a (labels.colors 1 i) read V := by
  intro D L c T R hR a read ζ V trim geom new rows hConserve hMass
  have hRow (b : trim.Branch) :
      rows 1 (.carry i b) = trim.measure geom V b := by
    change ((if (1 : Fin 2) = 0 then nativeDivisor D g (j+1) else 1) : ℂ)⁻¹ ^
      (labels.degree 1 i/2) • trim.measure geom V b = _
    simp
  simp_rw [hRow]
  change (∑ b : trim.Branch, read (finiteWindowTransferWord w (labels.colors 1 i)
    (trim.directions b) (fun _ => n) (trim.measure geom V b))) = _
  have h := nativeTransferWord_trim_coord w trim R κ hR hκ (labels.colors 1 i) (fun _ => n)
    V u hConserve hMass
  have hScale := finiteWindowTransferWord_coord_smul w (labels.colors 1 i) (labels.directions 1 i)
    (fun _ => n) (U 1 i) ζ u
  change read (finiteWindowTransferWord w (labels.colors 1 i) (labels.directions 1 i)
    (fun _ => n) V) = _ at hScale
  exact h.trans (congrArg (· - _) hScale)

/-- Proper unary and connected native Wick rows use the same moving
Taylor read on the already divided subset coefficient. -/
theorem nativePositionShellRowsT_movingWick_coord
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (w : Window)
    (g : ℂ) (j : ℕ) (κ : ℝ) (hκ : 0 < κ) (r : ℕ)
    [Fact (0 < (packet7InitialRadius w.D / 2) * w.L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius w.D / 2) * w.L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius w.D / 2) * w.L))]
    (U : NativePositionWords labels) (p : NativePositionShellTuple I 1 r)
    (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
      (fun k => labels.colors _ (p k))) (hd : 0 < K.pairs)
    (n : ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let D := w.D
    let L := w.L
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := (basis _).coord u
    let dirs := fun k => labels.directions _ (p k)
    let geom := nativePositionTrimGeometryT T R hR
    let trim := K.trim dirs (nativePositionSourceDegree_le 1)
    let ζ (k : Fin (r+1)) :=
      if nativePositionTupleSector 1 k = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let V := K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs nativePositionTupleSource
      (fun k => U _ (p k)) ζ 1
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ _l : Fin 1, finiteWindowTransferCharacter T z n) →
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂V.variation) < ⊤ →
    IsFiniteMeasure V.variation →
    (∑ b : trim.Branch, read (finiteWindowTransferWord w (new.colors 1 (.wick r p K hd b))
        (new.directions 1 (.wick r p K hd b)) (fun _ => n) (rows 1 (.wick r p K hd b)))) =
      read (finiteWindowTransferWord w K.colors (K.directions dirs) (fun _ => n) V) -
        trim.contactReadT c L T R hR a K.colors read V := by
  intro D L c T R hR a read dirs geom trim ζ V new rows hConserve hMass hFinite
  let : IsFiniteMeasure V.variation := hFinite
  have hRow (b : trim.Branch) :
      rows 1 (.wick r p K hd b) = trim.measure geom V b := by
    change ((if (1 : Fin 2) = 0 then nativeDivisor D g (j+1) else 1) : ℂ)⁻¹ ^
      (K.degree/2) • trim.measure geom
        (K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs nativePositionTupleSource
          (fun k => U _ (p k)) ζ (if (1 : Fin 2) = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1)) b =
      trim.measure geom V b
    simp [V]
  simp_rw [hRow]
  exact nativeTransferWord_trim_coord w trim R κ hR hκ K.colors (fun _ => n) V u hConserve hMass

/-- The Wick branches at one rooted tuple sum to the contracted
subset reads with their signed Taylor contacts removed. -/
theorem nativePositionShellRowsT_movingWick_sum_coord
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (w : Window)
    (g : ℂ) (j : ℕ) (κ : ℝ) (hκ : 0 < κ) (r : ℕ)
    [Fact (0 < (packet7InitialRadius w.D / 2) * w.L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius w.D / 2) * w.L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius w.D / 2) * w.L))]
    (U : NativePositionWords labels) (p : NativePositionShellTuple I 1 r)
    (n : ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let D := w.D
    let L := w.L
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := (basis _).coord u
    let dirs := fun k => labels.directions _ (p k)
    let d (k : Fin (r+1)) :=
      if nativePositionTupleSector 1 k = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let K := NativePositionRetainedSubset (fun k => labels.degree _ (p k)) (fun k => labels.colors _ (p k))
    let Wick := {k : K // 0 < k.pairs}
    let raw (k : K) :=
      k.coefficient (nativePositionShellGeometryT D g j L) 0 dirs nativePositionTupleSource
        (fun k => U _ (p k)) d 1
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    let F (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      read (finiteWindowTransferWord w (new.colors 1 l) (new.directions 1 l)
        (fun _ => n) (rows 1 l))
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ _l : Fin 1, finiteWindowTransferCharacter T z n) →
    (∀ K, 0 < K.pairs →
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(raw K).variation) < ⊤) →
    (∀ K, 0 < K.pairs → IsFiniteMeasure (raw K).variation) →
    (∑' l : NativePositionWickBranch labels 1 p, F (.wick r p l.1.val l.1.property l.2)) =
      (∑ k : Wick, read (finiteWindowTransferWord w k.val.colors (k.val.directions dirs) (fun _ => n) (raw k.val))) -
        ∑ k : Wick, (k.val.trim dirs (nativePositionSourceDegree_le 1)).contactReadT c L T R hR a k.val.colors
          read (raw k.val) := by
  classical
  intro D L c T R hR a read dirs d K Wick raw new rows F hConserve hSpatial hFinite
  rw [tsum_fintype, Fintype.sum_sigma, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ =>
    nativePositionShellRowsT_movingWick_coord labels w g j κ hκ r U p k.val k.property n u
      hConserve (hSpatial k.val k.property) (hFinite k.val k.property)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
