-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneUntrimmedIntegration
public import TiltedIsing.Impl.Reference.PositionShellContacts
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import Mathlib.Tactic

/-! # The native Taylor contact sum on the untrimmed ordinary labels -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG

section Trim

variable {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)

local notation "Indices" => Sum (I 0)
  (NativePositionOrdinaryWickIndex (labels.degree 0) (labels.colors 0))

/-- The native Taylor trim attached to an untrimmed ordinary row. -/
@[expose] noncomputable def nativePositionOrdinaryUntrimmedTrim
    (l : Indices) :
    NativePositionTrim (nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0) l)
      0 (nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
        (labels.directions 0) l) :=
  match l with
  | .inl l => nativePositionCarryTrim labels l
  | .inr x => x.2.val.trim (fun v => labels.directions 0 (x.1.2 v)) (by decide)

private theorem ordinaryWickContact_tsum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords labels)
    (l : NativePositionLocalLabel 0) (r : ℕ) (sector : Fin (r+1) → Fin 2)
    (hsector : sector = fun _ => 0)
    (keep : Fin 0 → Σ v, Fin (sector v).val) :
    (∑' p : ∀ v, I (sector v),
      ∑' K : {K : NativePositionRetainedSubset (fun v => labels.degree _ (p v))
        (fun v => labels.colors _ (p v)) // 0 < K.pairs},
        let dirs := fun v => labels.directions _ (p v)
        let ν := K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs keep
          (fun v => U _ (p v)) (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹
        nativePositionContactAmplitude (K.val.trim dirs (by decide)) nativePositionTrimGeometryP
          K.val.colors 1 ν l) =
    ∑' p : Fin (r+1) → I 0,
      ∑' K : {K : NativePositionRetainedSubset (fun v => labels.degree 0 (p v))
        (fun v => labels.colors 0 (p v)) // 0 < K.pairs},
        let x : NativePositionOrdinaryWickIndex (labels.degree 0) (labels.colors 0) := ⟨⟨r,p⟩, K⟩
        let ν := nativePositionOrdinaryWickCoefficient D g j (labels.directions 0) (U 0) x
        nativePositionContactAmplitude (nativePositionOrdinaryUntrimmedTrim labels (.inr x))
          nativePositionTrimGeometryP K.val.colors 1 ν l := by
  subst sector
  have hKeep : keep = noSource r := Subsingleton.elim _ _
  subst keep
  rfl

private theorem tsum_carry_add_wick {I : Type*} {J : ℕ → Type*}
    {K : (Σ r : ℕ, J r) → Type*} (read : I ⊕ (Σ x, K x) → ℂ)
    (h : Summable read) :
    (∑' x, read x) = (∑' l, read (.inl l)) + ∑' r, ∑' p : J r, ∑' k : K ⟨r,p⟩,
      read (.inr ⟨⟨r,p⟩,k⟩) := by
  have hC : Summable (read ∘ Sum.inl) := h.comp_injective Sum.inl_injective
  have hW : Summable (read ∘ Sum.inr) := h.comp_injective Sum.inr_injective
  exact (Summable.tsum_sum (f := read) hC hW).trans
    (congrArg (_ + ·) (hW.tsum_sigma.trans hW.sigma.tsum_sigma))

/-- Summing the contact of each untrimmed carry and Wick coefficient gives the native shell
Taylor contact, with the divisor still one. -/
theorem nativePositionShellTaylorContacts_eq_of_untrimmedHasSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords labels)
    (l : NativePositionLocalLabel 0) (d v : ℂ) :
    let f := nativePositionOrdinaryUntrimmedRows (labels.degree 0) (labels.colors 0) D g j
      (labels.directions 0) (U 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    HasSum (fun x : Indices => nativePositionContactAmplitude
      (nativePositionOrdinaryUntrimmedTrim labels x) nativePositionTrimGeometryP (col x) 1 (f x) l) v →
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP d 1 U 0 l = v := by
  intro f col h
  let read (x : Indices) := nativePositionContactAmplitude
    (nativePositionOrdinaryUntrimmedTrim labels x) nativePositionTrimGeometryP (col x) 1 (f x) l
  have hExpand := tsum_carry_add_wick read h.summable
  refine Eq.trans ?_ (hExpand.symm.trans h.tsum_eq)
  unfold nativePositionShellTaylorContacts
  simp only [ite_true, one_pow, one_smul, nativePositionTupleSector_zero]
  apply congrArg₂ (· + ·)
  · rfl
  · apply tsum_congr
    intro r
    have hsector : nativePositionTupleSector (r := r) 0 = fun _ => 0 :=
      funext nativePositionTupleSector_zero
    have hWick := ordinaryWickContact_tsum labels D g j U l r _ hsector
      (nativePositionTupleSource (m := 0) (r := r))
    simp only [read, col, f, nativePositionOrdinaryUntrimmedColors,
      nativePositionOrdinaryUntrimmedRows, NativePositionShellTuple]
    convert hWick using 1
    refine tsum_congr fun p => tsum_congr fun K => ?_
    rfl

end Trim

end TiltedIsing.Impl.Reference.Packet7R1
