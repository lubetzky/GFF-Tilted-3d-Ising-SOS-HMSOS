-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUnaryContactSeries
public import TiltedIsing.Impl.Reference.PositionConnectedContactGrouping
import TiltedIsing.Impl.Reference.PositionShellFinite
import Mathlib.Tactic

/-! # Exact order-zero reindexing for torus shell contacts -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The order-zero Wick contact histories in the common shell are exactly
the proper unary subset contact sum over the incoming sector. -/
theorem nativePositionShellTaylorContacts_unary_eq
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    {m : Fin 2} (l : NativePositionLocalLabel m) (Y : NativePositionWords labels) :
    (∑' p : NativePositionShellTuple I m 0, ∑' K, nativePositionConnectedContactRowT labels D g j L l Y p K) =
      ∑' i : I m, ∑' K, nativePositionUnaryContactRowT labels D g j L l Y i K := by
  classical
  rw [← (nativePositionRootedTupleEquiv (I := I) m 0).tsum_eq
    (fun p => ∑' K, nativePositionConnectedContactRowT labels D g j L l Y p K)]
  let e : I m ≃ I m × (Fin 0 → I 0) :=
    { toFun := fun i => (i, Fin.elim0)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, q⟩ => Prod.ext rfl (funext fun k => k.elim0) }
  rw [← e.tsum_eq]
  apply tsum_congr
  intro i
  let p : NativePositionShellTuple I m 0 := nativePositionRootedTuple i Fin.elim0
  let Input := Σ f : ℕ, Σ src : ℕ,
    (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) ×
    VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ × ℂ
  let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let ζ := if m = 0 then nativeDivisor D g (j+1) else 1
  let packed (k : Fin 1) : Input :=
    let n := nativePositionTupleSector m k
    ⟨labels.degree n (p k), n.val, labels.colors n (p k), labels.directions n (p k), Y n (p k), d n⟩
  let single : Input :=
    ⟨labels.degree m i, m.val, labels.colors m i, labels.directions m i, Y m i, d m⟩
  have hPacked : packed = fun _ => single := by
    funext k
    rw [Subsingleton.elim k 0]
    rfl
  let sum (w : Fin 1 → Input) : ℂ :=
    let f k := (w k).1
    let src k := (w k).2.1
    let β k := (w k).2.2.1
    let dirs k := (w k).2.2.2.1
    let μ k := (w k).2.2.2.2.1
    let scale k := (w k).2.2.2.2.2
    if h : src 0 = m.val then
      ∑' K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
        let raw := K.val.coefficient (nativePositionShellGeometryT D g j L) 0 dirs
          (fun l => ⟨0, Fin.cast h.symm l⟩) μ scale 1
        nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le m))
          (nativePositionTrimGeometryT ((packet7InitialRadius D / 2) * L) ((2 : ℝ)^j)⁻¹
            (inv_pos.mpr (pow_pos zero_lt_two _))) K.val.colors ζ raw l
    else 0
  have hFactor : (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) = 1 := by simp
  have hLeft :
      (∑' K, nativePositionConnectedContactRowT labels D g j L l Y p K) = sum packed := by
    have hSrc : (packed 0).2.1 = m.val := rfl
    simp only [sum, dite_eq_left hSrc, nativePositionConnectedContactRowT, hFactor]
    rfl
  change (∑' K, nativePositionConnectedContactRowT labels D g j L l Y p K) = _
  rw [hLeft, hPacked]
  have hSrc : single.2.1 = m.val := rfl
  simp only [sum, dite_eq_left hSrc, nativePositionUnaryContactRowT]
  rfl

/-- On an absolutely summable contracted series, the torus shell contact
is the sum of its carry, proper unary and positive-order contributions. -/
theorem nativePositionShellTaylorContacts_eq_of_summable
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    {m : Fin 2} (l : NativePositionLocalLabel m) (Y : NativePositionWords labels) :
    let T := (packet7InitialRadius D / 2) * L
    let R := ((2 : ℝ)^j)⁻¹
    let geom := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
    let ζ := if m = 0 then nativeDivisor D g (j+1) else 1
    let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let contracted (r : ℕ) := ∑' p : NativePositionShellTuple I m r, ∑' K,
      nativePositionConnectedContactRowT labels D g j L l Y p K
    Summable (fun n : ℕ => contracted (n+1)) →
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L) geom
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) Y m l =
      (∑' i : I m, nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        geom (labels.colors m i) ζ (d ^ (labels.degree m i/2) • Y m i) l) +
      (∑' i : I m, ∑' K, nativePositionUnaryContactRowT labels D g j L l Y i K) +
      (∑' n : ℕ, contracted (n+1)) := by
  intro T R geom ζ d contracted hSummable
  let carry := ∑' i : I m, nativePositionContactAmplitude (nativePositionCarryTrim labels i)
    geom (labels.colors m i) ζ (d ^ (labels.degree m i/2) • Y m i) l
  let unary := ∑' i : I m, ∑' K, nativePositionUnaryContactRowT labels D g j L l Y i K
  let tail := ∑' n : ℕ, contracted (n+1)
  have hSplit : (∑' r, contracted r) = contracted 0 + tail := tsum_eq_zero_add' hSummable
  have hUnary : contracted 0 = unary := nativePositionShellTaylorContacts_unary_eq labels D g j L l Y
  calc
    _ = carry + ∑' r, contracted r := rfl
    _ = carry + (contracted 0 + tail) := congrArg (carry + ·) hSplit
    _ = carry + unary + tail := by rw [hUnary, add_assoc]

end TiltedIsing.Impl.Reference.Packet7R1
