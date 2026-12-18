-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellInstances
public import TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import Mathlib.Tactic

/-! # Decomposing the mass of a graded shell -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

variable {I C : Fin 2 → Type*}
variable (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)

/-- A contracted retained subset for an ordered tuple, including its
finite Taylor branch. -/
abbrev NativePositionWickBranch (m : Fin 2) {r : ℕ} (p : NativePositionShellTuple I m r) :=
  Σ K : { K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
      (fun i => labels.colors _ (p i)) // 0 < K.pairs },
    (K.val.trim (fun i => labels.directions _ (p i)) (nativePositionSourceDegree_le m)).Branch

private abbrev CarryLabel (m : Fin 2) := Σ i : I m, (nativePositionCarryTrim labels i).Branch

private abbrev WickLabel (m : Fin 2) :=
  Σ r, Σ p : NativePositionShellTuple I m r, NativePositionWickBranch labels m p

private def positionShellLabelEquiv (m : Fin 2) :
    CarryLabel labels m ⊕ (WickLabel labels m ⊕ C m) ≃ NativePositionShellLabel labels (C := C) m where
  toFun
    | .inl ⟨i,b⟩ => .carry i b
    | .inr (.inl ⟨r,p,K,b⟩) => .wick r p K.val K.property b
    | .inr (.inr i) => .contact i
  invFun
    | .carry i b => .inl ⟨i,b⟩
    | .wick r p K h b => .inr (.inl ⟨r,p,⟨K,h⟩,b⟩)
    | .contact i => .inr (.inr i)
  left_inv := by
    rintro (⟨i,b⟩ | ⟨r,p,⟨K,h⟩,b⟩ | i) <;> rfl
  right_inv := by intro l; cases l <;> rfl

/-- The common shell mass splits into the carry, the Wick sum grouped
by connected order, and the contact atoms. In the Wick sum order zero
is the proper unary contribution. -/
theorem nativePositionShellLabel_tsum (m : Fin 2)
    (w : NativePositionShellLabel labels (C := C) m → ℝ≥0∞) :
    (∑' l, w l) =
      (∑' i : I m, ∑' b, w (.carry i b)) +
        ((∑' r : ℕ, ∑' p : NativePositionShellTuple I m r,
          ∑' l : NativePositionWickBranch labels m p, w (.wick r p l.1.val l.1.property l.2)) +
        (∑' i : C m, w (.contact i))) := by
  rw [← (positionShellLabelEquiv labels (C := C) m).tsum_eq w,
    Summable.tsum_sum ENNReal.summable ENNReal.summable,
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [ENNReal.tsum_sigma', positionShellLabelEquiv]
  rfl

/-- Group a tuple by its marked or ordinary root and its ordered
ordinary inputs. -/
@[expose] def nativePositionRootedTupleEquiv (m : Fin 2) (r : ℕ) :
    I m × (Fin r → I 0) ≃ NativePositionShellTuple I m r where
  toFun p := nativePositionRootedTuple p.1 p.2
  invFun p := (p 0, fun i => p i.succ)
  left_inv := by
    rintro ⟨p,q⟩
    rfl
  right_inv := by
    intro p
    funext i
    refine Fin.cases (motive := fun i => nativePositionRootedTuple (p 0) (fun k => p k.succ) i = p i)
      rfl (fun _ => rfl) i

/-- The properly contracted subsets inject into all retained subsets,
with the Taylor branch label unchanged. -/
theorem nativePositionWickBranch_tsum_le (m : Fin 2) {r : ℕ}
    (p : NativePositionShellTuple I m r) :
    let trim (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))) :=
      K.trim (fun i => labels.directions _ (p i)) (nativePositionSourceDegree_le m)
    ∀ w : NativePositionTrimFamilyLabel trim → ℝ≥0∞,
      (∑' l : NativePositionWickBranch labels m p, w ⟨l.1.val,l.2⟩) ≤ ∑' l, w l := by
  intro trim w
  let put (l : NativePositionWickBranch labels m p) : NativePositionTrimFamilyLabel trim :=
    ⟨l.1.val, l.2⟩
  have hPut : Function.Injective put := by
    rintro ⟨⟨K,hK⟩,b⟩ ⟨⟨K',hK'⟩,b'⟩ h
    have hBase : K = K' := congrArg Sigma.fst h
    subst K'
    have hb : b = b' := eq_of_heq (Sigma.mk.inj h).2
    subst b'
    rfl
  exact ENNReal.tsum_comp_le_tsum_of_injective hPut w

/-- The successful summability estimates on the actual row masses
supply the finite position family. -/
theorem nativePositionShellLabel_tsum_lt_top_of_parts (m : Fin 2)
    (w : NativePositionShellLabel labels (C := C) m → ℝ≥0∞)
    (hCarry : (∑' i : I m, ∑' b, w (.carry i b)) < ⊤)
    (hUnary : (∑' p : NativePositionShellTuple I m 0,
      ∑' l : NativePositionWickBranch labels m p, w (.wick 0 p l.1.val l.1.property l.2)) < ⊤)
    (hConnected : (∑' n : ℕ, ∑' p : NativePositionShellTuple I m (n+1),
      ∑' l : NativePositionWickBranch labels m p, w (.wick (n+1) p l.1.val l.1.property l.2)) < ⊤)
    (hContacts : (∑' i : C m, w (.contact i)) < ⊤) :
    (∑' l, w l) < ⊤ := by
  rw [nativePositionShellLabel_tsum]
  let order (r : ℕ) := ∑' p : NativePositionShellTuple I m r,
    ∑' l : NativePositionWickBranch labels m p, w (.wick r p l.1.val l.1.property l.2)
  have hOrders : (∑' r, order r) < ⊤ := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    exact ENNReal.add_lt_top.mpr ⟨hUnary,hConnected⟩
  exact ENNReal.add_lt_top.mpr ⟨hCarry, ENNReal.add_lt_top.mpr ⟨hOrders,hContacts⟩⟩

end TiltedIsing.Impl.Reference.Packet7R1
