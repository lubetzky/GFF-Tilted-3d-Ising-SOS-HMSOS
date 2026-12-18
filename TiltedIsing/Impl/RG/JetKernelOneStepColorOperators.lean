-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorData
public import TiltedIsing.Impl.RG.JetKernelOneStepMaskedContraction
public import TiltedIsing.Impl.RG.JetKernelOneStepEstimateInterface
import Mathlib.Tactic

/-!
# Canonical color-sector operators for the concrete one-step estimate

 Data consist of complete input degrees, retained
occurrence subsets, and a disjoint color sector. Flavor and derivative
labels remain inside the kernel sums. In particular data do not choose
independent functions for different derivative labels.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- A representative of a color, used only to enumerate occurrence roles. -/
@[expose] def jetKernelOneStepColorRepresentative (b : Bool) : JetLeg :=
  (if b then 0 else 1, JetMultiIndex.zero)

/-- Canonical field-selection and color-sector datum. `degree+2` is the
complete input degree, so every input is in the concrete norm's carrier.
Only nonconstant outputs occur in this type. -/
structure JetKernelOneStepColorDatum (r : ℕ) where
  arity_pos : 0 < r
  degree : Fin r → ℕ
  retained : Fin r → ℕ
  selection : JetKernelOneStepSelections (fun i => degree i + 2) retained
  color : (i : Fin r) → Fin (degree i + 2) → Bool
  balanced :
    firstTreeRoleCount (jetKernelOneStepInputRole selection
      (fun i j => jetKernelOneStepColorRepresentative (color i j))) .fastWhite =
    firstTreeRoleCount (jetKernelOneStepInputRole selection
      (fun i j => jetKernelOneStepColorRepresentative (color i j))) .fastBlack
  nonconstant : 2 ≤
    firstTreeRoleCount (jetKernelOneStepInputRole selection
      (fun i j => jetKernelOneStepColorRepresentative (color i j))) .external
  even : ∀ i, Even (degree i + 2)

/-- The three-block complete-word family of a canonical datum. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.family {r : ℕ}
    (d : JetKernelOneStepColorDatum r) :=
  jetKernelOneStepColorFamily d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j)) d.balanced

/-- The contracted black/white count of a datum. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.pairs {r : ℕ}
    (d : JetKernelOneStepColorDatum r) : ℕ :=
  firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack

/-- Its retained external degree. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.external {r : ℕ}
    (d : JetKernelOneStepColorDatum r) : ℕ :=
  firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external

/-- The family retains each original complete degree. -/
theorem JetKernelOneStepColorDatum.length {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (i : Fin r) :
    (d.family.words i).length = d.degree i + 2 :=
  jetKernelOneStepColorFamily_length _ _ _ i

/-- Restrict only the color of each original input occurrence. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.mask {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (i : Fin r)
    (α : Fin (d.family.words i).length → JetLeg) : Prop :=
  ∀ j, ((α j).1.val % 2 = 0 ↔ d.color i (Fin.cast (d.length i) j) = true)

/-- The canonical selected operator on the actual jet-kernel carrier.
Branching `1/r!` and field normalization are applied by the estimate
interface, after this signed normalized operator is formed. -/
@[expose] noncomputable def JetKernel.oneStepColorContraction
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (r : ℕ) (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p) : JetKernel p := by
  letI : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  exact JetKernel.oneStepMaskedContraction g d.family d.nonconstant
    (fun i => (d.length i).symm ▸ d.even i) d.mask K

/-- Contracted one-input data exclude the identity/carry datum. -/
abbrev JetKernelOneStepSelfColorDatum :=
  {d : JetKernelOneStepColorDatum 1 // 0 < d.pairs}

/-- The actual contracted one-input operator used by the second clause
of `OneStepNormEstimate`. The identity/carry term is absent by type. -/
@[expose] noncomputable def JetKernel.oneStepSelfColorContraction
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepSelfColorDatum) (K : JetKernel p) : JetKernel p :=
  JetKernel.oneStepColorContraction g 1 d.val (fun _ => K)

/-- The canonical operator has the actual normalized signed coefficient
on its specified output degree, including the color-sector mask. -/
theorem JetKernel.oneStepColorContraction_value
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (r : ℕ) (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    (JetKernel.oneStepColorContraction g r d K).value d.external α x =
      jetKernelOneStepAlternatingContraction d.family g.value
        (jetKernelOneStepMaskedInput d.family d.mask K) α x := by
  letI : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  unfold JetKernel.oneStepColorContraction
  exact JetKernel.oneStepMaskedContraction_value g d.family _ _ d.mask K α x

end TiltedIsing.Impl.RG
