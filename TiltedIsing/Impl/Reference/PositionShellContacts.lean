-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactCoefficients
public import TiltedIsing.Impl.Reference.PositionShellInstances

/-! # Group the exact signed torus Taylor terms on the local contact labels -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- For each chirality the retained probe puts the black occurrence
first and the white occurrence second. -/
@[expose] def nativePositionLocalPairColors (chirality : Bool) : Fin 2 → Bool × Bool :=
  ![(chirality, true), (chirality, false)]

/-- Ordered quartic with the positive-chirality pair first. -/
@[expose] def nativePositionLocalQuarticColors : Fin 4 → Bool × Bool :=
  ![(true, true), (true, false), (false, true), (false, false)]

/-- The common order puts positive chirality first and the black
occurrence before the white occurrence within a chirality. -/
@[expose] def nativePositionLocalColorIndex (β : Bool × Bool) : ℕ :=
  (if β.1 then 0 else 2) + (if β.2 then 0 else 1)

/-- Orient a quadratic contact by exchanging the fields with a
Grassmann sign and moving the derivative to the second field using
translation neutrality. A repeated bare field gives a zero word. -/
@[expose] def nativePositionQuadraticContactSign
    (raw canonical : Fin 2 → Bool × Bool)
    (dirs store : Fin 2 → List (Fin 2)) : ℂ :=
  let slopeSign (d : Fin 2 → List (Fin 2)) : ℂ :=
    if d = store then 1 else if d 0 = store 1 ∧ d 1 = [] then -1 else 0
  if nativePositionLocalColorIndex (canonical 1) < nativePositionLocalColorIndex (canonical 0)
      ∨ store 0 ≠ [] ∨ (canonical 0 = canonical 1 ∧ store 1 = []) then 0
  else if raw = canonical then slopeSign dirs
  else if (fun i => raw (Equiv.swap 0 1 i)) = canonical then
    -slopeSign (fun i => dirs (Equiv.swap 0 1 i))
  else 0

/-- The independent ordinary quartic has one ordered representative.
Equivalent raw words have the sign of their permutation. -/
@[expose] noncomputable def nativePositionQuarticContactSign
    (raw canonical : Fin 4 → Bool × Bool) : ℂ := by
  classical
  exact if canonical = nativePositionLocalQuarticColors then
    ∑ π : Equiv.Perm (Fin 4), if raw = canonical ∘ π then (Equiv.Perm.sign π : ℂ) else 0
  else 0

/-- Collect the terms removed from one row that match an ordered local
label. The outgoing field divisor acts once on the coefficient. -/
@[expose] noncomputable def nativePositionContactAmplitude
    {f : ℕ} {m : Fin 2} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m.val dirs) (geometry : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    (l : NativePositionLocalLabel m) : ℂ := by
  classical
  let labels := nativePositionLocalWordLabels
  exact if h : f = labels.degree m l then
    let γ := fun k : Fin f => labels.colors m l (Fin.cast h k)
    let store := fun k : Fin f => labels.directions m l (Fin.cast h k)
    let sign (d : Fin f → List (Fin 2)) : ℂ :=
      if h₂ : f = 2 then
        let back := Fin.cast h₂.symm
        nativePositionQuadraticContactSign (β ∘ back) (γ ∘ back) (d ∘ back) (store ∘ back)
      else if h₄ : f = 4 then
        let back := Fin.cast h₄.symm
        nativePositionQuarticContactSign (β ∘ back) (γ ∘ back)
      else 0
    ζ⁻¹ ^ (f/2) * (((trim.contactAmplitudes geometry U).map fun (d, a) => sign d * a).sum)
  else 0

/-- The Taylor contacts of the common shell. Each contracted
subset is counted once, before the Taylor branches are enumerated.
All histories contributing to a local label enter with their signs. -/
@[expose] noncomputable def nativePositionShellTaylorContacts
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geometry : NativePositionShellGeometry) (trimGeometry : NativePositionTrimGeometry)
    (markedInputDivisor ordinaryOutputDivisor : ℂ) (U : NativePositionWords labels)
    (m : Fin 2) (l : NativePositionLocalLabel m) : ℂ :=
  let d (n : Fin 2) := if n = 0 then (1 : ℂ) else markedInputDivisor⁻¹
  let ζ := if m = 0 then ordinaryOutputDivisor else 1
  (∑' i : I m, nativePositionContactAmplitude (nativePositionCarryTrim labels i)
      trimGeometry (labels.colors m i) ζ (d m ^ (labels.degree m i/2) • U m i) l) +
    ∑' r : ℕ, ∑' p : NativePositionShellTuple I m r,
      ∑' K : { K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
          (fun i => labels.colors _ (p i)) // 0 < K.pairs },
        let dirs := fun i => labels.directions _ (p i)
        let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
        let raw := K.val.coefficient geometry 0 dirs nativePositionTupleSource
          (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i)) factor
        nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le m))
          trimGeometry K.val.colors ζ raw l

/-- The native rows restore the contacts removed by their own signed
Taylor expansion and subtract the kinetic contact in receiving units. -/
@[expose] noncomputable def nativePositionShellRowsT_of_kineticContacts
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords labels) (kinetic : ∀ m, NativePositionLocalLabel m → ℂ) :
    NativePositionWords (nativePositionShellWordLabels labels nativePositionLocalWordLabels) :=
  let T := (packet7InitialRadius D / 2) * L
  let R := ((2 : ℝ)^j)⁻¹
  let geometry := nativePositionShellGeometryT D g j L
  let trimGeometry := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
  nativePositionShellRowsT labels nativePositionLocalWordLabels D g j L U
    (fun m l => nativePositionShellTaylorContacts labels geometry trimGeometry
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U m l - kinetic m l)

/-- The kinetic contact in receiving units. The derivative on the
second field contributes `i q/s`, while that field pair and its
restored Haar area contribute `s * sqrtDisc` in native units. -/
@[expose] noncomputable def nativePositionKineticContacts
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) :
    ∀ m, NativePositionLocalLabel m → ℂ := by
  classical
  let kinetic : NativePositionLocalLabel 0 → ℂ := fun l =>
    match l with
    | .inl (β, some (field, axis)) =>
      if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then
        (nativeDivisor D g j)⁻¹ * nativeStepRatio D g j *
          (if axis = 0 then 1 else Complex.I * (if (β 0).1 then 1 else -1))
      else 0
    | _ => 0
  exact Fin.cases (motive := fun m => NativePositionLocalLabel m → ℂ) kinetic (fun _ _ => 0)

/-- In the zero-mass, zero-slope ordinary prescribed history only the
quartic label is present. Four retained probes and one Haar area
contribute the square of the chart's discriminant factor. -/
@[expose] noncomputable def nativePositionPrescribedOrdinaryContacts
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) :
    NativePositionLocalLabel 0 → ℂ := by
  classical
  intro l
  match l with
  | .inl _ => exact 0
  | .inr β =>
    exact if β = nativePositionLocalQuarticColors then
      ((packet7C3NativeOrdinaryHistory D g).localCoefficients j).quartic /
        ((packet7C3Parameters D).sqrtDisc : ℂ)^2
    else 0

/-- The native shell with the signed finite Taylor contacts and the
outgoing kinetic subtraction. -/
@[expose] noncomputable def nativePositionShellRowsT_withContacts
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords labels) :
    NativePositionWords (nativePositionShellWordLabels labels nativePositionLocalWordLabels) :=
  nativePositionShellRowsT_of_kineticContacts labels D g j L U
    (nativePositionKineticContacts D g (j+1))

end TiltedIsing.Impl.Reference.Packet7R1
