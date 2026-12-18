-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionWindowLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceJointPlaneExitS8
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneExitRowBridge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneOddVanishing
import Mathlib.Tactic

/-! # S-8 assembly contract with producer-named inputs

The source readback theorem is
`physicalT3_uvSectionDerivativeComparison_eq_slottedSectionComparison_of_memberReserves`
(`CommonSignedTreeTorusT3UVSectionSlottedIdentity.lean` ). At order `k + 1` and
even tagged degree `j.1 + 2`, put `len := uvSectionFieldLength D hT 0` and
`R := vacuumTreeSystole T / 4`. For `A(f) := ∑ σ, (σ.sign: ℂ) * ∑ h ∈ mask, f σ h`, where every
mask endpoint lies in `uvSectionEndpoints D T 0 patch`, the comparison decomposes as
`S + N - P + X + O + E`, with

* `S = A([some L, L < R] · firstChanges)` and `N = A([some L, R ≤ L] · native)`;
* `P = A([some L, R ≤ L] · principal)` and `X = A([none] · (native - principal))`;
* `O` the `uvFieldPinAlternating` native rows with all endpoints in `U₀` and some endpoint
 outside `keep`; and `E = Row_UZ(k + 1, j) - Row_U(k + 1, j)`.

Order zero and odd tagged degree are zero. The positive sign on `E` accounts for the subtraction
already in the omitted planar cumulant. For a window `t`, the specialization uses
`V = insert 0 ((range t.1).image sites)`, `patch = t.2.image firstTreePatchVertexEquiv.symm`,
`d = 1 + sup_{v ∈ V} sites.symm (-v)`, `cut = max (card (JetLeg × V)) (degree + 2)`, and
`ix = (Fintype.equivFin _).symm`; the layout `(n,x,loc)` is induced by `t.2`. The definitions
below record this specialization and the assembly contracts, while the concrete physical
instantiation of the row expressions remains the statement-check boundary.

Component 3 is the retained `none` row and has budget zero: every retained endpoint is a small
projected pattern, so its owner length is defined. Component 4 is the native omission and includes
the long and exceptional omission subfamilies. The plane-exit producer is indexed at primitive
order `k + 1`; its cap is reindexed to the consumer's positive physical order in
`exitCapAtWindow`.

The named inputs below are the consumer-level chart-mass contracts. Their producer docstrings
record the intended source modules and the still-open transport where no producer has yet exported
the complete conclusion. The final theorem only assembles those contracts; it does not claim that
the producer transports have been discharged.
-/

public section

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
open scoped Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The fixed finite-section coordinates used at each product-filter window:
`V = insert 0 ((range t.1).image sites)`, and the primitive patch is the inverse image of `t.2`
under the first-tree vertex equivalence. -/
@[expose] def uvSectionS8WindowSites (sites : ℕ ≃ Pt) (t : Window) : Finset Pt :=
  uvFieldPlanarSectionSites sites t.1

/-- The physical primitive patch associated with the second window coordinate. -/
@[expose] def uvSectionS8WindowPatch (t : Window) : Finset HexVertex :=
  t.2.image firstTreePatchVertexEquiv.symm

/-- The cutoff depth prescribed by the S-8 window specialization. -/
@[expose] def uvSectionS8WindowDepth (sites : ℕ ≃ Pt) (t : Window) : ℕ :=
  1 + (uvSectionS8WindowSites sites t).sup (fun v => sites.symm (-v))

/-- The per-coordinate cutoff is the larger of the section row dimension and the doubled jet
degree requirement. -/
@[expose] noncomputable def uvSectionS8WindowCut (sites : ℕ ≃ Pt) (t : Window) (degree : ℕ) : ℕ :=
  max (Fintype.card (JetLeg × uvSectionS8WindowSites sites t)) (degree + 2)

/-- Canonical finite-coordinate enumeration `ix V = (Fintype.equivFin _).symm`. -/
@[expose] noncomputable def uvSectionS8WindowIx (sites : ℕ ≃ Pt) (t : Window) :
    Fin (Fintype.card (JetLeg × uvSectionS8WindowSites sites t)) ≃
      JetLeg × uvSectionS8WindowSites sites t :=
  (Fintype.equivFin _).symm

/-- The six physical rows at one selected member and torus, in the source order `S,N,P,X,O,E`.
Here `short`, `longNative`, and `longPrincipal` are the `some L` short/native/principal masks;
`exceptional` is the retained `none` row `A([none] · (native - principal))`; `nativeOmission` is
the signed native row with all endpoints in `U₀` and one outside `keep`; and `planeExit` is
`Row_UZ - Row_U`. The source comparison is their signed sum `S + N - P + X + O + E`.
`uvSectionS8Component` extends these rows by zero at order zero and odd tagged degree. -/
structure UVSectionS8PhysicalRows
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (Γ : AddSubgroup Pt) where
  short : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ
  longNative : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ
  longPrincipal : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ
  exceptional : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ
  nativeOmission : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ
  planeExit : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ

/-- The finite coordinate layout chosen from the window patch. Its enumeration is the canonical
equivalence on the patch subtype; `x` records the torus mode coordinates and `loc` places each
patch vertex in that enumeration. -/
structure UVSectionS8WindowLayout (sites : ℕ ≃ Pt) (t : Window) where
  n : ℕ
  x : Fin n → Pt
  loc : HexVertex → Fin n
  hsite : ∀ v ∈ uvSectionS8WindowPatch t,
    x (loc v) = torusFirstStepModeCoordinates v.1

/-- The canonical layout `(n,x,loc)` induced by the finite patch `t.2`. -/
@[expose] noncomputable def uvSectionS8WindowLayoutOfPatch
    (sites : ℕ ≃ Pt) (t : Window) : UVSectionS8WindowLayout sites t := by
  classical
  let patch := uvSectionS8WindowPatch t
  let e : Option (↑patch) ≃ Fin (Fintype.card (Option (↑patch))) := Fintype.equivFin _
  let x : Fin (Fintype.card (Option (↑patch))) → Pt := fun i =>
    match e.symm i with
    | none => 0
    | some v => torusFirstStepModeCoordinates v.val.1
  let loc : HexVertex → Fin (Fintype.card (Option (↑patch))) := fun v =>
    e (if hv : v ∈ patch then some ⟨v, hv⟩ else none)
  refine ⟨Fintype.card (Option (↑patch)), x, loc, ?_⟩
  intro v hv
  simp [x, loc, hv, e, patch]

/-- The source-ordered components `![S, N, -P, X, O, E]`. -/
@[expose] def uvSectionS8RawComponent
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {Γ : AddSubgroup Pt} {P : VacuumPacketOneMember W support s b}
    (rows : UVSectionS8PhysicalRows P Γ) :
    Fin 6 → Window → ℕ → FiniteVolumeJetIndex Γ → ℂ :=
  Fin.cases rows.short <| Fin.cases rows.longNative <|
    Fin.cases (fun t k j => -rows.longPrincipal t k j) <|
      Fin.cases rows.exceptional <| Fin.cases rows.nativeOmission <|
        Fin.cases rows.planeExit Fin.elim0

/-- Extend the positive-order, even-degree decomposition to the full chart index by zero at
order zero and at odd tagged degree, as in the physical consumer's contract. -/
@[expose] def uvSectionS8Component
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {Γ : AddSubgroup Pt} {P : VacuumPacketOneMember W support s b}
    (rows : UVSectionS8PhysicalRows P Γ) :
    Fin 6 → Window → ℕ → FiniteVolumeJetIndex Γ → ℂ :=
  fun a t k j =>
    if k = 0 then 0 else
    if Even (j.1 + 2) then uvSectionS8RawComponent rows a t k j else 0

/-- The exact half-scale chart mass used by every named input, with the selected member's public
chart exponent `κ`, `scale = s / 2`, period `T.scale`, and the source temperature factor. The plane
exit contract is intended to be supplied from the provider's larger chart at `κ + space` and full
scale `s` using the `finiteSectionChartMass_le_of_largerChart`; this avoids relying on a
non-exported identity `κ = space = κwork / 2`. The common rate is chosen no larger than the
transferred plane rate. -/
abbrev uvSectionS8MassAt
    {Data : ℝ → Type*} (T : ∀ β : ℝ, Data β → RGTorusShape)
    (s : {x : ℝ // 0 < x}) (κ ρ Cd cd rate : ℝ)
    (β : ℝ) (d : Data β) (budget : ℝ)
    (f : Window → ℕ → FiniteVolumeJetIndex Γ[T β d] → ℂ) : Prop :=
  PhysicalT3UVSectionS8Mass Γ[T β d] κ ρ (s.val / 2)
    (T β d).scale budget rate (coefficientRgMovingScale Cd cd β) f

/-- A component input is fixed before temperature tends to infinity and is uniform over every
permitted physical datum `d : Data β`. -/
abbrev Input
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (κ ρ Cd cd rate : ℝ) (a : Fin 6) (budget : ℝ) : Prop :=
  ∀ᶠ β : ℝ in Filter.atTop, ∀ d : Data β,
    uvSectionS8MassAt T s κ ρ Cd cd rate β d budget
      (fun t k j => uvSectionS8Component (rows β d) a t k j)

/-- ** short input.** The intended output is the sum over all finite `(k,j)` sets after
the short-history first-change mark. -/
abbrev ShortInput
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (κ ρ Cd cd rate budget : ℝ) : Prop :=
  Input P T rows κ ρ Cd cd rate 0 budget

/-- ** long native input.** The intended output sums connected orders and jet rows jointly
over each finite `(k,j)` set. Producer: a module not included in this release;
the all-order majorant exists inside that proof, but this declaration does not by itself give its consumer-level joint chart conclusion. -/
abbrev LongNativeInput
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (κ ρ Cd cd rate budget : ℝ) : Prop :=
  Input P T rows κ ρ Cd cd rate 1 budget

/-- ** long principal input.** The intended output is the ordered principal-row chart
mass at the section cut. Producer: `CommonSignedTreeTorusT3SuccessorUVPrincipalReceivingColumn.lean` and
a module not included in this release; the outgoing-image cut and full receiver
sum remain part of that producer transport. -/
abbrev LongPrincipalInput
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (κ ρ Cd cd rate budget : ℝ) : Prop :=
  Input P T rows κ ρ Cd cd rate 2 budget

/-- ** retained exceptional input.** The retained `none` component is zero-budget: every
retained endpoint is a small projected pattern and `none` requires a large owner. Thus callers
must set its budget to zero. The retained-endpoint smallness is
`CommonSignedTreeTorusT3UVSectionOwnerBall.lean`; the `none` implication is
`CommonSignedTreeTorusT3SuccessorUVSectionExceptionalMass.lean`. The latter rules out an
undefined length for the retained small patterns. -/
abbrev ExceptionalInput
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (κ ρ Cd cd rate budget : ℝ) : Prop :=
  Input P T rows κ ρ Cd cd rate 3 budget

/-- ** native-omission input.** This is the pinned mass after splitting omitted histories
into long-native and exceptional rows. -/
abbrev NativeOmissionInput
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (κ ρ Cd cd rate budget : ℝ) : Prop :=
  Input P T rows κ ρ Cd cd rate 4 budget

/-- The exact same-member row identity required before applying the component assembler. Its
physical specialization is `CommonSignedTreeTorusT3UVSectionSlottedIdentity.lean`,
which invokes the compiled member readback in `CommonSignedTreeTorusT3UVFieldSectionComparisonOnMember.lean`. The
all-index form also uses the order-zero identity and odd-degree vanishing; on a positive
even row its cut is `uvSectionS8WindowCut`, which supplies both doubled-cut inequalities. -/
abbrev readbackOnMember
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (comparison : ∀ β : ℝ, (d : Data β) →
      Window → ℕ → FiniteVolumeJetIndex Γ[T β d] → ℂ) : Prop :=
  ∀ β : ℝ, ∀ d : Data β, ∀ t : Window, ∀ k : ℕ,
    ∀ j : FiniteVolumeJetIndex Γ[T β d],
      comparison β d t k j =
        ∑ a : Fin 6, uvSectionS8Component (rows β d) a t k j

/-- The plane-exit component cap at the common rate, uniformly in the section window. It is the
sixth component input. The joint provider exports the full-scale chart cap at exponent
`κ + space`; transfer it to the public selector exponent `κ` and scale `s / 2` by the 
`finiteSectionChartMass_le_of_largerChart`. Then use the positive-even row
bridge `physicalT3_uvPlaneExit_eq_maskedRow_sub_row` and odd-degree vanishing to identify the
plane-exit component. The common positive rate is fixed before `β` and chosen below the transferred
plane rate. -/
abbrev exitCapAtWindow
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (κ ρ Cd cd rate budget : ℝ) : Prop :=
  Input P T rows κ ρ Cd cd rate 5 budget

/-- Assemble the exact six named physical inputs into the S-8 bound. The six budgets and the
common positive rate are parameters outside the `atTop` filter; component 3 is required to have
budget zero. -/
theorem physicalT3_uvSectionS8Mass_of_namedInputs
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (comparison : ∀ β : ℝ, (d : Data β) →
      Window → ℕ → FiniteVolumeJetIndex Γ[T β d] → ℂ)
    (κ ρ Cd cd rate : ℝ)
    (budgets : Fin 6 → ℝ) (hBudgets : ∀ a, 0 ≤ budgets a)
    (hExceptionalBudget : budgets 3 = 0)
    (hRate : 0 < rate) (hρ : 0 < ρ) (hCd : 0 ≤ Cd)
    (hReadback : readbackOnMember P T rows comparison)
    (hShort : ShortInput P T rows κ ρ Cd cd rate (budgets 0))
    (hLongNative : LongNativeInput P T rows κ ρ Cd cd rate (budgets 1))
    (hLongPrincipal : LongPrincipalInput P T rows κ ρ Cd cd rate (budgets 2))
    (hExceptional : ExceptionalInput P T rows κ ρ Cd cd rate (budgets 3))
    (hNativeOmission : NativeOmissionInput P T rows κ ρ Cd cd rate (budgets 4))
    (hExit : exitCapAtWindow P T rows κ ρ Cd cd rate (budgets 5)) :
    ∀ᶠ β : ℝ in Filter.atTop, ∀ d : Data β,
      PhysicalT3UVSectionS8Mass Γ[T β d] κ ρ (s.val / 2)
        (T β d).scale (∑ a : Fin 6, budgets a) rate
        (coefficientRgMovingScale Cd cd β) (comparison β d) := by
  filter_upwards [hShort, hLongNative, hLongPrincipal, hExceptional, hNativeOmission, hExit]
    with β hs hn hp hx ho he
  have _hRate : 0 < rate := hRate
  have _hExceptionalBudget : budgets 3 = 0 := hExceptionalBudget
  have _hBudgets : ∀ a, 0 ≤ budgets a := hBudgets
  have hδ : 0 ≤ coefficientRgMovingScale Cd cd β := by
    unfold coefficientRgMovingScale
    exact mul_nonneg hCd (le_of_lt (Real.exp_pos _))
  intro d
  have hcomponent : ∀ a : Fin 6,
      ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ[T β d]), ∀ᶠ t in 𝓕,
        ∑ p ∈ I, finiteVolumeJetChartWeight Γ[T β d] κ ρ (s.val / 2) p.2 *
          ‖uvSectionS8Component (rows β d) a t p.1 p.2‖ ≤
            budgets a * coefficientRgMovingScale Cd cd β *
              Real.exp (-rate * Real.sqrt ((T β d).scale * (s.val / 2))) := by
    intro a I
    fin_cases a
    · exact hs d I
    · exact hn d I
    · exact hp d I
    · exact hx d I
    · exact ho d I
    · exact he d I
  exact PhysicalT3Successor.physicalT3_uvSectionS8Mass_of_finiteComponentCaps
    κ ρ (s.val / 2) (T β d).scale (∑ a : Fin 6, budgets a) rate
    (coefficientRgMovingScale Cd cd β) hρ (half_pos s.property) hδ budgets le_rfl
    (comparison β d) (uvSectionS8Component (rows β d)) (hReadback β d) hcomponent

end TiltedIsing.Impl.RG.Packet3
